# Setup

Two separate environments, for two separate purposes — covered here as two parts of one doc so
there's a single place to look, not because they're the same thing:

- **Part 1** builds and tests the real `zkcash` program (`anchor/`).
- **Part 2** builds the Lean model of it and re-extracts it with Charon/Aeneas
  (`formal-verification/`) — a separate `flake.nix`, kept apart from Part 1's dev shell
  deliberately, since it's for verifying the program, not building/deploying it.

## Part 1: Building and testing `zkcash`

1. Enter the dev shell (from repo root, every session):
   ```bash
   nix develop path:.
   ```
2. Install JS deps:
   ```bash
   cd anchor
   npm install
   ```
3. Create a local wallet (only if `deploy-keypair.json` doesn't exist yet):
   ```bash
   solana-keygen new -o deploy-keypair.json
   ```
4. Build:
   ```bash
   anchor build -- --features localnet
   ```
5. If the build/tests fail with `DeclaredProgramIdMismatch`, run:
   ```bash
   anchor keys sync
   ```
   then open `Anchor.toml` and make sure `[programs.devnet]` and `[programs.localnet]` show the
   same pubkey as `[programs.mainnet]` and the updated `lib.rs`. Fix any that don't match by hand.
   Then rebuild:
   ```bash
   anchor build -- --features localnet
   ```

### Running tests

```bash
npm run test:sol           # SOL deposit/withdraw flow
npm run test:spl           # SPL token flow
npm run test:mint-checked  # SPL mint-checked variant
cargo test                 # Rust unit tests
```

`test:sol` takes about 2 minutes. If it runs much longer than that with no new output, `anchor
test` has hung on shutdown after finishing — kill it:
```bash
pkill -f solana-test-validator; pkill -f ts-mocha
```

**What "normal" looks like:**
- `test:sol`: usually ~29-30 passing, 0-1 flaky failure (`Blockhash not found` — a stale-blockhash
  race, just re-run if it bothers you).
- `test:spl`: currently fails wholesale (0 passing), mostly with `VersionedTransaction too large:
  ... (max: encoded/raw 1644/1232)`. That 1232-byte limit is a Solana protocol constant, not a
  validator or nix setting — this is a pre-existing issue in the repo/tests, not something to debug
  via the dev environment.

## Part 2: Formal verification (Charon + Aeneas + Lean)

The model in use is [`formal-verification/core-model/`](formal-verification/core-model/README.md).
Its README describes what each part models, the checks that tie the hand-written parts to the
real program, and the assumptions the proofs rely on. The hand-written protocol specification
is in [`formal-verification/lean/Spec/`](formal-verification/lean/Spec/README.md).

The old `fv_*` code model and its extraction pipeline (including the vendored, patched crates)
have been retired.

### Building and checking the model

```bash
cd formal-verification/core-model
lake exe cache get               # Mathlib build cache (once)
lake build                       # model, proofs, and the build-time checks
./scripts/check_idl.sh           # needs anchor-cli
./scripts/check_vectors.sh       # needs cargo
./scripts/check_conformance.sh   # needs cargo-build-sbf (Solana 2.2); after check_idl.sh
./scripts/check_vk_circuit.sh    # needs snarkjs (the fork's, or npx)
```

CI (`.github/workflows/formal-verification.yml`) runs all of these on every push and pull
request.

### Re-extracting the model

**Charon** converts the Rust crate to an intermediate format; **Aeneas** turns that into Lean 4
code. The Lean under `core-model/PrivacyCash/Extracted/` is generated from the fork's
`anchor/crates/zkcash_core` and must never be edited by hand.

Re-extraction runs by hand, not in CI, and needs Charon and Aeneas at the revisions the model
was extracted with. The nix flake in `formal-verification/` provides both:

```bash
cd formal-verification
nix develop path:. -c bash -c '
  cd core-model
  CHARON=$(command -v charon) AENEAS=$(command -v aeneas) ./scripts/extract.sh
'
```

Afterwards, `git diff core-model/PrivacyCash/Extracted` shows any change in the program's
logic. `scripts/extract.sh` also lists the external functions Aeneas could not translate;
those must be defined in `Extracted/FunsExternal.lean`.

### Toolchain notes

These apply when running the nix-provided Charon/Aeneas/Lean outside a plain shell:

- **`nix develop path:.` can SIGSEGV on shell entry** on some Linux systems, while building
  the shell environment rather than in anything this project owns. Sidestep the interactive
  shell:
  ```bash
  nix print-dev-env path:. > devenv.sh
  source devenv.sh
  ```
- **A system `LD_LIBRARY_PATH` SIGSEGVs the nix-built `charon` and `aeneas`.** If the
  environment sets something like `LD_LIBRARY_PATH=/usr/lib64:`, unset it first.
- **Lean's bundled `clang` can pick up the system `libclang-cpp`** when Lake compiles native
  code (Mathlib's `cache` executable, any `lean_exe`), failing on an undefined
  `llvm::sys::fs::getMainExecutable` symbol. Put Lean's own lib directory first:
  ```bash
  export LD_LIBRARY_PATH="$(lean --print-prefix)/lib:$LD_LIBRARY_PATH"
  ```
  Pure `.olean` elaboration (typechecking, the LSP) never invokes clang.
- Two CLI quirks that look like breakage but aren't: `charon` has no `--version` (it only
  takes subcommands), and `aeneas` spells it `-version` with a single dash.
