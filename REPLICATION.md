# Independent Replication Protocol (`REPLICATION.md`)

## Prerequisites
- **Lean 4:** `elan` with toolchain `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`; zero Mathlib downloads required).
- **Python:** Python 3.9+ (standard library only; zero external `pip` packages).
- **LaTeX (optional, for rebuilding the monograph):** `tectonic` (`tectonic -X compile main.tex --outdir build`).

## End-to-End Clean-Room Verification Commands

```bash
# 1. Verify cryptographic SHA-256 manifest
sha256sum -c CHECKSUMS.sha256

# 2. Build all default Lean 4.36.0 targets (autoImplicit=false, warningAsError=true)
lake build

# 3. Verify all 61 audited crown declarations strictly within [propext, Classical.choice, Quot.sound]
lake env lean -DwarningAsError=true VerifyAxioms.lean

# 4. Run independent Lean kernel checker on both the main library and Palomar Solution
lake env leanchecker --fresh Wave4Singularities
lake env leanchecker --fresh Solution

# 5. Run AST-audited zero-float, zero-ast.Div Python oracle + static token scan + live tamper tests
python3 scripts/verify_wave4_s1_s5.py --with-lean
```

All commands must exit with code `0`. Expected total clean build time on a 4-core CPU is ~3 minutes.
