# Independent Verification Record

## 1. Lean 4 Clean-Room Verification (`lean/MathProof/PermCodeM75.lean`, 1,219 lines)
- **Toolchain:** `leanprover/lean4:v4.37.1` + Mathlib4 (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
- **Clean-room build:** Rebuilt from scratch with 0 precompiled `MathProof/*.olean` files. Full log in [`verification/cleanroom_lean_build.log`](verification/cleanroom_lean_build.log).
- **Forbidden-token scan:** Zero occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`.
- **Axioms:** `m75_lower_bound_78`, `clique_split_slice_upper_bound`, `m75_slice_decomposition_bound`, `normalized_inversion_slice_symmetry_reduction`, and `compat_graph_slice_upper_bound` depend strictly on `[propext, Classical.choice, Quot.sound]`.

## 2. Complete Zero-Search Certificate Verification (100% Coverage)
- **$S_6$ Classification Completeness (`certificates/verify_s6_cert.cpp` + `certificates/s6_cert.bin.zst`, 4.51 MiB):**
  - Verifies 100% completeness of `all_m65_18.txt` (12), `all_m65_17.txt` (229), `all_m65_16.txt` (6,431), and $M(6, 5) = 18$ with **ZERO search** in **6.66s** (`verification/verify_s6_cert.log`).
  - **Cross-architecture / cross-compiler verified:** Independently compiled and executed on both **Linux `x86_64` (GCC 11.4.0 & GitHub Actions GCC 14)** and **macOS `arm64` (Apple Clang 21.0.0)** — see [`verification/macos_arm64_clang21_cross_verify.log`](verification/macos_arm64_clang21_cross_verify.log).
- **Full 3,479-Case Upper Bound (`certificates/verify_full_cert.cpp` + `m75_cert.bin.zst`, 858 MiB attached to Release `v2.0.0`):**
  - Independently verified **all 12 size-18 + 229 size-17 + 3,238 size-16 cases** (incl. all 6,431→3,238 inversion witnesses and all 25,177 clique-splitting leaves; `1,037,787,428` independent-set color checks) with **ZERO search** in **1,198.92s** on 4 threads (`verification/verify_full_cert.log`).
  - Certificate SHA-256 (`certificates/SHA256SUMS`): `d33e76029dd4848272b237a26444b3490e6d405c2d8faa287fd15bcc8e443ff7  m75_cert.bin.zst`.

## 3. Compiler Warnings, Sanitizers (ASan/UBSan), and Sampled Cross-Checks
- **Strict compiler warnings:** All 10 C++ files (6 provers + 4 certificate tools) compile with **0 warnings** under `-std=c++17 -Wall -Wextra -Wpedantic -Wshadow -Wconversion -O2 -fopenmp`.
- **ASan + UBSan runtime audit:** `check_18_and_17_to_105`, `push_17_to_105`, and `finish_m75_105` passed full AddressSanitizer + UndefinedBehaviorSanitizer runs with **0 sanitizer errors**.
- **Sampled Python/CP-SAT suite (`scripts/verify.py`):** Explicitly scoped as a partial spot-check (78-codeword lower bound, catalog consistency, 72/72 size-18 direct omegas, 5/3,207 sampled non-hard size-16 codes, optional 7 CP-SAT slices). Full proof verification does **not** rely on `verify.py` — it is performed by `verify_s6_cert` and `verify_full_cert`.
