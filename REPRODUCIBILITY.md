# Reproducibility Guide

## 1. Clean-Room Lean 4 Structural Core + Lower Bound `>= 78`
```bash
git clone https://github.com/VyMath/permcode-m75-105.git
cd permcode-m75-105/lean
lake exe cache get
lake build MathProof.PermCodeM75
lake env lean --stdin << 'LEAN'
import MathProof.PermCodeM75
#print axioms PermCodeM75.m75_lower_bound_78
#print axioms PermCodeM75.clique_split_slice_upper_bound
#print axioms PermCodeM75.m75_slice_decomposition_bound
LEAN
```

## 2. Zero-Search Verification of $S_6$ Classification Completeness (~7s)
```bash
cd ../certificates
g++ -std=c++17 -Wall -Wextra -Wpedantic -Wshadow -Wconversion -O2 verify_s6_cert.cpp -o verify_s6_cert
zstd -dc s6_cert.bin.zst > s6_cert.bin
./verify_s6_cert s6_cert.bin
```

## 3. Zero-Search Verification of ALL 3,479 Upper-Bound Cases (~20 min on 4 threads)
Download `m75_cert.bin.zst` (858 MiB) from the [v2.0.0 GitHub Release](https://github.com/VyMath/permcode-m75-105/releases/tag/v2.0.0) and check its SHA-256 against `certificates/SHA256SUMS`:
```bash
sha256sum -c SHA256SUMS --ignore-missing
g++ -std=c++17 -Wall -Wextra -Wpedantic -Wshadow -Wconversion -O2 -fopenmp verify_full_cert.cpp -o verify_full_cert
OMP_NUM_THREADS=4 ./verify_full_cert m75_cert.bin.zst
```

## 4. Regenerating Certificates from Scratch (Optional)
See `certificates/README.md` for `emit_s6_cert.cpp` (~5s) and `emit_m75_cert.cpp` (~10.5 min on 4 threads).

## 5. Checksum Verification
```bash
cd ..
sha256sum -c SHA256SUMS
```
