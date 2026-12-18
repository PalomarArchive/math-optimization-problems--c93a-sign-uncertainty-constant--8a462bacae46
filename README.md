# Positive Sign Uncertainty Constant Upper Bound in Dimension 1 (`C_93a`)

## Primary Formalization: `upper-bound-lean/` (Lean 4.36.0)

Self-contained Lean 4.36.0 + Mathlib v4.36.0 formalization in [`upper-bound-lean/`](upper-bound-lean/) establishing the unconditional upper bound

$$
C_{93a} = A_+(1)^2 \le \frac{758066089}{2500000000} = 0.3032264356
$$

for the one-dimensional squared positive sign uncertainty constant (`teorth/optimizationproblems`, `constants/93a.md`).

The witness is an explicit self-dual combination of 5,405 Gaussian pairs with exact 48-bit dyadic rational coefficients (`r = 27533/50000 = 0.55066`), organized into 12 uniform arithmetic progressions (`a in {1/4, 1/2, 1, ..., 512}`) plus one wide tail pair (`a = 1/1024, s = 220`). Positivity on `[r, 224]` is verified across 16,103 cells inside Lean via packed-`Nat` Bluestein FFT and Kronecker `Nat.mul` convolutions with 3-zone degree-14 Taylor bisection, and `[224, inf)` is handled analytically.

### Building `upper-bound-lean/`

```bash
cd upper-bound-lean
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
```

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for the module overview and [`NOTICE`](NOTICE) / [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) for upstream Apache-2.0 attributions.

## Archived Static Certificate: `upper-bound-exact/`

The earlier static exact-rational + Arb verification release (`C_93a <= 60695981701005691 / 200000000000000000 = 0.303479908505028455*`, commit `167ebe10e4a89218fc0c6c87be806237e8753d5b`) is retained unmodified in `upper-bound-exact/` and [`PROOF.md`](PROOF.md) for historical reproducibility, and is superseded by [`upper-bound-lean/`](upper-bound-lean/).

## Integrity

`SHA256SUMS.txt` at the repository root covers all tracked files across the repository outside itself. `upper-bound-lean/SHA256SUMS.txt` covers all tracked files inside `upper-bound-lean/` outside itself.

## AI Assistance

Prepared with AI assistance.

## License

Apache License, Version 2.0 (see [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)). Commit `167ebe10e4a89218fc0c6c87be806237e8753d5b` (`upper-bound-exact/`) was originally released by G. Du under CC-BY-NC-SA-4.0 and remains intact in git history; from this release forward, the repository is licensed under the Apache License, Version 2.0.
