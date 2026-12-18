# `upper-bound-lean` — `C_93a <= 758066089 / 2500000000`

Proves `SignUncertaintyC93aUB.c93a_upper_bound` in Lean 4.36.0 (`Mathlib v4.36.0`):

`c93aConst <= 758066089 / 2500000000` (`0.3032264356` exact),

where `c93aConst = A_+(1)^2` is the squared one-dimensional positive sign uncertainty constant (`teorth/optimizationproblems` constant `93a`). See the root [`README.md`](../README.md) for the prior-bounds table and relationship to the archived static certificate in `../upper-bound-exact/`.

## Build

Requires Lean `v4.36.0` and the Mathlib revision pinned in `lake-manifest.json`. From this directory:

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
```

External specification checking is not run by `lake build` and must be run separately against `comparator.json` with Comparator.

## Verification Boundary

- **Specification and proof**: `Challenge.lean` defines the Comparator specification (`comparator.json`), and is the only file containing a placeholder `sorry`. `Solution.lean` imports `SignUnc.SwarUpper` (covering `Solution.lean` plus 388 supporting modules, 389 files in the proof closure; `Challenge.lean` excluded) and proves `SignUncertaintyC93aUB.c93a_upper_bound` using the three standard axioms `[propext, Classical.choice, Quot.sound]`. All 390 `.lean` files carry the Lean 4.36.0 `module` header.
- **Certificate structure**: The witness has 5,453 Gaussian-pair entries (5,405 with nonzero coefficients; 16 zero-coefficient slots in `SG10` and 32 in `SG11`) across 12 uniform grids (`a in {1/4, 1/2, ..., 512}`) plus one additional tail pair (`a = 1/1024, s = 220`). Positivity on `[r, 224]` (`r = 27533/50000 = 0.55066`) covers 16,103 cells (7,909 in zone A, 3,072 in zone B, 5,121 in zone C, and 1 entry cell; see `SignUnc/SwarUpper*.lean`), and `[224, inf)` is proved analytically in `SignUnc/SwarUpperBase.lean`.
- **Eventual nonnegativity**: In `Challenge.lean`, `c93aConst` explicitly requires both `f` and `fourierRe f` to be eventually nonnegative so that the sets passed to `Real.sInf` in `signRadius` are nonempty.
- **Upstream legacy declarations**: `SignUnc/Defs.lean` retains unused upstream declarations from Tomar (`MainStatement`, `UpperStatement`, `LowerStatementWeak`, `Sr`, `ExtremizerHyp`, `Class611`, `C611`) referencing earlier bounds; none of them are used in `SignUncertaintyC93aUB.c93a_upper_bound`.
- **Offline data**: The offline witness-search and Arb pre-check scripts are not included in this repository; `Solution.lean` checks all certificate inequalities inside Lean via `decide +kernel`.
- **Review status**: No independent referee report is included (`review.status: "unreviewed"`).

## Module Overview

The `SUCert` modules do not import Mathlib.

- `SUCert/SwarCore.lean`, `SwarEval.lean`, `SwarChunk.lean`, `SwarBaseCore.lean` — Packed-integer Kronecker convolution, tree packers, chunked stream checkers, and polynomial bisection.
- `SUCert/SwarData.lean`, `SwarConsts.lean`, `SwarChirp_*.lean`, `SwarSp_*.lean`, `SwarEnv_*.lean`, `SwarFt_*.lean`, `SwarZone_*.lean`, `SwarBase.lean`, `SwarEntry.lean` — Certificate data and `decide +kernel` checks for Bluestein chirp reduction with packed-integer convolution.
- `SignUnc/Defs.lean`, `Gauss.lean`, `Upper.lean`, `Calc.lean`, `Tail.lean`, `TaylorN.lean`, `TaylorK.lean`, `Jets.lean`, `PolySound.lean`, `Ival/Sound.lean`, `Ival/SoundTrig.lean`, `SUCert/IvalCore.lean`, `SUCert/Jet.lean`, `SUCert/Grid.lean`, `SUCert/Chk.lean`, `SUCert/Chk3.lean` — Adapted from Tejasvi Singh Tomar's `sign-uncertainty-constant` v6 (Apache-2.0; see `../NOTICE` and `../THIRD_PARTY_NOTICES.md`).
- `SignUnc/SwarSound.lean`, `SwarAnalytic.lean`, `SwarBridge.lean`, `SwarCert.lean`, `SwarChunkSound.lean`, `SwarGroup.lean`, `SwarSpatial.lean`, `SwarAssemble.lean` — Soundness theorems connecting packed-integer checkers to `SignUnc.gsum`.
- `SignUnc/SwarUpper*.lean` — Zone assembly across the 16,103 cells, `g(0) < 0`, entry-cell positivity, and `[224, inf)` tail dominance.

## AI Assistance

Prepared with AI assistance.

## License

Apache License, Version 2.0. See [`../LICENSE`](../LICENSE), [`../NOTICE`](../NOTICE), and [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md).
