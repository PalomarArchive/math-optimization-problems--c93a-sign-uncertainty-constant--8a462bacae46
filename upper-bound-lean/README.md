# `upper-bound-lean` — `C_93a <= 758066089 / 2500000000`

Self-contained Lean 4.36.0 + Mathlib v4.36.0 package proving
`SignUncertaintyC93aUB.c93a_upper_bound`:

`c93aConst <= 758066089 / 2500000000` (`0.3032264356` exact).

## Build

```bash
lake exe cache get
lake build Challenge Solution
```

`Challenge.lean` defines the standalone Palomar specification (ending in `sorry`).
`Solution.lean` imports `SignUnc.SwarUpper` (never `Challenge`) and closes
`SignUncertaintyC93aUB.c93a_upper_bound` under standard axioms only
(`[propext, Classical.choice, Quot.sound]`). All 390 `.lean` files carry
the Lean 4.36.0 `module` header, with zero `sorry`, `admit`, `axiom`,
`native_decide`, `maxHeartbeats`, or `maxRecDepth` overrides in `Solution.lean`
and its import closure.

## Module Overview

- `SUCert/SwarCore.lean`, `SwarEval.lean`, `SwarChunk.lean`, `SwarBaseCore.lean` — zero-Mathlib packed-`Nat` Kronecker convolution, `O(n log n)` tree packers, `O(n)` chunked stream checkers, and polynomial bisection.
- `SUCert/SwarData.lean`, `SwarConsts.lean`, `SwarChirp_*.lean`, `SwarSp_*.lean`, `SwarEnv_*.lean`, `SwarFt_*.lean`, `SwarZone_*.lean`, `SwarBase.lean`, `SwarEntry.lean` — zero-Mathlib certificate data and `decide +kernel` checks.
- `SignUnc/Defs.lean`, `Gauss.lean`, `Upper.lean`, `Calc.lean`, `Tail.lean`, `TaylorN.lean`, `TaylorK.lean`, `Jets.lean`, `PolySound.lean`, `Ival/Sound.lean`, `Ival/SoundTrig.lean`, `SUCert/IvalCore.lean`, `SUCert/Jet.lean`, `SUCert/Grid.lean`, `SUCert/Chk.lean`, `SUCert/Chk3.lean` — adapted from `sign-uncertainty-constant` v6 (Apache-2.0).
- `SignUnc/SwarSound.lean`, `SwarAnalytic.lean`, `SwarBridge.lean`, `SwarCert.lean`, `SwarChunkSound.lean`, `SwarGroup.lean`, `SwarSpatial.lean`, `SwarAssemble.lean` — soundness theorems connecting packed-`Nat` checkers to `SignUnc.gsum`.
- `SignUnc/SwarUpper*.lean` — zone assembly, `g(0) < 0`, entry-cell positivity, and `[224, inf)` tail dominance.
