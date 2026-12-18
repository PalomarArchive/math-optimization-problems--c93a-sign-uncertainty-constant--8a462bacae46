# Third-Party Notices

This repository is licensed under the Apache License, Version 2.0 (see `LICENSE` and `NOTICE`).
The historical commit `167ebe10e4a89218fc0c6c87be806237e8753d5b` (`upper-bound-exact/` and `PROOF.md`) was originally published by G. Du under CC-BY-NC-SA-4.0 and remains preserved unchanged in git history; original material in this repository is licensed under the Apache License, Version 2.0 by G. Du from this release forward.

## 1. `sign-uncertainty-constant` (Apache-2.0, used in `upper-bound-lean/`)

The self-dual Gaussian definitions and Fourier-invariance lemmas
(`upper-bound-lean/SignUnc/Defs.lean`, `Gauss.lean`, `Upper.lean`, `Calc.lean`,
`Tail.lean`), Taylor/Hermite and grid/checker helpers (`TaylorN.lean`, `TaylorK.lean`, `Jets.lean`,
`PolySound.lean`, `SUCert/Jet.lean`, `SUCert/Grid.lean`, `SUCert/Chk.lean`, `SUCert/Chk3.lean`), and dyadic ball-arithmetic primitives
(`SUCert/IvalCore.lean`, `SignUnc/Ival/Sound.lean`, `SoundTrig.lean`) are adapted
from `sign-uncertainty-constant` (tag `v6`, commit
`93c4969f2305882083fe0a75a1a289a7f5b73725`,
`https://github.com/tejasvi/sign-uncertainty-constant/tree/93c4969f2305882083fe0a75a1a289a7f5b73725`)
by Tejasvi Singh Tomar, licensed under the Apache License, Version 2.0. Modified
by G. Du (2026) for Lean 4.36.0 `module` syntax, compiler-warning cleanliness,
and integration with the packed-integer certificate parameters.

## 2. `bck-sign-uncertainty-1d-lean4` (Apache-2.0, archived in `upper-bound-exact/`)

`upper-bound-exact/BCK-degree-16384.json` (SHA-256 `ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8`) is redistributed unmodified from `Hallllllll/bck-sign-uncertainty-1d-lean4` (`v1.0.0`, `doi:10.5281/zenodo.24581721`) under the Apache License, Version 2.0 (verbatim license retained at `THIRD_PARTY_LICENSES/APACHE-2.0-BCK2026.txt`).
