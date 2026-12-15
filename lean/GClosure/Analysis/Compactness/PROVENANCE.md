# Compactness source and extraction

The files under `EllipticPdes/` are adapted from Alejandro Soto Franco's
[EllipticPDE](https://github.com/alejandro-soto-franco/EllipticPDE), commit
`ec784093f30308ef770ff855ce624725adf6f870`, `lean/EllipticPdes/`.
The upstream copyright notices are retained; the Apache 2.0 license is supplied
in `LICENSE.Apache-2.0`.

The upstream source targets Lean 4.35.0-rc3. This copy targets this project's
Lean/mathlib 4.35.0-rc2. Its local import paths have the prefix
`GClosure.Analysis.Compactness.`; the upstream declaration namespaces remain
`EllipticPdes`.

Extraction boundaries:

* `Spectrum/RellichDischarge.lean` retains the proof through
  `Sobolev.embL2_isCompact`; the unrelated Fredholm/spectral applications are
  omitted, and its `Spectrum` import is replaced by `Sobolev.Basic` and
  Mathlib compact-operator definitions. The tiny `coordL` and `embL2` projection
  definitions are extracted from upstream `Existence/FullOp.lean` and
  `Fredholm/Compactness.lean`.
* `Sobolev/GraphLattice.lean` retains the mollification section through
  `H1Graph.mem_H01_of_hasCompactSupport`; the unrelated truncation and level-set
  theorems and their imports are omitted.
* Other vendored files initially retain their full upstream statements/proofs.
* `Rellich.lean` adds project-facing subsequence theorems. The weak-gradient
  theorem consumes distributional `HasWeakFDerivOn`, proves graph-closure
  membership by mollification, and uses the proved compact embedding.

`WeakGradientBridge.lean` adds an explicit Lebesgue-measure-preserving change
of coordinates from the project's `Vec 2` plane to `ℂ`, transports the actual
`HasWeakPartialDerivOn` identity, and combines the two coordinates using
`HasWeakFDerivOn.of_basis`. It depends on no Weyl or holomorphic regularity proof.

This establishes compactness for zero-boundary graph functions and compactly
supported genuine weak-gradient functions on bounded open sets, and provides
the conversion from the project's own weak-gradient predicate. Applying it to
periodic correctors still requires cutoff localization, the resulting uniform
L² bounds, and transport of the convergent subsequence back to the cell. It does
not assert that arbitrary H1 functions on a square have zero boundary trace.

Separately, [WeakCompactnessL2.lean](WeakCompactnessL2.lean) adapts weak sequential
compactness in Hilbert spaces and Mazur’s lemma from Will (Ziang) Li’s
`RiemannDynamics/Analysis/WeakLimits/WeakCompactness.lean` (commit `33290e5`,
Apache 2.0). The file retains the upstream copyright notice.
