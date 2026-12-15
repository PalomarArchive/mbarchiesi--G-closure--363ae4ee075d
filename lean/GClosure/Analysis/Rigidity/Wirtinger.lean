module

/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

/-!
# Wirtinger derivatives `∂` and `∂̄`

Extracted from `RiemannDynamics/Analysis/Sobolev/Wirtinger.lean`,
https://github.com/will1491/RiemannDynamics, commit
`b3fa37cc0f18a23ea66b654ea3f73eb472129010` (Apache 2.0).
Only the definitions and elementary holomorphic characterization are retained.


For a map `f : ℂ → ℂ` the **Wirtinger derivatives** are the two complex
combinations of the real partial derivatives `∂ₓf = (fderiv ℝ f z) 1` and
`∂ᵧf = (fderiv ℝ f z) I`:

* `dz f z   = ½ (∂ₓf − i ∂ᵧf)`   (the holomorphic derivative `∂`),
* `dzbar f z = ½ (∂ₓf + i ∂ᵧf)`  (the antiholomorphic derivative `∂̄`).

They are defined directly from Mathlib's real Fréchet derivative `fderiv ℝ`,
so they are total: at a point where `f` is not real-differentiable both
return the junk value `0`.

The central fact is the **holomorphic characterization**: a real-differentiable
`f` is complex-differentiable at `z` iff `dzbar f z = 0`, which is the
Cauchy–Riemann equation `(fderiv ℝ f z) I = I • (fderiv ℝ f z) 1`
(`differentiableOn_iff_dzbar_eq_zero`). Where `f` is holomorphic the
holomorphic Wirtinger derivative agrees with the ordinary complex derivative,
`dz f z = deriv f z`.

The Wirtinger derivatives are `ℝ`-linear, satisfy the Leibniz product rule and
the chain rule `∂(g∘f) = (∂g∘f)·∂f + (∂̄g∘f)·conj(∂̄f)`, and intertwine with
complex conjugation through `dz (conj ∘ f) = conj (dzbar f)` and
`dzbar (conj ∘ f) = conj (dz f)`. These identities are the calculus the
Beltrami equation `∂̄f = μ ∂f` and the Cauchy/Beurling transforms of the
analytic engine are written in.
-/

open Complex
open scoped ComplexConjugate

namespace GClosure.Analysis.Rigidity

variable {f g : ℂ → ℂ} {z : ℂ} {U : Set ℂ}

/-- The Wirtinger derivative `∂f = ½(∂ₓf − i ∂ᵧf)`, built from the real
Fréchet derivative of `f` in the directions `1` and `I`. -/
noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((fderiv ℝ f z) 1 - Complex.I * (fderiv ℝ f z) Complex.I)

/-- The Wirtinger derivative `∂̄f = ½(∂ₓf + i ∂ᵧf)`, built from the real
Fréchet derivative of `f` in the directions `1` and `I`. -/
noncomputable def dzbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((fderiv ℝ f z) 1 + Complex.I * (fderiv ℝ f z) Complex.I)

/-- The vanishing of `∂̄f` is exactly the Cauchy–Riemann equation in the form
`(fderiv ℝ f z) I = I • (fderiv ℝ f z) 1`. -/
theorem dzbar_eq_zero_iff_fderiv :
    dzbar f z = 0 ↔ (fderiv ℝ f z) Complex.I = Complex.I • (fderiv ℝ f z) 1 := by
  rw [dzbar, smul_eq_mul]
  set D1 := (fderiv ℝ f z) 1 with hD1
  set DI := (fderiv ℝ f z) Complex.I with hDI
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (by norm_num)
    · -- D1 + I * DI = 0  ⟹  DI = I * D1
      linear_combination (-Complex.I) * h + DI * Complex.I_mul_I
  · intro h
    right
    rw [h]
    linear_combination Complex.I_mul_I * D1

/-- `∂` is additive on real-differentiable functions. -/
theorem dz_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w => f w + g w) z = dz f z + dz g z := by
  simp only [dz, fderiv_fun_add hf hg, add_apply]
  ring

/-- `∂̄` is additive on real-differentiable functions. -/
theorem dzbar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dzbar (fun w => f w + g w) z = dzbar f z + dzbar g z := by
  simp only [dzbar, fderiv_fun_add hf hg, add_apply]
  ring

/-- **Holomorphic characterization, pointwise.** A real-differentiable function
is complex-differentiable at `z` iff its `∂̄`-derivative vanishes there. -/
theorem differentiableAt_iff_dzbar_eq_zero (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ dzbar f z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right hf,
    ← dzbar_eq_zero_iff_fderiv]

/-- **Holomorphic characterization.** On an open set a real-differentiable
function is holomorphic iff its `∂̄`-derivative vanishes identically:
`f` holomorphic ⇔ `∂̄ f = 0`. -/
theorem differentiableOn_iff_dzbar_eq_zero (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) :
    DifferentiableOn ℂ f U ↔ ∀ z ∈ U, dzbar f z = 0 := by
  constructor
  · intro hd z hz
    have hfz : DifferentiableAt ℂ f z := (hd z hz).differentiableAt (hU.mem_nhds hz)
    exact (differentiableAt_iff_dzbar_eq_zero
      (differentiableAt_complex_iff_differentiableAt_real.mp hfz).1).mp hfz
  · intro h z hz
    have hfr : DifferentiableAt ℝ f z := (hf z hz).differentiableAt (hU.mem_nhds hz)
    exact ((differentiableAt_iff_dzbar_eq_zero hfr).mpr (h z hz)).differentiableWithinAt


end GClosure.Analysis.Rigidity
