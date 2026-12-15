module

public import GClosure.Foundations.TorusSlicing
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.LineDeriv.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Weak gradients of Lipschitz functions and the curl-free identity

`Vec n = Fin n → ℝ` carries Mathlib's sup norm; `LipschitzWith` below refers to it, and
`‖basisVec i‖ = 1`. The weak derivative `HasWeakPartialDerivOn U i u g` is defined in
`GClosure/Foundations/TorusSlicing.lean`: for every smooth `φ` with compact support and
`tsupport φ ⊆ U`, `∫ x in U, u x * (fderiv ℝ φ x) (basisVec i) = - ∫ x in U, g x * φ x`.

## Proof routes

* **B1.** Mathlib's `LipschitzWith.integral_lineDeriv_mul_eq`
  (`Mathlib/Analysis/Calculus/Rademacher.lean`): for `f` Lipschitz and `g` Lipschitz with
  compact support, `∫ lineDeriv ℝ f x v * g x ∂μ = ∫ lineDeriv ℝ g x (-v) * f x ∂μ`.
  A smooth compactly supported `φ` is Lipschitz (`ContDiff.lipschitzWith_of_hasCompactSupport`)
  and `lineDeriv ℝ φ x (-v) = - (fderiv ℝ φ x) v` (`DifferentiableAt.lineDeriv_eq_fderiv`).
  Bound: `norm_lineDeriv_le_of_lipschitz`. Measurability: `measurable_lineDeriv`.
* **Affine pieces.** If `u` agrees with an affine function on an open set, its line
  derivatives there are those of the affine function (`Filter.EventuallyEq.lineDeriv_eq`
  or directly from `HasLineDerivAt`).
* **B3.** Use the definition of the weak derivative twice: with index `i` and the test
  function `x ↦ (fderiv ℝ φ x) (basisVec j)`, and with index `j` and the test function
  `x ↦ (fderiv ℝ φ x) (basisVec i)`. Both test functions are smooth, with topological
  support inside `tsupport φ`. The two left-hand sides agree because second derivatives of
  a smooth function are symmetric (`ContDiffAt.isSymmSndFDerivAt`, `second_derivative_symmetric`).
  No integrability is needed for this form of the identity.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Foundations

/-! ## 1. Lipschitz functions (B1) -/

/-- The line derivatives of a Lipschitz function are its weak partial derivatives. -/
theorem hasWeakPartialDerivOn_univ_of_lipschitz {n : ℕ} {K : ℝ≥0} {u : Vec n → ℝ}
    (hu : LipschitzWith K u) (i : Fin n) :
    HasWeakPartialDerivOn Set.univ i u (fun x => lineDeriv ℝ u x (basisVec i)) := by
  intro φ hφ hc _hsupp
  obtain ⟨D, hφlip⟩ : ∃ D, LipschitzWith D φ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have key := LipschitzWith.integral_lineDeriv_mul_eq (μ := MeasureTheory.volume) hu hφlip hc
    (basisVec i)
  simp only [Measure.restrict_univ]
  rw [key]
  simp_rw [hφd.differentiableAt.lineDeriv_eq_fderiv, map_neg, neg_mul, integral_neg,
    mul_comm (u _), neg_neg]

/-- A Lipschitz function has a weak gradient on the whole space, given by its line
derivatives along the coordinate directions. -/
theorem hasWeakGradientOn_univ_of_lipschitz {n : ℕ} {K : ℝ≥0} {u : Vec n → ℝ}
    (hu : LipschitzWith K u) :
    HasWeakGradientOn Set.univ u (fun x i => lineDeriv ℝ u x (basisVec i)) := by
  intro i
  exact hasWeakPartialDerivOn_univ_of_lipschitz hu i

/-- The coordinate line derivatives of a `K`-Lipschitz function are bounded by `K`. -/
theorem abs_lineDeriv_basisVec_le_of_lipschitz {n : ℕ} {K : ℝ≥0} {u : Vec n → ℝ}
    (hu : LipschitzWith K u) (x : Vec n) (i : Fin n) :
    |lineDeriv ℝ u x (basisVec i)| ≤ K := by
  have h := norm_lineDeriv_le_of_lipschitz ℝ (x₀ := x) (v := basisVec i) hu
  have h1 : ‖basisVec (d := n) i‖ = 1 := by
    simp [basisVec, Pi.norm_single]
  rw [h1, mul_one, Real.norm_eq_abs] at h
  exact h

theorem measurable_lineDeriv_basisVec {n : ℕ} {u : Vec n → ℝ} (hu : Continuous u)
    (i : Fin n) : Measurable (fun x => lineDeriv ℝ u x (basisVec i)) := by
  exact measurable_lineDeriv hu

/-- Where a function agrees with an affine function on an open set, its coordinate line
derivatives are the coefficients of the affine function. -/
theorem lineDeriv_basisVec_eq_of_eqOn_affine {n : ℕ} {u : Vec n → ℝ} {V : Set (Vec n)}
    (hV : IsOpen V) {c : ℝ} {a : Vec n} (h : ∀ x ∈ V, u x = c + ∑ j, a j * x j)
    {x : Vec n} (hx : x ∈ V) (i : Fin n) :
    lineDeriv ℝ u x (basisVec i) = a i := by
  have hf : HasLineDerivAt ℝ (fun y : Vec n => c + ∑ j, a j * y j) (a i) x (basisVec i) := by
    unfold HasLineDerivAt
    have hfun : (fun t : ℝ => c + ∑ j, a j * (x + t • basisVec i) j) =
        fun t => (c + ∑ j, a j * x j) + a i * t := by
      funext t
      simp [basisVec_apply, mul_add, Finset.sum_add_distrib, mul_ite]
      ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (a i)).const_add (c + ∑ j, a j * x j)
  have hev : u =ᶠ[𝓝 x] (fun y : Vec n => c + ∑ j, a j * y j) := by
    filter_upwards [hV.mem_nhds hx] with y hy using h y hy
  rw [hev.lineDeriv_eq, hf.lineDeriv]

/-! ## 2. Changing a weak derivative on a null set -/

/-- A function that agrees almost everywhere on `U` with a weak partial derivative is a
weak partial derivative. -/
theorem HasWeakPartialDerivOn.congr_ae {n : ℕ} {U : Set (Vec n)} {i : Fin n}
    {u g g' : Vec n → ℝ} (h : HasWeakPartialDerivOn U i u g)
    (hgg' : g =ᵐ[MeasureTheory.volume.restrict U] g') :
    HasWeakPartialDerivOn U i u g' := by
  intro φ hφ hc hsupp
  rw [h φ hφ hc hsupp]
  congr 1
  exact integral_congr_ae (hgg'.mono fun x hx => by simp only [hx])

/-- A field that agrees almost everywhere on `U` with a weak gradient is a weak gradient. -/
theorem HasWeakGradientOn.congr_ae {n : ℕ} {U : Set (Vec n)} {u : Vec n → ℝ}
    {G G' : Vec n → Vec n} (h : HasWeakGradientOn U u G)
    (hGG' : G =ᵐ[MeasureTheory.volume.restrict U] G') :
    HasWeakGradientOn U u G' := by
  intro i
  exact (h i).congr_ae (hGG'.mono fun x hx => by simp only [hx])

/-! ## 3. The curl-free identity (B3) -/

/-- **Curl-free identity.** If `G` is the weak gradient of `u` on `U`, then
`∫_U G_i ∂_j φ = ∫_U G_j ∂_i φ` for every smooth `φ` with compact support in `U`. -/
theorem HasWeakGradientOn.setIntegral_mul_fderiv_comm {n : ℕ} {U : Set (Vec n)}
    {u : Vec n → ℝ} {G : Vec n → Vec n} (hG : HasWeakGradientOn U u G)
    {φ : Vec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ U) (i j : Fin n) :
    ∫ x in U, G x i * (fderiv ℝ φ x) (basisVec j) ∂MeasureTheory.volume =
      ∫ x in U, G x j * (fderiv ℝ φ x) (basisVec i) ∂MeasureTheory.volume := by
  have hψ : ∀ k : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x => (fderiv ℝ φ x) (basisVec k)) :=
    fun k => (hφ.fderiv_right le_rfl).clm_apply contDiff_const
  have hψc : ∀ k : Fin n, HasCompactSupport (fun x => (fderiv ℝ φ x) (basisVec k)) :=
    fun k => hc.fderiv_apply (𝕜 := ℝ) (basisVec k)
  have hψs : ∀ k : Fin n, tsupport (fun x => (fderiv ℝ φ x) (basisVec k)) ⊆ U :=
    fun k => (tsupport_fderiv_apply_subset ℝ (basisVec k)).trans hsupp
  have e1 := hG i _ (hψ j) (hψc j) (hψs j)
  have e2 := hG j _ (hψ i) (hψc i) (hψs i)
  have hsymm : ∀ x : Vec n, (fderiv ℝ (fun y => (fderiv ℝ φ y) (basisVec j)) x) (basisVec i) =
      (fderiv ℝ (fun y => (fderiv ℝ φ y) (basisVec i)) x) (basisVec j) := by
    intro x
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero).differentiableAt
    have hdj : HasFDerivAt (fun y => (fderiv ℝ φ y) (basisVec j))
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec j)).hasFDerivAt.comp x hfd2.hasFDerivAt
    have hdi : HasFDerivAt (fun y => (fderiv ℝ φ y) (basisVec i))
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec i)).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).hasFDerivAt.comp x hfd2.hasFDerivAt
    rw [hdj.fderiv, hdi.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (ContDiffAt.isSymmSndFDerivAt hφ.contDiffAt (by simp)).eq _ _
  simp_rw [hsymm] at e1
  rw [← neg_inj, ← e1, e2]

end GClosure.Foundations
