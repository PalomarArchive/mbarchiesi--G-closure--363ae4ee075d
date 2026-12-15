module

public import GClosure.Foundations.MatrixBasics
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

/-!
# Pull-back of weak gradients and of integrals by an invertible affine map of the plane

For an invertible `M : Mat 2 2` and `c : Vec 2` write `T y = matVecMul M y + c`.

## Proof routes

* **Measure.** `T` is a homeomorphism and a measurable equivalence of `Vec 2`, and
  `volume.map T = ENNReal.ofReal |(det M)⁻¹| • volume`
  (`MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar`,
  `Real.map_matrix_volume_pi_eq_smul_volume_pi` and translation invariance; look in
  `Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean` and
  `Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean`). Because `T` is a measurable
  equivalence, `lintegral_map_equiv` and `MeasurableEquiv.restrict_map` need no
  measurability of the integrand or of the set.
* **Weak gradient.** Given a test function `ψ` with `tsupport ψ ⊆ T ⁻¹' U`, put
  `φ = ψ ∘ T⁻¹`, smooth with compact support in `U`. By the chain rule
  `(fderiv ψ y) e_i = Σ_j M j i * (fderiv φ (T y)) e_j`. Change variables in both integrals,
  use the weak-derivative identity of `u` for each `j`, and linearity of the integral
  (this is where the local integrability of `u` and of `G` is used: a locally integrable
  function times a continuous compactly supported function is integrable).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Foundations

/-! ### The affine homeomorphism and its measure scaling (private helpers) -/

private lemma matVecMul_eq_mulVec (M : Mat 2 2) (y : Vec 2) : matVecMul M y = M *ᵥ y := rfl

private noncomputable def affCLM (M : Mat 2 2) : Vec 2 →L[ℝ] Vec 2 :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

private lemma affCLM_apply (M : Mat 2 2) (y : Vec 2) : affCLM M y = matVecMul M y := by
  simp only [affCLM, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  rfl

private lemma matVecMul_inv_cancel (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (y : Vec 2) :
    matVecMul M⁻¹ (matVecMul M y) = y := by
  rw [matVecMul_eq_mulVec, matVecMul_eq_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec]

private lemma matVecMul_cancel_inv (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (y : Vec 2) :
    matVecMul M (matVecMul M⁻¹ y) = y := by
  rw [matVecMul_eq_mulVec, matVecMul_eq_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec]

/-- The affine homeomorphism `y ↦ M y + c`. -/
private noncomputable def affHomeo (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2) :
    Vec 2 ≃ₜ Vec 2 where
  toFun y := matVecMul M y + c
  invFun x := matVecMul M⁻¹ (x - c)
  left_inv y := by
    simp only [add_sub_cancel_right]
    exact matVecMul_inv_cancel M hM y
  right_inv x := by
    simp only
    rw [matVecMul_cancel_inv M hM, sub_add_cancel]
  continuous_toFun := by
    have h : Continuous fun y => affCLM M y + c := (affCLM M).continuous.add continuous_const
    simpa only [affCLM_apply] using h
  continuous_invFun := by
    have h : Continuous fun x => affCLM M⁻¹ (x - c) :=
      (affCLM M⁻¹).continuous.comp (continuous_id.sub continuous_const)
    simpa only [affCLM_apply] using h

private lemma affHomeo_apply (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2) (y : Vec 2) :
    affHomeo M hM c y = matVecMul M y + c := rfl

private lemma affHomeo_symm_apply (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2)
    (x : Vec 2) : (affHomeo M hM c).symm x = matVecMul M⁻¹ (x - c) := rfl

/-- The affine map as a measurable equivalence. -/
private noncomputable def affEquiv (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2) :
    Vec 2 ≃ᵐ Vec 2 :=
  (affHomeo M hM c).toMeasurableEquiv

private lemma affEquiv_apply (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2) (y : Vec 2) :
    affEquiv M hM c y = matVecMul M y + c := rfl

private lemma map_affEquiv (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2) :
    Measure.map (affEquiv M hM c) (volume : Measure (Vec 2)) =
      ENNReal.ofReal |(Matrix.det M)⁻¹| • (volume : Measure (Vec 2)) := by
  have hfun : (affEquiv M hM c : Vec 2 → Vec 2) = (fun x => x + c) ∘ (Matrix.toLin' M) := by
    funext y
    rw [affEquiv_apply, Function.comp_apply, Matrix.toLin'_apply]
    rfl
  have hL : Measurable (Matrix.toLin' M) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' M)).measurable
  rw [hfun, ← Measure.map_map (measurable_add_const c) hL,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hM, Measure.map_smul, map_add_right_eq_self]
  exact (measurable_add_const c).aemeasurable

private lemma map_affEquiv_restrict (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2)
    (S : Set (Vec 2)) :
    Measure.map (affEquiv M hM c) (volume.restrict {y : Vec 2 | matVecMul M y + c ∈ S}) =
      ENNReal.ofReal |(Matrix.det M)⁻¹| • volume.restrict S := by
  rw [← Measure.restrict_smul, ← map_affEquiv M hM c, MeasurableEquiv.restrict_map]
  rfl

private lemma integral_comp_aff (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2)
    (S : Set (Vec 2)) (f : Vec 2 → ℝ) :
    ∫ y in {y : Vec 2 | matVecMul M y + c ∈ S}, f (matVecMul M y + c) =
      (ENNReal.ofReal |(Matrix.det M)⁻¹|).toReal * ∫ x in S, f x := by
  rw [← smul_eq_mul, ← integral_smul_measure, ← map_affEquiv_restrict M hM c S,
    integral_map_equiv]
  rfl

/-- A locally integrable function on `U` times a continuous function with compact support
in `U` is integrable on `U`. -/
private lemma integrable_restrict_mul {U : Set (Vec 2)} {h m : Vec 2 → ℝ}
    (hh : LocallyIntegrableOn h U) (hm : Continuous m) (hcs : HasCompactSupport m)
    (hts : tsupport m ⊆ U) : Integrable (fun x => h x * m x) (volume.restrict U) := by
  have hon : IntegrableOn (fun x => h x * m x) (tsupport m) :=
    (hh.integrableOn_compact_subset hts hcs).mul_continuousOn hm.continuousOn hcs
  have hsupp : Function.support (fun x => h x * m x) ⊆ tsupport m := by
    intro x hx
    apply subset_tsupport m
    simp only [Function.mem_support] at hx ⊢
    intro hmx
    apply hx
    simp [hmx]
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp hon).integrableOn

/-- Change of variables for an invertible affine map of the plane, for `[0,∞]`-valued
integrands, on arbitrary sets. -/
theorem lintegral_comp_affine (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2)
    (S : Set (Vec 2)) (F : Vec 2 → ℝ≥0∞) :
    ∫⁻ y in {y : Vec 2 | matVecMul M y + c ∈ S}, F (matVecMul M y + c) =
      ENNReal.ofReal |(Matrix.det M)⁻¹| * ∫⁻ x in S, F x := by
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← map_affEquiv_restrict M hM c S, lintegral_map_equiv]
  rfl

/-- Membership in `L^p` is preserved by an invertible affine change of variables. -/
theorem memLp_comp_affine (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2)
    {S : Set (Vec 2)} {F : Vec 2 → ℝ} {p : ℝ≥0∞} (hF : MemLp F p (volume.restrict S)) :
    MemLp (fun y => F (matVecMul M y + c)) p
      (volume.restrict {y : Vec 2 | matVecMul M y + c ∈ S}) := by
  have h1 : MemLp F p (ENNReal.ofReal |(Matrix.det M)⁻¹| • volume.restrict S) :=
    hF.smul_measure ENNReal.ofReal_ne_top
  rw [← map_affEquiv_restrict M hM c S, MeasurableEquiv.memLp_map_measure_iff] at h1
  exact h1

/-- An almost everywhere property on `S` pulls back to the preimage of `S`. -/
theorem ae_restrict_comp_affine (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2)
    {S : Set (Vec 2)} {P : Vec 2 → Prop} (hP : ∀ᵐ x ∂(volume.restrict S), P x) :
    ∀ᵐ y ∂(volume.restrict {y : Vec 2 | matVecMul M y + c ∈ S}), P (matVecMul M y + c) := by
  have h1 : ∀ᵐ x ∂(ENNReal.ofReal |(Matrix.det M)⁻¹| • volume.restrict S), P x :=
    Measure.ae_smul_measure hP _
  rw [← map_affEquiv_restrict M hM c S] at h1
  exact (affEquiv M hM c).measurableEmbedding.ae_map_iff.mp h1

/-- **Affine pull-back of a weak gradient.** If `G` is the weak gradient of `u` on the open
set `U`, then `y ↦ u (M y + c)` has the weak gradient `y ↦ Mᵀ G (M y + c)` on the preimage
of `U`. -/
theorem HasWeakGradientOn.comp_affine {U : Set (Vec 2)} (hU : IsOpen U) {u : Vec 2 → ℝ}
    {G : Vec 2 → Vec 2} (hG : HasWeakGradientOn U u G)
    (hu : LocallyIntegrableOn u U)
    (hGint : ∀ i : Fin 2, LocallyIntegrableOn (fun x => G x i) U)
    (M : Mat 2 2) (hM : Matrix.det M ≠ 0) (c : Vec 2) :
    HasWeakGradientOn {y : Vec 2 | matVecMul M y + c ∈ U}
      (fun y => u (matVecMul M y + c))
      (fun y i => ∑ j : Fin 2, G (matVecMul M y + c) j * M j i) := by
  intro i ψ hψ hψc hψs
  beta_reduce
  set T := affHomeo M hM c with hTdef
  have hTsymm_fun : (T.symm : Vec 2 → Vec 2) = fun x => affCLM M⁻¹ (x - c) := by
    funext x
    rw [affCLM_apply]
    rfl
  have hT_fun : (T : Vec 2 → Vec 2) = fun y => affCLM M y + c := by
    funext y
    rw [affCLM_apply]
    rfl
  have hTsymm_cd : ContDiff ℝ (⊤ : ℕ∞) (T.symm : Vec 2 → Vec 2) := by
    rw [hTsymm_fun]
    exact (affCLM M⁻¹).contDiff.comp (contDiff_id.sub contDiff_const)
  have hT_fd : ∀ y, HasFDerivAt (T : Vec 2 → Vec 2) (affCLM M) y := by
    intro y
    rw [hT_fun]
    exact (affCLM M).hasFDerivAt.add_const c
  obtain ⟨φ, hφdef⟩ : ∃ φ : Vec 2 → ℝ, φ = ψ ∘ T.symm := ⟨_, rfl⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hφdef ▸ hψ.comp hTsymm_cd
  have hφc : HasCompactSupport φ := hφdef ▸ hψc.comp_homeomorph T.symm
  have hφs : tsupport φ ⊆ U := by
    intro x hx
    rw [hφdef, tsupport_comp_eq_preimage] at hx
    have h2 : T (T.symm x) ∈ U := hψs hx
    rwa [Homeomorph.apply_symm_apply] at h2
  have hψφ : ∀ y, ψ y = φ (T y) := fun y => by
    rw [hφdef, Function.comp_apply, Homeomorph.symm_apply_apply]
  have hderiv : ∀ y, fderiv ℝ ψ y (basisVec i) =
      ∑ j : Fin 2, M j i * fderiv ℝ φ (T y) (basisVec j) := by
    intro y
    have hψeq : ψ = φ ∘ T := funext hψφ
    have hφd : DifferentiableAt ℝ φ (T y) := hφ.differentiable (by simp) _
    rw [hψeq, fderiv_comp y hφd (hT_fd y).differentiableAt, (hT_fd y).fderiv,
      ContinuousLinearMap.comp_apply]
    have hcol : affCLM M (basisVec i) = ∑ j : Fin 2, M j i • basisVec j := by
      rw [affCLM_apply]
      funext k
      fin_cases i <;> fin_cases k <;>
        simp [matVecMul, basisVec_apply, Finset.sum_apply]
    rw [hcol, map_sum]
    simp [map_smul]
  have hL : ∫ y in {y : Vec 2 | matVecMul M y + c ∈ U},
      u (matVecMul M y + c) * fderiv ℝ ψ y (basisVec i) =
      (ENNReal.ofReal |(Matrix.det M)⁻¹|).toReal *
        ∫ x in U, u x * ∑ j : Fin 2, M j i * fderiv ℝ φ x (basisVec j) := by
    rw [← integral_comp_aff M hM c U
      (fun x => u x * ∑ j : Fin 2, M j i * fderiv ℝ φ x (basisVec j))]
    congr 1
    funext y
    rw [hderiv y]
    rfl
  have hR : ∫ y in {y : Vec 2 | matVecMul M y + c ∈ U},
      (∑ j : Fin 2, G (matVecMul M y + c) j * M j i) * ψ y =
      (ENNReal.ofReal |(Matrix.det M)⁻¹|).toReal *
        ∫ x in U, (∑ j : Fin 2, G x j * M j i) * φ x := by
    rw [← integral_comp_aff M hM c U (fun x => (∑ j : Fin 2, G x j * M j i) * φ x)]
    congr 1
    funext y
    rw [hψφ y]
    rfl
  have hI1 : ∀ j : Fin 2,
      Integrable (fun x => u x * fderiv ℝ φ x (basisVec j)) (volume.restrict U) := by
    intro j
    exact integrable_restrict_mul hu
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ (basisVec j))
      ((tsupport_fderiv_apply_subset ℝ (basisVec j)).trans hφs)
  have hI2 : ∀ j : Fin 2, Integrable (fun x => G x j * φ x) (volume.restrict U) := by
    intro j
    exact integrable_restrict_mul (hGint j) hφ.continuous hφc hφs
  have hcore : ∫ x in U, u x * ∑ j : Fin 2, M j i * fderiv ℝ φ x (basisVec j) =
      -∫ x in U, (∑ j : Fin 2, G x j * M j i) * φ x := by
    calc ∫ x in U, u x * ∑ j : Fin 2, M j i * fderiv ℝ φ x (basisVec j)
        = ∫ x in U, ∑ j : Fin 2, M j i * (u x * fderiv ℝ φ x (basisVec j)) := by
          refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin 2, M j i * ∫ x in U, u x * fderiv ℝ φ x (basisVec j) := by
          rw [integral_finsetSum _ (fun j _ => (hI1 j).const_mul (M j i))]
          exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      _ = ∑ j : Fin 2, M j i * (-∫ x in U, G x j * φ x) := by
          exact Finset.sum_congr rfl fun j _ => by
            rw [show ∫ x in U, u x * fderiv ℝ φ x (basisVec j) = -∫ x in U, G x j * φ x
              from hG j φ hφ hφc hφs]
      _ = -∑ j : Fin 2, M j i * ∫ x in U, G x j * φ x := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = -∫ x in U, ∑ j : Fin 2, M j i * (G x j * φ x) := by
          rw [integral_finsetSum _ (fun j _ => (hI2 j).const_mul (M j i))]
          congr 1
          exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
      _ = -∫ x in U, (∑ j : Fin 2, G x j * M j i) * φ x := by
          apply congrArg Neg.neg
          refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
  rw [hL, hR, hcore, mul_neg]

end GClosure.Foundations
