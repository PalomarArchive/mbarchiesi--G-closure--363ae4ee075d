module

public import GClosure.Foundations.LipschitzWeakGradient
public import GClosure.Homogenization.PeriodicRescalingAndMollification
public import GClosure.LocalClosure.Inclusion
public import GClosure.LocalClosure.QuasiconvexMidpoint

@[expose] public section

/-!
# Periodic extension of zero-boundary Lipschitz tests

The fractional-part extension gives a periodic Sobolev corrector whose gradient agrees
with the test gradient on the open unit cube and is bounded on the whole space.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization.Variational (PeriodicCorrector)

private theorem lipschitzWith_fractVec_comp {m n : ℕ} (φ : ZeroBoundaryLipschitz m n)
    {K : ℝ≥0} (hK : LipschitzWith K φ.val) :
    LipschitzWith (K + K) (φ.val ∘ fractVec) := by
  let shift (x : Vec n) : Vec n := fun i => (⌊x i⌋ : ℝ)
  have hfract (x : Vec n) : fractVec x = x - shift x := rfl
  have hout (x y : Vec n) (hxy : shift x ≠ shift y) :
      y - shift x ∉ supercellOpen n 1 := by
    intro hy
    apply hxy
    funext i
    have hi : 0 < y i - (⌊x i⌋ : ℝ) ∧ y i - (⌊x i⌋ : ℝ) < 1 := hy i
    have hfloor : ⌊y i⌋ = ⌊x i⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    change (⌊x i⌋ : ℝ) = (⌊y i⌋ : ℝ)
    rw [hfloor]
  have hzeroDist (x y : Vec n) (hxy : shift x ≠ shift y) :
      dist (φ.val (x - shift x)) 0 ≤ (K : ℝ) * dist x y := by
    have h := hK.dist_le_mul (x - shift x) (y - shift x)
    rwa [φ.property.2 _ (hout x y hxy), dist_sub_right] at h
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Function.comp_apply, hfract, NNReal.coe_add, add_mul]
  by_cases hxy : shift x = shift y
  · rw [hxy]
    have h := hK.dist_le_mul (x - shift y) (y - shift y)
    rw [dist_sub_right] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hy := hzeroDist y x (Ne.symm hxy)
    rw [dist_comm y x] at hy
    exact (dist_triangle_right _ _ 0).trans (add_le_add (hzeroDist x y hxy) hy)

/-- A zero-boundary Lipschitz test has a periodic corrector with the same gradient on
the unit cube and a uniform bound on every gradient entry. -/
theorem exists_periodic_test {m n : ℕ} (p : ℝ≥0∞) (φ : ZeroBoundaryLipschitz m n) :
    ∃ Ψ : PeriodicCorrector m n p 1,
      (∀ᵐ x ∂volume.restrict (supercellOpen n 1), Ψ.gradient x = gradMatrix φ.val x) ∧
      ∃ M : ℝ, ∀ x a i, |Ψ.gradient x a i| ≤ M := by
  obtain ⟨K, hK⟩ := φ.property.1
  let u := φ.val ∘ fractVec
  have hu : LipschitzWith (K + K) u := lipschitzWith_fractVec_comp φ hK
  have hrow (a : Fin m) : LipschitzWith (K + K) (fun x => u x a) := by
    have h := (LipschitzWith.eval (α := fun _ : Fin m => ℝ) a).comp hu
    rw [one_mul] at h
    exact h
  have hper (x : Vec n) (j : Fin n) : u (x + Pi.single j ((1 : ℕ) : ℝ)) = u x :=
    congrArg φ.val (fractVec_add_single x j)
  have hgradPer (x : Vec n) (j : Fin n) :
      gradMatrix u (x + Pi.single j ((1 : ℕ) : ℝ)) = gradMatrix u x := by
    ext a i
    have hshift : (fun y => u (y + Pi.single j ((1 : ℕ) : ℝ)) a) = fun y => u y a :=
      funext fun y => congrFun (hper y j) a
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => u y a) (x := x)
      (Pi.single j ((1 : ℕ) : ℝ))
    rw [hshift] at h
    exact congrArg (fun D : Vec n →L[ℝ] ℝ => D (basisVec i)) h.symm
  have hgradBound (x : Vec n) (a : Fin m) (i : Fin n) :
      |gradMatrix u x a i| ≤ (↑(K + K) : ℝ) := abs_gradMatrix_le_of_lipschitz hu x a i
  have hweak (a : Fin m) : HasWeakGradientOn univ (fun x => u x a)
      (fun x i => gradMatrix u x a i) := by
    refine (hasWeakGradientOn_univ_of_lipschitz (hrow a)).congr_ae ?_
    rw [Measure.restrict_univ]
    filter_upwards [(hrow a).ae_differentiableAt (μ := volume)] with x hx
    funext i
    exact hx.lineDeriv_eq_fderiv
  let : IsFiniteMeasure (volume.restrict (supercellOpen n 1)) :=
    isFiniteMeasure_restrict.2 (volume_supercellOpen_one_ne_top n)
  have hval (a : Fin m) : MemLp (fun x => u x a) p
      (volume.restrict (supercellOpen n 1)) := by
    have hcompact : IsCompact (Set.pi univ (fun _ : Fin n => Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn (hrow a).continuous.continuousOn
    refine MemLp.of_bound (hrow a).continuous.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (measurableSet_supercellOpen n 1)] with x hx
    exact hB x fun i _ => ⟨(hx i).1.le, (hx i).2.le⟩
  have hgrad (a : Fin m) (i : Fin n) : MemLp (fun x => gradMatrix u x a i) p
      (volume.restrict (supercellOpen n 1)) := by
    refine MemLp.of_bound
      (measurable_fderiv_apply_const ℝ (fun y => u y a) (basisVec i)).aestronglyMeasurable
      (↑(K + K) : ℝ) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hgradBound x a i
  let Ψ : PeriodicCorrector m n p 1 := PeriodicCorrector.ofCellMemLp (le_refl 1)
    u (gradMatrix u) hper hgradPer
    (fun a => by simpa only [GClosure.Homogenization.Variational.cube, Nat.cast_one] using hval a)
    (fun a i => by
      simpa only [GClosure.Homogenization.Variational.cube, Nat.cast_one] using hgrad a i)
    hweak
  refine ⟨Ψ, ?_, ↑(K + K), hgradBound⟩
  filter_upwards [ae_restrict_mem (measurableSet_supercellOpen n 1)] with x hx
  change gradMatrix u x = gradMatrix φ.val x
  ext a i
  have heq : (fun y => u y a) =ᶠ[𝓝 x] fun y => φ.val y a := by
    filter_upwards [(isOpen_supercellOpen n 1).mem_nhds hx] with y hy
    exact congrArg (fun z : Vec n => φ.val z a) (fractVec_eq_of_mem hy)
  exact congrArg (fun D : Vec n →L[ℝ] ℝ => D (basisVec i)) heq.fderiv_eq

end GClosure.Registry
