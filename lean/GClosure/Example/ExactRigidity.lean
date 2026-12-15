module

public import GClosure.Example.RefTriangle
public import GClosure.Example.WellsDistance
public import GClosure.Homogenization.RegistryStatement
public import GClosure.Analysis.Rigidity.WeakRigidAffine
public import GClosure.Analysis.Rigidity.WeakGradientBridge
public import GClosure.Analysis.Rigidity.RotationAlgebra

@[expose] public section

/-!
# Section 8: rigidity on the reference triangle

`TriangleRigidity K` (`Defs.lean`): for every `w ∈ W^{1,2}(Δ₀; ℝ²)` there is a rotation `R`
with `∫_{Δ₀} |∇w - R|² ≤ K ∫_{Δ₀} dist(∇w, SO(2))²`, in `[0,∞]`, for a constant
`K ∈ [0,∞]`. Two instances are proved here:

* from the planar estimate of Friesecke, James and Müller (`GeometricRigidity`), with a
  finite constant: immediate, because `Δ₀` is nonempty, open, bounded and convex
  (`RefTriangle.lean`);
* with `K = ⊤`, WITHOUT any assumed result. Since `⊤ * 0 = 0` and `⊤ * a = ⊤` for `a ≠ 0`,
  this says: if `∇w ∈ SO(2)` almost everywhere in `Δ₀`, then `∇w` is almost everywhere equal
  to one rotation. This is exact (Liouville) rigidity, node B4.

## Proof route for B4 (`exists_isSO2_ae_eq_of_ae_isSO2`)

The project contains Weyl's lemma and its consequences on open subsets of `ℂ`
(`GClosure/Analysis/Rigidity/`): the weak derivatives there are `HasWeakDirDeriv`,
`HasWeakGradient` (`WeylLocal.lean`), and the local statement to use is
`ae_const_of_weak_cauchyRiemann_ball` (`WeakRigidAffine.lean`): on an open `V ⊆ ℂ`, if `f` is
locally integrable with locally integrable weak gradient `(gx, gy)`, `gx + I * gy = 0` a.e.,
`‖gx‖ ≤ M` a.e., then on every ball `B(z₀, 4r)` with `closedBall z₀ (6r) ⊆ V` and every `Φ`
holomorphic on that ball with `‖Φ * gx‖ = 1` a.e., `Φ * gx` is a.e. a constant of modulus
one. Take `Φ = 1`.

1. Transfer from `Vec 2` to `ℂ`. `complexCoordinates : ℂ ≃L[ℝ] Vec 2`
   (`WeakGradientBridge.lean`) preserves Lebesgue measure. That file proves the transfer of a
   weak gradient on the whole plane (`weakPartial_to_complex`, `weakGradient_to_complex`); the
   same proofs work on an open set `U` with `V = complexCoordinates ⁻¹' U` (test functions
   with support in `V` correspond to test functions with support in `U`; set integrals over
   `U` against such test functions equal full integrals, as in
   `HasWeakPartialDerivOn.restrict`, `Homogenization/SobolevGluing.lean`). With
   `f = w₀ + I w₁`, `gx = Dw 0 0 + I * Dw 1 0`, `gy = Dw 0 1 + I * Dw 1 1`.
2. If `Dw x ∈ SO(2)` then `gx + I * gy = 0` and `‖gx‖ = 1` (`IsSO2.cauchyRiemann`,
   `IsSO2.norm_firstColumn` in `RotationAlgebra.lean`), and `Dw x` is determined by its first
   column: `Dw x = rotC gx` (`isSO2_iff_exists_rotC` in `Wells.lean`).
3. So every point of `U` has a ball on which `Dw` is a.e. equal to one rotation. For a
   rotation `R` let `O_R` be the set of points of `U` having a neighbourhood on which
   `Dw = R` a.e. The sets `O_R` are open, cover `U`, and are pairwise disjoint (two
   different constants cannot both be a.e. values on a nonempty open set, which has
   positive measure). `U` is convex, hence preconnected (`Convex.isPreconnected`), so
   `U = O_R` for one `R` (if `U` is empty any rotation works).
4. From "every point of `U` has a neighbourhood where `Dw = R` a.e." to "`Dw = R` a.e. on
   `U`": `U` is second countable, so countably many of these neighbourhoods cover it
   (`TopologicalSpace.isOpen_iUnion_countable`, or `MeasureTheory.ae_restrict_of_forall_mem_nhds`
   style lemmas; search Mathlib for the exact name, e.g. `ae_of_forall_mem_nhds…`,
   `Measure.ae_restrict_of_…`, `measure_null_of_locally_null`).

## Proof route for `triangleRigidity_top`

Let `I = ∫⁻_{Δ₀} ofReal (dist(∇w, SO(2))²)`. If `I ≠ 0` then `⊤ * I = ⊤` and the identity
matrix works. If `I = 0`: the integrand is a.e. measurable on `Δ₀` (the entries of `∇w` are
in `L²(Δ₀)`, hence a.e. strongly measurable; `distSO2` is continuous,
`continuous_distSO2`), so it vanishes a.e. (`lintegral_eq_zero_iff'`), hence `∇w ∈ SO(2)` a.e.
(`distSO2_eq_zero_iff`); B4 gives `R` with `∇w = R` a.e., and the left-hand side is `0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry
open GClosure.Analysis.Rigidity
open Complex (I)
open scoped ContDiff

-- Transport the test function back to the real plane. Its support, and hence
-- that of its derivative, lies in U, so the set integrals are full integrals.
private lemma weakPartial_to_complex_on {U : Set (Vec 2)} {u g : Vec 2 → ℝ} {i : Fin 2}
    (h : HasWeakPartialDerivOn U i u g) :
    HasWeakDirDeriv (complexCoordinates.symm (basisVec i))
      (fun z => (g (complexCoordinates z) : ℂ))
      (fun z => (u (complexCoordinates z) : ℂ)) (complexCoordinates ⁻¹' U) := by
  intro φ hφ hφc hφs
  let ψ : Vec 2 → ℝ := φ ∘ complexCoordinates.symm
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp complexCoordinates.symm.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph complexCoordinates.symm.toHomeomorph
  have hψs : tsupport ψ ⊆ U := by
    intro x hx
    have hx' : complexCoordinates.symm x ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ complexCoordinates.symm.continuous hx
    have hu : complexCoordinates (complexCoordinates.symm x) ∈ U := hφs hx'
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hu
  have hweak := h ψ hψ hψc hψs
  have hleft : ∀ x, x ∉ U → u x * (fderiv ℝ ψ x) (basisVec i) = 0 := by
    intro x hx
    have hx' : x ∉ tsupport ψ := fun hy => hx (hψs hy)
    simp [fderiv_of_notMem_tsupport ℝ hx']
  have hright : ∀ x, x ∉ U → g x * ψ x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport ψ := fun hy => hx (hψs hy)
    simp [image_eq_zero_of_notMem_tsupport hx']
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hright] at hweak
  have hderiv (x : Vec 2) :
      (fderiv ℝ ψ x) (basisVec i) =
        (fderiv ℝ φ (complexCoordinates.symm x))
          (complexCoordinates.symm (basisVec i)) := by
    rw [show ψ = φ ∘ complexCoordinates.symm from rfl,
      fderiv_comp x (hφ.differentiable (by simp) _) complexCoordinates.symm.differentiableAt]
    rw [complexCoordinates.symm.fderiv]
    rfl
  have hint (f : Vec 2 → ℝ) :
      (∫ z : ℂ, f (complexCoordinates z)) = ∫ x, f x :=
    Complex.volume_preserving_equiv_pi.integral_comp
      Complex.measurableEquivPi.measurableEmbedding f
  rw [← hint (fun x => u x * (fderiv ℝ ψ x) (basisVec i)),
    ← hint (fun x => g x * ψ x)] at hweak
  simp_rw [hderiv] at hweak
  simp only [ψ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at hweak
  simp only [Complex.real_smul, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_neg]
  congr 1
  simpa [mul_comm] using hweak

private lemma locallyIntegrableOn_complex_of_memLp {U : Set (Vec 2)} {u : Vec 2 → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) :
    LocallyIntegrableOn (fun z => (u (complexCoordinates z) : ℂ))
      (complexCoordinates ⁻¹' U) := by
  have hp : MeasurePreserving complexCoordinates
      (volume.restrict (complexCoordinates ⁻¹' U)) (volume.restrict U) :=
    Complex.volume_preserving_equiv_pi.restrict_preimage_emb
      Complex.measurableEquivPi.measurableEmbedding U
  exact Complex.ofRealCLM.locallyIntegrableOn_comp
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hu.comp_measurePreserving hp).locallyIntegrable (by norm_num)))

noncomputable def columnC (A : Mat 2 2) (i : Fin 2) : ℂ :=
  (A 0 i : ℂ) + I * (A 1 i : ℂ)

lemma complex_gradient_on {U : Set (Vec 2)} (w : SobolevPair 2 2 U 2) :
    let V := complexCoordinates ⁻¹' U
    let f := fun z => (w.val.1 (complexCoordinates z) 0 : ℂ) +
      I * (w.val.1 (complexCoordinates z) 1 : ℂ)
    let g := fun i z => columnC (w.val.2 (complexCoordinates z)) i
    LocallyIntegrableOn f V ∧ HasWeakGradient (g 0) (g 1) f V ∧
      ∀ i, LocallyIntegrableOn (g i) V := by
  have hu (a : Fin 2) := locallyIntegrableOn_complex_of_memLp (w.property.1 a)
  have hd (a i : Fin 2) := locallyIntegrableOn_complex_of_memLp (w.property.2.1 a i)
  have hdir (i : Fin 2) :=
    (weakPartial_to_complex_on (w.property.2.2 0 i)).add
      ((weakPartial_to_complex_on (w.property.2.2 1 i)).const_smul I)
      (hu 0) ((hu 1).smul I) (hd 0 i) ((hd 1 i).smul I)
  refine ⟨(hu 0).add ((hu 1).smul I), ⟨?_, ?_⟩, fun i => (hd 0 i).add ((hd 1 i).smul I)⟩
  · simpa [columnC, smul_eq_mul] using hdir 0
  · simpa [columnC, smul_eq_mul] using hdir 1

lemma isSO2_columnC {A : Mat 2 2} (hA : IsSO2 A) :
    columnC A 0 + I * columnC A 1 = 0 ∧ ‖columnC A 0‖ = 1 ∧ A = rotC (columnC A 0) := by
  refine ⟨?_, IsSO2.norm_firstColumn hA, ?_⟩
  · obtain ⟨ha, hb⟩ := IsSO2.cauchyRiemann hA
    unfold columnC
    rw [ha, hb]
    push_cast
    linear_combination (A 1 1 : ℂ) * Complex.I_mul_I
  · obtain ⟨c, -, rfl⟩ := (isSO2_iff_exists_rotC A).mp hA
    have he : columnC (rotC c) 0 = c := by
      change (c.re : ℂ) + I * (c.im : ℂ) = c
      rw [mul_comm I, Complex.re_add_im]
    rw [he]

-- A local a.e. value persists at limit points inside V, since every nonempty
-- open overlap has positive measure. Preconnectedness then propagates it to V.
private lemma ae_const_of_locally_ae_const {V : Set ℂ} (hV : IsOpen V)
    (hconn : IsPreconnected V) (g : ℂ → ℂ)
    (hloc : ∀ x ∈ V, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ S : Set ℂ, IsOpen S ∧ x ∈ S ∧
      ∀ᵐ z ∂volume, z ∈ S → g z = c) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ z ∂volume.restrict V, g z = c := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, by simp, by simp⟩
  obtain ⟨c, hc, hc₀⟩ := hloc x₀ hx₀
  let O : Set ℂ := {x | ∃ S : Set ℂ, IsOpen S ∧ x ∈ S ∧ ∀ᵐ z ∂volume, z ∈ S → g z = c}
  have ho : IsOpen O := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨S, hS, hxS, he⟩
    exact ⟨S, fun _ hy => ⟨S, hS, hy, he⟩, hS, hxS⟩
  have hsub : V ⊆ O := by
    refine hconn.subset_of_closure_inter_subset ho ⟨x₀, hx₀, hc₀⟩ ?_
    rintro x ⟨hx, hxV⟩
    obtain ⟨d, -, S, hS, hxS, he⟩ := hloc x hxV
    obtain ⟨y, hyS, T, hT, hyT, ht⟩ := mem_closure_iff.mp hx S hS hxS
    have hfreq := frequently_ae_mem_iff.mpr
      ((hS.inter hT).measure_ne_zero volume ⟨y, hyS, hyT⟩)
    obtain ⟨z, hz, h₁, h₂⟩ := (hfreq.and_eventually (he.and ht)).exists
    have hdc : d = c := (h₁ hz.1).symm.trans (h₂ hz.2)
    exact ⟨S, hS, hxS, hdc ▸ he⟩
  refine ⟨c, hc, ?_⟩
  rw [ae_iff, Measure.restrict_apply' hV.measurableSet]
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨S, hS, hxS, he⟩ := hsub hx.2
  refine ⟨_, inter_mem_nhdsWithin _ (hS.mem_nhds hxS), ?_⟩
  refine measure_mono_null ?_ (ae_iff.mp he)
  rintro z ⟨⟨hz, -⟩, hzS⟩
  exact fun h => hz (h hzS)

private lemma ae_const_of_unit_weak_gradient {V : Set ℂ} {f gx gy : ℂ → ℂ}
    (hV : IsOpen V) (hconn : IsPreconnected V) (hf : LocallyIntegrableOn f V)
    (hgrad : HasWeakGradient gx gy f V)
    (hgx : LocallyIntegrableOn gx V) (hgy : LocallyIntegrableOn gy V)
    (hCR : ∀ᵐ z ∂volume, z ∈ V → gx z + I * gy z = 0)
    (hnorm : ∀ᵐ z ∂volume, z ∈ V → ‖gx z‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ z ∂volume.restrict V, gx z = c := by
  refine ae_const_of_locally_ae_const hV hconn gx ?_
  intro x hx
  obtain ⟨ρ, hρ, hρV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hx)
  let r := ρ / 6
  have hr : 0 < r := by unfold r; positivity
  have hcb : Metric.closedBall x (6 * r) ⊆ V := by
    rw [show 6 * r = ρ by unfold r; ring]
    exact hρV
  have hb : Metric.ball x (4 * r) ⊆ V :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith : 4 * r ≤ 6 * r)).trans hcb)
  have hbound : ∀ᵐ z ∂volume, z ∈ V → ‖gx z‖ ≤ 1 :=
    hnorm.mono fun _ hz h => (hz h).le
  have hunit : ∀ᵐ z ∂volume, z ∈ Metric.ball x (4 * r) → ‖1 * gx z‖ = 1 := by
    filter_upwards [hnorm] with z hz hzB
    rw [one_mul]
    exact hz (hb hzB)
  obtain ⟨c, hc, he⟩ := ae_const_of_weak_cauchyRiemann_ball hV hr zero_le_one hcb
    hf hgrad hgx hgy hCR hbound (differentiableOn_const (1 : ℂ)) hunit
  refine ⟨c, hc, Metric.ball x (4 * r), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
  simpa only [one_mul] using he

/-- **B4. Exact rigidity.** On an open convex set of the plane, a Sobolev map whose gradient
is a rotation almost everywhere has an almost everywhere constant gradient. -/
theorem exists_isSO2_ae_eq_of_ae_isSO2 {U : Set (Vec 2)} (hU : IsOpen U) (hconv : Convex ℝ U)
    (w : SobolevPair 2 2 U 2) (hw : ∀ᵐ x ∂(volume.restrict U), IsSO2 (w.val.2 x)) :
    ∃ R : Mat 2 2, IsSO2 R ∧ ∀ᵐ x ∂(volume.restrict U), w.val.2 x = R := by
  let V := complexCoordinates ⁻¹' U
  have hV : IsOpen V := hU.preimage complexCoordinates.continuous
  have hconn : IsPreconnected V :=
    (hconv.linear_preimage complexCoordinates.toLinearEquiv.toLinearMap).isPreconnected
  have hp := Complex.volume_preserving_equiv_pi.restrict_preimage hU.measurableSet
  have hrot : ∀ᵐ z ∂volume.restrict V, IsSO2 (w.val.2 (complexCoordinates z)) :=
    hp.quasiMeasurePreserving.ae hw
  have hcol := hrot.mono fun _ hz => isSO2_columnC hz
  have hlocal := ae_imp_of_ae_restrict hcol
  obtain ⟨hf, hgrad, hg⟩ := complex_gradient_on w
  obtain ⟨c, hc, he⟩ := ae_const_of_unit_weak_gradient hV hconn hf hgrad (hg 0) (hg 1)
    (hlocal.mono fun _ hz h => (hz h).1) (hlocal.mono fun _ hz h => (hz h).2.1)
  refine ⟨rotC c, isSO2_rotC hc, ?_⟩
  rw [← hp.map_eq, Complex.measurableEquivPi.measurableEmbedding.ae_map_iff]
  exact (hcol.and he).mono fun _ hz => hz.1.2.2.trans (congrArg rotC hz.2)

/-- **K0, first half.** The geometric rigidity theorem gives rigidity on the
reference triangle with a finite constant. -/
theorem exists_triangleRigidity_of_geometricRigidity (h : GeometricRigidity) :
    ∃ C : ℝ, 0 < C ∧ TriangleRigidity (ENNReal.ofReal C) := by
  exact h refTriangle isOpen_refTriangle convex_refTriangle isBounded_refTriangle
    refTriangle_nonempty

/-- **K0, second half.** Rigidity on the reference triangle with the constant `⊤`, with no
assumed result: a map with gradient in `SO(2)` almost everywhere has an almost everywhere
constant gradient. -/
theorem triangleRigidity_top : TriangleRigidity ⊤ := by
  intro w
  by_cases h : (∫⁻ y in refTriangle, ENNReal.ofReal (distSO2 (w.val.2 y) ^ 2)) = 0
  · have hDu : AEMeasurable (fun y i j => w.val.2 y i j) (volume.restrict refTriangle) :=
      .of_eval fun i => .of_eval fun j => (w.property.2.1 i j).aemeasurable
    have hc : Continuous (fun A : Fin 2 → Fin 2 → ℝ => distSO2 (Matrix.of A) ^ 2) :=
      (continuous_distSO2.comp continuous_id.matrixOf).pow 2
    have hm : AEMeasurable (fun y => ENNReal.ofReal (distSO2 (w.val.2 y) ^ 2))
        (volume.restrict refTriangle) :=
      (hc.measurable.comp_aemeasurable hDu).ennreal_ofReal
    have hw : ∀ᵐ y ∂volume.restrict refTriangle, IsSO2 (w.val.2 y) := by
      filter_upwards [(lintegral_eq_zero_iff' hm).mp h] with y hy
      exact (distSO2_eq_zero_iff _).mp (sq_eq_zero_iff.mp
        (le_antisymm (ENNReal.ofReal_eq_zero.mp hy) (sq_nonneg _)))
    obtain ⟨R, hR, he⟩ :=
      exists_isSO2_ae_eq_of_ae_isSO2 isOpen_refTriangle convex_refTriangle w hw
    refine ⟨R, hR, ?_⟩
    rw [h, mul_zero]
    apply le_of_eq
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [he] with y hy
    simp [hy, matNorm]
  · refine ⟨rotC 1, isSO2_rotC (by simp), ?_⟩
    rw [ENNReal.top_mul h]
    exact le_top

end GClosure.Example
