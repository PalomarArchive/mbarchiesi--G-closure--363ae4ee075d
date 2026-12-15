module

public import GClosure.Homogenization.TorusLipschitzTruncation
public import GClosure.Analysis.Compactness.EllipticPdes.Embedding.Convolution
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.DoubleDual

@[expose] public section

/-!
# Interior strong `Lᵖ` convergence of weakly convergent Sobolev sequences

Compactness ingredient of Lemma 5.2 (`lem:boundary`): if `w k ⇀ u` weakly in `W^{1,p}(Q)`
(`WeaklyConverges`), then the sequence is norm bounded (uniform boundedness principle) and
`w k → u` strongly in `Lᵖ` on every interior closed cube `[δ, 1 - δ]ⁿ`.
-/

open MeasureTheory Set Filter Topology Metric GClosure.Foundations GClosure.Homogenization
open scoped ENNReal NNReal Pointwise Convolution

noncomputable section

namespace GClosure.Homogenization.Variational

/-! ## 1. Weak convergence against functionals -/

/-- Convergence in `WeakSpace ℝ E` is convergence against every continuous linear functional. -/
lemma tendsto_toWeakSpace_iff' {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {l : Filter ι} {f : ι → E} {x : E} :
    Tendsto (fun i => toWeakSpace ℝ E (f i)) l (𝓝 (toWeakSpace ℝ E x)) ↔
      ∀ ℓ : StrongDual ℝ E, Tendsto (fun i => ℓ (f i)) l (𝓝 (ℓ x)) := by
  let B := (topDualPairing ℝ E).flip
  have hind : IsInducing (fun (x : WeakBilin B) (y : StrongDual ℝ E) => B x y) := ⟨rfl⟩
  exact (hind.tendsto_nhds_iff (f := fun i => (toWeakSpace ℝ E (f i) : WeakBilin B))
    (y := (toWeakSpace ℝ E x : WeakBilin B))).trans tendsto_pi_nhds

/-- A weakly convergent sequence in a normed space is norm bounded (uniform boundedness). -/
lemma exists_norm_le_of_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℕ → E} {x : E}
    (h : Tendsto (fun i => toWeakSpace ℝ E (f i)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    ∃ C : ℝ, ∀ k, ‖f k‖ ≤ C := by
  rw [tendsto_toWeakSpace_iff'] at h
  have hb : ∀ ℓ : StrongDual ℝ E, ∃ C, ∀ k,
      ‖NormedSpace.inclusionInDoubleDual ℝ E (f k) ℓ‖ ≤ C := by
    intro ℓ
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ (h ℓ))
    exact ⟨C, fun k => by simpa using hC _ (mem_range_self k)⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hb
  refine ⟨max C' 0, fun k => ?_⟩
  refine NormedSpace.norm_le_dual_bound ℝ (f k) (le_max_right _ _) fun ℓ => ?_
  calc ‖ℓ (f k)‖ = ‖NormedSpace.inclusionInDoubleDual ℝ E (f k) ℓ‖ := rfl
    _ ≤ ‖NormedSpace.inclusionInDoubleDual ℝ E (f k)‖ * ‖ℓ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C' 0 * ‖ℓ‖ := by gcongr; exact (hC' k).trans (le_max_left _ _)

/-- Integration against a bounded measurable function, as a continuous linear functional on
`Lᵖ(μ)` for a finite measure `μ`. -/
def integralMulCLM {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : α → ℝ) (hφ : AEStronglyMeasurable φ μ) (B : ℝ)
    (hB : ∀ x, |φ x| ≤ B) : StrongDual ℝ (Lp ℝ p μ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, φ x * f x ∂μ
      map_add' := fun f g => by
        have hp : 1 ≤ p := Fact.out
        have hf := ((Lp.memLp f).integrable hp).bdd_mul hφ (ae_of_all _ fun x => (hB x))
        have hg := ((Lp.memLp g).integrable hp).bdd_mul hφ (ae_of_all _ fun x => (hB x))
        rw [← integral_add hf hg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx]; simp [mul_add]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp [hx]; ring }
    (max B 0 * (μ univ ^ (1 - 1 / p.toReal)).toReal) (by
      intro f
      have hp : 1 ≤ p := Fact.out
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hfm : AEStronglyMeasurable f μ := Lp.aestronglyMeasurable f
      have h1 : |∫ x, φ x * f x ∂μ| ≤ ∫ x, max B 0 * ‖f x‖ ∂μ := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (ae_of_all _ fun x => norm_nonneg _) ?_ (ae_of_all _ fun x => ?_))
        · exact (((Lp.memLp f).integrable hp).norm.const_mul _)
        · simp only [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left _ _)) (abs_nonneg _)
      have h2 : ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ * (μ univ ^ (1 - 1 / p.toReal)).toReal := by
        rw [integral_norm_eq_lintegral_enorm hfm, ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def,
          ← ENNReal.toReal_mul]
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) ?_) ?_
        · exact ENNReal.rpow_ne_top_of_nonneg (by
            have : 1 / p.toReal ≤ 1 := by
              rcases eq_or_ne p ⊤ with h | h
              · simp [h]
              · rw [div_le_one (ENNReal.toReal_pos (by positivity) h)]
                simpa using ENNReal.toReal_mono h hp
            linarith) (measure_ne_top μ univ)
        · have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p) hp hfm
          simpa using this
        · exact hfm
      calc |∫ x, φ x * f x ∂μ| ≤ ∫ x, max B 0 * ‖f x‖ ∂μ := h1
        _ = max B 0 * ∫ x, ‖f x‖ ∂μ := integral_const_mul _ _
        _ ≤ max B 0 * (‖f‖ * (μ univ ^ (1 - 1 / p.toReal)).toReal) := by
          gcongr
        _ = _ := by ring)

lemma integralMulCLM_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : α → ℝ) (hφ : AEStronglyMeasurable φ μ) (B : ℝ)
    (hB : ∀ x, |φ x| ≤ B) (f : Lp ℝ p μ) :
    integralMulCLM μ p φ hφ B hB f = ∫ x, φ x * f x ∂μ := rfl

lemma volume_cube_lt_top (n : ℕ) : volume (cube n 1) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (show cube n 1 ⊆ Icc (0 : Vec n) 1 from ?_))
    isCompact_Icc.measure_lt_top
  intro x hx
  exact ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩

instance isFiniteMeasure_restrict_cube (n : ℕ) : IsFiniteMeasure (volume.restrict (cube n 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_cube_lt_top n⟩

/-- **Componentwise weak convergence of values.** -/
theorem WeaklyConverges.tendsto_integral_mul_toFun {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ℕ → SobolevMap m n (cube n 1) p} {u : SobolevMap m n (cube n 1) p}
    (h : WeaklyConverges w u) (a : Fin m) (φ : Vec n → ℝ)
    (hφ : AEStronglyMeasurable φ (volume.restrict (cube n 1))) (B : ℝ) (hB : ∀ x, |φ x| ≤ B) :
    Tendsto (fun k => ∫ x in cube n 1, φ x * (w k a).toFun x) atTop
      (𝓝 (∫ x in cube n 1, φ x * (u a).toFun x)) := by
  have h' := (tendsto_toWeakSpace_iff'.1 h)
    ((integralMulCLM _ p φ hφ B hB).comp ((ContinuousLinearMap.proj a).comp
      (ContinuousLinearMap.fst ℝ _ _)))
  have key : ∀ v : SobolevMap m n (cube n 1) p,
      ((integralMulCLM _ p φ hφ B hB).comp ((ContinuousLinearMap.proj a).comp
        (ContinuousLinearMap.fst ℝ _ _))) v.lpData = ∫ x in cube n 1, φ x * (v a).toFun x := by
    intro v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.proj_apply, integralMulCLM_apply, SobolevMap.lpData]
    refine integral_congr_ae ?_
    filter_upwards [(v a).memLp.coeFn_toLp] with x hx
    rw [hx]
  simpa only [key] using h'

/-- **Componentwise weak convergence of gradient entries.** -/
theorem WeaklyConverges.tendsto_integral_mul_grad {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ℕ → SobolevMap m n (cube n 1) p} {u : SobolevMap m n (cube n 1) p}
    (h : WeaklyConverges w u) (a : Fin m) (i : Fin n) (φ : Vec n → ℝ)
    (hφ : AEStronglyMeasurable φ (volume.restrict (cube n 1))) (B : ℝ) (hB : ∀ x, |φ x| ≤ B) :
    Tendsto (fun k => ∫ x in cube n 1, φ x * (w k a).grad x i) atTop
      (𝓝 (∫ x in cube n 1, φ x * (u a).grad x i)) := by
  have h' := (tendsto_toWeakSpace_iff'.1 h)
    ((integralMulCLM _ p φ hφ B hB).comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n => Lp ℝ p (volume.restrict (cube n 1))) i).comp
      ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _))))
  have key : ∀ v : SobolevMap m n (cube n 1) p,
      ((integralMulCLM _ p φ hφ B hB).comp ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => Lp ℝ p (volume.restrict (cube n 1))) i).comp
        ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _)))) v.lpData =
        ∫ x in cube n 1, φ x * (v a).grad x i := by
    intro v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, integralMulCLM_apply, SobolevMap.lpData]
    refine integral_congr_ae ?_
    filter_upwards [((v a).gradMemLp i).coeFn_toLp] with x hx
    rw [hx]
  simpa only [key] using h'

/-! ## 2. Uniform bounds -/

/-- **Uniform `Lᵖ` bounds (eLpNorm form).** -/
theorem WeaklyConverges.exists_eLpNorm_bound {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ℕ → SobolevMap m n (cube n 1) p} {u : SobolevMap m n (cube n 1) p}
    (h : WeaklyConverges w u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k a,
      eLpNorm (w k a).toFun p (volume.restrict (cube n 1)) ≤ ENNReal.ofReal C ∧
      ∀ i, eLpNorm (fun x => (w k a).grad x i) p (volume.restrict (cube n 1)) ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto_toWeakSpace h
  refine ⟨max C 0, le_max_right _ _, fun k a => ⟨?_, fun i => ?_⟩⟩
  · have h1 : ‖(w k).lpData.1 a‖ ≤ max C 0 :=
      ((norm_le_pi_norm _ a).trans (norm_fst_le _)).trans ((hC k).trans (le_max_left _ _))
    simp only [SobolevMap.lpData, Lp.norm_toLp] at h1
    rw [← ENNReal.ofReal_toReal (w k a).memLp.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal h1
  · have h1 : ‖(w k).lpData.2 a i‖ ≤ max C 0 :=
      (((norm_le_pi_norm _ i).trans (norm_le_pi_norm _ a)).trans (norm_snd_le _)).trans
        ((hC k).trans (le_max_left _ _))
    simp only [SobolevMap.lpData, Lp.norm_toLp] at h1
    rw [← ENNReal.ofReal_toReal ((w k a).gradMemLp i).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal h1

/-- Converting an `eLpNorm` bound into a bound for `∫ |f|^p`. -/
lemma integral_abs_rpow_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) {f : α → ℝ} (hf : MemLp f p μ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : eLpNorm f p μ ≤ ENNReal.ofReal C) :
    (∫ x, |f x| ^ p.toReal ∂μ) ≤ C ^ p.toReal := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [hf.eLpNorm_eq_integral_rpow_norm hp0 hp_top] at hC
  have hI0 : 0 ≤ ∫ x, ‖f x‖ ^ p.toReal ∂μ := integral_nonneg fun x => by positivity
  have h1 := (ENNReal.ofReal_le_ofReal_iff hC0).1 hC
  have h2 := Real.rpow_le_rpow (by positivity) h1 hpos.le
  rw [← Real.rpow_mul hI0, inv_mul_cancel₀ hpos.ne', Real.rpow_one] at h2
  simpa [Real.norm_eq_abs] using h2

/-- **Uniform bounds for a weakly convergent sequence** (uniform boundedness principle). -/
theorem WeaklyConverges.exists_bound {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {w : ℕ → SobolevMap m n (cube n 1) p} {u : SobolevMap m n (cube n 1) p}
    (h : WeaklyConverges w u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k a,
      (∫ x in cube n 1, |(w k a).toFun x| ^ p.toReal) ≤ C ∧
      ∀ i, (∫ x in cube n 1, |(w k a).grad x i| ^ p.toReal) ≤ C := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  obtain ⟨C, hC0, hC⟩ := h.exists_eLpNorm_bound
  refine ⟨C ^ p.toReal, by positivity, fun k a => ⟨?_, fun i => ?_⟩⟩
  · exact integral_abs_rpow_le_of_eLpNorm_le hp0 hp_top (w k a).memLp hC0 (hC k a).1
  · exact integral_abs_rpow_le_of_eLpNorm_le hp0 hp_top ((w k a).gradMemLp i) hC0
      ((hC k a).2 i)

/-! ## 3. Mollification estimates for smooth functions -/

/-- Jensen's inequality for a probability weight, in `ℝ≥0∞`. -/
lemma lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {P : ℝ}
    (hP : 1 ≤ P) {w F : α → ℝ≥0∞} (hw : AEMeasurable w ν) (hF : AEMeasurable F ν)
    (hmass : ∫⁻ x, w x ∂ν = 1) :
    (∫⁻ x, w x * F x ∂ν) ^ P ≤ ∫⁻ x, w x * F x ^ P ∂ν := by
  have hp0 : 0 < P := lt_of_lt_of_le one_pos hP
  rcases eq_or_lt_of_le hP with hp1 | hp1
  · subst hp1; simp
  · have hpq : P.HolderConjugate (Real.conjExponent P) := Real.HolderConjugate.conjExponent hp1
    set q := Real.conjExponent P
    have hsum : 1 / P + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
    have e1 : ∀ t, w t ^ (1 / q) * (w t ^ (1 / P) * F t) = w t * F t := fun t => by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hpq.symm.one_div_nonneg
        hpq.one_div_nonneg, add_comm, hsum, ENNReal.rpow_one]
    have e2 : ∀ t, (w t ^ (1 / P) * F t) ^ P = w t * F t ^ P := fun t => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    have e3 : ∀ t, (w t ^ (1 / q)) ^ q = w t := fun t => by
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hpq.symm.pos.ne', ENNReal.rpow_one]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm (hw.pow_const (1 / q))
      ((hw.pow_const (1 / P)).mul hF)
    simp only [Pi.mul_apply] at hH
    rw [lintegral_congr e1, lintegral_congr e2, lintegral_congr e3, hmass, ENNReal.one_rpow,
      one_mul] at hH
    calc (∫⁻ t, w t * F t ∂ν) ^ P
        ≤ ((∫⁻ t, w t * F t ^ P ∂ν) ^ (1 / P)) ^ P := ENNReal.rpow_le_rpow hH hp0.le
      _ = _ := by rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]

/-- A normalized bump has unit `ℝ≥0∞`-mass. -/
lemma lintegral_enorm_normed {n : ℕ} (ρ : ContDiffBump (0 : Vec n)) :
    ∫⁻ t, ‖ρ.normed volume t‖ₑ = 1 := by
  rw [lintegral_congr fun z => Real.enorm_of_nonneg (ρ.nonneg_normed z),
    ← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
      (ae_of_all _ fun z => ρ.nonneg_normed z), ρ.integral_normed, ENNReal.ofReal_one]

/-- The sum of the absolute values of the partial derivatives. -/
def gradAbsSum {n : ℕ} (f : Vec n → ℝ) (y : Vec n) : ℝ :=
  ∑ i : Fin n, |fderiv ℝ f y (Pi.single i 1)|

lemma gradAbsSum_nonneg {n : ℕ} (f : Vec n → ℝ) (y : Vec n) : 0 ≤ gradAbsSum f y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma continuous_gradAbsSum {n : ℕ} {f : Vec n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (gradAbsSum f) :=
  continuous_finsetSum _ fun _ _ =>
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).abs

/-- Pointwise mollification error for a smooth function. -/
lemma enorm_normed_convolution_sub_le {n : ℕ} {f : Vec n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ρ : ContDiffBump (0 : Vec n)) (x : Vec n) :
    ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x‖ₑ ≤
      ∫⁻ t, ‖ρ.normed volume t‖ₑ * (ENNReal.ofReal ρ.rOut *
        ∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (x + s • -t)‖ₑ) := by
  have hf_loc : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have hconv_ex : ConvolutionExistsAt (ρ.normed volume) f x
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hf_loc x
  have hconv_int : Integrable (fun t => ρ.normed volume t * f (x - t)) volume :=
    hconv_ex.integrable
  have hint_ρ : Integrable (ρ.normed volume) volume := ρ.integrable_normed
  have hsub_int : (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x =
      ∫ t, ρ.normed volume t * (f (x - t) - f x) := by
    have hconst_eq : f x = ∫ t, ρ.normed volume t * f x := by
      rw [integral_mul_const, ρ.integral_normed, one_mul]
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    conv_lhs => rw [hconst_eq]
    rw [← integral_sub hconv_int (hint_ρ.mul_const (f x))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    ring
  rw [hsub_int]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
  rw [enorm_mul]
  by_cases ht : ρ.normed volume t = 0
  · simp [ht]
  · refine mul_le_mul_right ?_ _
    have ht_ball : t ∈ ball (0 : Vec n) ρ.rOut := by
      have ht_supp : t ∈ Function.support (ρ.normed volume) := Function.mem_support.mpr ht
      rwa [ρ.support_normed_eq] at ht_supp
    have hmt : -t ∈ ball (0 : Vec n) ρ.rOut := by simpa using ht_ball
    have h1 := abs_sub_le_ray_integral_of_contDiff hf x ρ.rOut_pos hmt
    simp only at h1
    rw [← sub_eq_add_neg] at h1
    calc ‖f (x - t) - f x‖ₑ = ENNReal.ofReal |f (x - t) - f x| := Real.enorm_eq_ofReal_abs _
      _ ≤ ENNReal.ofReal (ρ.rOut * ∫ s in Ioc (0 : ℝ) 1, gradAbsSum f (x + s • -t)) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal ρ.rOut * ‖∫ s in Ioc (0 : ℝ) 1, gradAbsSum f (x + s • -t)‖ₑ := by
          rw [ENNReal.ofReal_mul ρ.rOut_pos.le,
            Real.enorm_of_nonneg (integral_nonneg fun s => gradAbsSum_nonneg f _)]
      _ ≤ _ := mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _

/-- **Mollification error for smooth functions** (`ℝ≥0∞`-integral form). -/
lemma lintegral_normed_convolution_sub_rpow_le {n : ℕ} {f : Vec n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ρ : ContDiffBump (0 : Vec n)) {P : ℝ} (hP : 1 ≤ P) :
    ∫⁻ x, ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x‖ₑ ^ P ≤
      ENNReal.ofReal ρ.rOut ^ P * ∫⁻ x, ‖gradAbsSum f x‖ₑ ^ P := by
  have hP0 : 0 ≤ P := by linarith
  have hq_cont := continuous_gradAbsSum hf
  have hK_cont : Continuous (fun z : (Vec n × Vec n) × ℝ =>
      ‖gradAbsSum f (z.1.1 + z.2 • -z.1.2)‖ₑ) :=
    continuous_enorm.comp (hq_cont.comp (by fun_prop))
  have hK_meas : Measurable (fun z : (Vec n × Vec n) × ℝ =>
      ‖gradAbsSum f (z.1.1 + z.2 • -z.1.2)‖ₑ ^ P) :=
    (ENNReal.continuous_rpow_const.comp hK_cont).measurable
  have hρ_meas : Measurable (fun t => ‖ρ.normed volume t‖ₑ) :=
    ρ.continuous_normed.measurable.enorm
  have hmass := lintegral_enorm_normed ρ
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hne : ENNReal.ofReal ρ.rOut ^ P ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hP0 ENNReal.ofReal_ne_top
  -- measurability of the parametric integrals
  have hQ1 : ∀ x, Measurable (fun t => ∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (x + s • -t)‖ₑ) := by
    intro x
    have : Measurable (fun z : Vec n × ℝ => ‖gradAbsSum f (x + z.2 • -z.1)‖ₑ) :=
      (continuous_enorm.comp (hq_cont.comp (by fun_prop))).measurable
    exact this.lintegral_prod_right'
  have hQ : Measurable (fun z : Vec n × Vec n =>
      ∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (z.1 + s • -z.2)‖ₑ ^ P) :=
    hK_meas.lintegral_prod_right'
  have hpt : ∀ x,
      ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x‖ₑ ^ P ≤
        ENNReal.ofReal ρ.rOut ^ P * ∫⁻ t, ‖ρ.normed volume t‖ₑ *
          ∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (x + s • -t)‖ₑ ^ P := by
    intro x
    calc _ ≤ (∫⁻ t, ‖ρ.normed volume t‖ₑ * (ENNReal.ofReal ρ.rOut *
          ∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (x + s • -t)‖ₑ)) ^ P :=
          ENNReal.rpow_le_rpow (enorm_normed_convolution_sub_le hf ρ x) hP0
      _ ≤ ∫⁻ t, ‖ρ.normed volume t‖ₑ * (ENNReal.ofReal ρ.rOut *
          ∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (x + s • -t)‖ₑ) ^ P :=
          lintegral_mul_rpow_le hP hρ_meas.aemeasurable
            ((hQ1 x).const_mul _).aemeasurable hmass
      _ = ENNReal.ofReal ρ.rOut ^ P * ∫⁻ t, ‖ρ.normed volume t‖ₑ *
          (∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (x + s • -t)‖ₑ) ^ P := by
          rw [← lintegral_const_mul' _ _ hne]
          refine lintegral_congr fun t => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hP0]
          ring
      _ ≤ _ := by
          refine mul_le_mul_right (lintegral_mono fun t => mul_le_mul_right ?_ _) _
          have := lintegral_mul_rpow_le (ν := volume.restrict (Ioc (0 : ℝ) 1)) hP
            (w := fun _ => 1) (F := fun s => ‖gradAbsSum f (x + s • -t)‖ₑ) aemeasurable_const
            ((continuous_enorm.comp (hq_cont.comp (by fun_prop))).measurable.aemeasurable)
            (by simp)
          simpa using this
  calc ∫⁻ x, ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x‖ₑ ^ P
      ≤ ∫⁻ x, ENNReal.ofReal ρ.rOut ^ P * ∫⁻ t, ‖ρ.normed volume t‖ₑ *
          ∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (x + s • -t)‖ₑ ^ P := lintegral_mono hpt
    _ = ENNReal.ofReal ρ.rOut ^ P * ∫⁻ x, ∫⁻ t, ‖ρ.normed volume t‖ₑ *
          ∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (x + s • -t)‖ₑ ^ P :=
        lintegral_const_mul' _ _ hne
    _ = ENNReal.ofReal ρ.rOut ^ P * ∫⁻ t, ∫⁻ x, ‖ρ.normed volume t‖ₑ *
          ∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (x + s • -t)‖ₑ ^ P := by
        rw [lintegral_lintegral_swap]
        exact ((hρ_meas.comp measurable_snd).mul hQ).aemeasurable
    _ = ENNReal.ofReal ρ.rOut ^ P * ∫⁻ t, ‖ρ.normed volume t‖ₑ *
          ∫⁻ x, ‖gradAbsSum f x‖ₑ ^ P := by
        refine congrArg (fun z => ENNReal.ofReal ρ.rOut ^ P * z) (lintegral_congr fun t => ?_)
        have hm2 : Measurable (fun z : Vec n × ℝ => ‖gradAbsSum f (z.1 + z.2 • -t)‖ₑ ^ P) :=
          (ENNReal.continuous_rpow_const.comp
            (continuous_enorm.comp (hq_cont.comp (by fun_prop)))).measurable
        have hmx : Measurable (fun x =>
            ∫⁻ s in Ioc (0 : ℝ) 1, ‖gradAbsSum f (x + s • -t)‖ₑ ^ P) :=
          hm2.lintegral_prod_right'
        rw [lintegral_const_mul _ hmx]
        refine congrArg (fun z => ‖ρ.normed volume t‖ₑ * z) ?_
        have hsw : AEMeasurable (Function.uncurry fun (x : Vec n) (s : ℝ) =>
            ‖gradAbsSum f (x + s • -t)‖ₑ ^ P)
            ((volume : Measure (Vec n)).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
          hm2.aemeasurable
        rw [lintegral_lintegral_swap hsw]
        have h : ∀ s : ℝ, ∫⁻ x, ‖gradAbsSum f (x + s • -t)‖ₑ ^ P =
            ∫⁻ x, ‖gradAbsSum f x‖ₑ ^ P := fun s =>
          lintegral_add_right_eq_self (fun y => ‖gradAbsSum f y‖ₑ ^ P) (s • -t)
        rw [lintegral_congr h, setLIntegral_const, Real.volume_Ioc]
        simp
    _ = ENNReal.ofReal ρ.rOut ^ P * ∫⁻ x, ‖gradAbsSum f x‖ₑ ^ P := by
        rw [lintegral_mul_const _ hρ_meas, hmass, one_mul]

/-- **Mollification error for smooth functions** (`eLpNorm` form). -/
lemma eLpNorm_normed_convolution_sub_le_of_contDiff {n : ℕ} {f : Vec n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ρ : ContDiffBump (0 : Vec n)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) :
    eLpNorm ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) - f) p volume ≤
      ENNReal.ofReal ρ.rOut *
        ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ f x (Pi.single i 1)) p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hPpos : 0 < p.toReal := by linarith
  have hq : eLpNorm (gradAbsSum f) p volume ≤
      ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ f x (Pi.single i 1)) p volume := by
    have : gradAbsSum f = ∑ i : Fin n, (fun x => ‖fderiv ℝ f x (Pi.single i 1)‖) := by
      ext x; simp [gradAbsSum, Real.norm_eq_abs]
    rw [this]
    refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => (eLpNorm_norm _ ?_).le)
    exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  refine le_trans ?_ (mul_le_mul_right hq _)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
      (((EllipticPdes.contDiff_normed_convolution ρ
        hf.continuous.locallyIntegrable).continuous.sub hf.continuous).aestronglyMeasurable),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
      (continuous_gradAbsSum hf).aestronglyMeasurable]
  have h := lintegral_normed_convolution_sub_rpow_le hf ρ hP
  simp only [Pi.sub_apply]
  calc (∫⁻ x, ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x‖ₑ ^
        p.toReal) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal ρ.rOut ^ p.toReal * ∫⁻ x, ‖gradAbsSum f x‖ₑ ^ p.toReal) ^
          (1 / p.toReal) := ENNReal.rpow_le_rpow h (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hPpos.ne', ENNReal.rpow_one]

/-! ## 4. Mollification estimates for weakly differentiable functions on `ℝⁿ` -/

/-- **Derivative of a mollification.** If `g` has weak gradient `G` on all of `ℝⁿ`, the
partial derivatives of the mollification `ρ ⋆ g` are the mollifications of `G`. -/
lemma fderiv_normed_convolution_apply_of_hasWeakGradient {n : ℕ} {g : Vec n → ℝ}
    {G : Vec n → Vec n} (hg : LocallyIntegrable g volume)
    (hw : HasWeakGradientOn univ g G) (ρ : ContDiffBump (0 : Vec n)) (x : Vec n) (i : Fin n) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x (Pi.single i 1) =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => G y i)) x := by
  set ρn := ρ.normed volume with hρn
  have hρ1 : ContDiff ℝ 1 ρn := ρ.contDiff_normed
  have hρs : ContDiff ℝ (⊤ : ℕ∞) ρn := ρ.contDiff_normed
  have hd := ρ.hasCompactSupport_normed.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hρ1 hg x
  rw [hd.fderiv]
  have hex : ConvolutionExistsAt (fderiv ℝ ρn) g x
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Vec n)) volume :=
    (ρ.hasCompactSupport_normed.fderiv (𝕜 := ℝ)).convolutionExists_left _
      (hρs.continuous_fderiv (by simp)) hg x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex.integrable]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hcv := integral_sub_left_eq_self
    (fun t => fderiv ℝ ρn t (Pi.single i 1) * g (x - t)) volume x
  simp only [sub_sub_cancel] at hcv
  rw [← hcv, convolution_lsmul_swap]
  have hψc : HasCompactSupport (fun y => ρn (x - y)) :=
    ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  have hψs : ContDiff ℝ (⊤ : ℕ∞) (fun y => ρn (x - y)) :=
    hρs.comp (contDiff_const.sub contDiff_id)
  have hder : ∀ y, fderiv ℝ (fun y => ρn (x - y)) y (basisVec i) =
      -fderiv ℝ ρn (x - y) (Pi.single i 1) := by
    intro y
    have h1 : HasFDerivAt (fun y => ρn (x - y))
        ((fderiv ℝ ρn (x - y)).comp (-ContinuousLinearMap.id ℝ (Vec n))) y :=
      ((hρs.differentiable (by simp) (x - y)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub x)
    rw [h1.fderiv]
    simp [basisVec]
  have hψ := hw i (fun y => ρn (x - y)) hψs hψc (subset_univ _)
  rw [Measure.restrict_univ] at hψ
  simp_rw [hder] at hψ
  calc ∫ y, fderiv ℝ ρn (x - y) (Pi.single i 1) * g y
      = -∫ y, g y * -fderiv ℝ ρn (x - y) (Pi.single i 1) := by
        rw [← integral_neg]; congr 1; ext y; ring
    _ = ∫ y, G y i * ρn (x - y) := by rw [hψ, neg_neg]
    _ = ∫ y, ρn (x - y) • G y i := by congr 1; ext y; rw [smul_eq_mul, mul_comm]

/-- Young's inequality for a normalized bump. -/
lemma eLpNorm_normed_convolution_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (ρ : ContDiffBump (0 : Vec n)) {h : Vec n → ℝ} (hh : AEStronglyMeasurable h volume) :
    eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) p volume ≤
      eLpNorm h p volume :=
  EllipticPdes.Embedding.eLpNorm_convolution_le_of_integral_eq_one hp hp_top
    (fun x => ρ.nonneg_normed x) ρ.continuous_normed.aestronglyMeasurable ρ.integral_normed hh

/-- The `3ε` decomposition for mollification errors. -/
lemma eLpNorm_normed_convolution_sub_le_add {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (ρ : ContDiffBump (0 : Vec n)) {h w : Vec n → ℝ} (hh : MemLp h p volume)
    (hw : MemLp w p volume) :
    eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h - h) p volume
      ≤ eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w - w) p volume
        + 2 * eLpNorm (h - w) p volume := by
  have hCE : ∀ f : Vec n → ℝ, LocallyIntegrable f volume →
      ConvolutionExists (ρ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    fun f hf => ρ.hasCompactSupport_normed.convolutionExists_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) ρ.continuous_normed hf
  have hadd : ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
      = ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (h - w)
        + ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w := by
    have := (hCE _ ((hh.sub hw).locallyIntegrable hp)).distrib_add
      (hCE _ (hw.locallyIntegrable hp))
    rwa [show (h - w) + w = h from sub_add_cancel h w] at this
  have hfun : ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h - h
      = ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (h - w)
        + ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w - w) + (w - h)) := by
    rw [hadd]; abel
  rw [hfun]
  calc _ ≤ eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (h - w)) p volume
        + (eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w - w) p volume
          + eLpNorm (w - h) p volume) :=
        (eLpNorm_add_le hp).trans (add_le_add le_rfl (eLpNorm_add_le hp))
    _ ≤ eLpNorm (h - w) p volume
        + (eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w - w) p volume
          + eLpNorm (h - w) p volume) := by
        rw [eLpNorm_sub_comm w h]
        exact add_le_add (eLpNorm_normed_convolution_le hp hpt ρ
          (hh.sub hw).aestronglyMeasurable) le_rfl
    _ = _ := by ring

/-- **Uniform mollification estimate for Sobolev functions on `ℝⁿ`.** If `g ∈ Lᵖ(ℝⁿ)` has
weak gradient `G ∈ Lᵖ(ℝⁿ)` on all of `ℝⁿ`, then
`‖ρ ⋆ g - g‖_p ≤ rOut(ρ) · Σᵢ ‖Gᵢ‖_p`. -/
theorem eLpNorm_normed_convolution_sub_le_of_hasWeakGradient {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {g : Vec n → ℝ} {G : Vec n → Vec n} (hg : MemLp g p volume)
    (hG : ∀ i, MemLp (fun x => G x i) p volume) (hw : HasWeakGradientOn univ g G)
    (ρ : ContDiffBump (0 : Vec n)) :
    eLpNorm ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) p volume ≤
      ENNReal.ofReal ρ.rOut * ∑ i : Fin n, eLpNorm (fun x => G x i) p volume := by
  set φ : ℕ → ContDiffBump (0 : Vec n) := fun j => EllipticPdes.mollifier one_pos j with hφdef
  have hφ : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) :=
    EllipticPdes.tendsto_rOut_mollifier one_pos
  set f : ℕ → Vec n → ℝ :=
    fun j => (φ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hfdef
  have hg_loc := hg.locallyIntegrable hp
  have hf_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j) := fun j =>
    EllipticPdes.contDiff_normed_convolution (φ j) hg_loc
  have hf_mem : ∀ j, MemLp (f j) p volume := fun j =>
    lt_of_le_of_lt (eLpNorm_normed_convolution_le hp hp_top (φ j) hg.aestronglyMeasurable)
      hg.eLpNorm_lt_top
  have hderiv_bound : ∀ j i, eLpNorm (fun x => fderiv ℝ (f j) x (Pi.single i 1)) p volume ≤
      eLpNorm (fun x => G x i) p volume := by
    intro j i
    have : (fun x => fderiv ℝ (f j) x (Pi.single i 1)) =
        (φ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => G y i) :=
      funext fun x => fderiv_normed_convolution_apply_of_hasWeakGradient hg_loc hw (φ j) x i
    rw [this]
    exact eLpNorm_normed_convolution_le hp hp_top (φ j) (hG i).aestronglyMeasurable
  have hsmooth_bound : ∀ j, eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      f j - f j) p volume ≤
      ENNReal.ofReal ρ.rOut * ∑ i : Fin n, eLpNorm (fun x => G x i) p volume := fun j =>
    (eLpNorm_normed_convolution_sub_le_of_contDiff (hf_smooth j) ρ hp hp_top).trans
      (mul_le_mul_right (Finset.sum_le_sum fun i _ => hderiv_bound j i) _)
  have hconv : Tendsto (fun j => eLpNorm (g - f j) p volume) atTop (𝓝 0) := by
    have := EllipticPdes.Embedding.tendsto_eLpNorm_normed_convolution_sub (μ := volume)
      hp hp_top hg hφ
    simpa [hfdef, eLpNorm_sub_comm] using this
  have hlim : Tendsto (fun j => ENNReal.ofReal ρ.rOut *
      ∑ i : Fin n, eLpNorm (fun x => G x i) p volume + 2 * eLpNorm (g - f j) p volume) atTop
      (𝓝 (ENNReal.ofReal ρ.rOut * ∑ i : Fin n, eLpNorm (fun x => G x i) p volume + 2 * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.ofNat_ne_top))
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun j => ?_
  exact (eLpNorm_normed_convolution_sub_le_add hp hp_top ρ hg (hf_mem j)).trans
    (add_le_add (hsmooth_bound j) le_rfl)

/-! ## 5. Cutting off a Sobolev function inside its domain -/

/-- **Extension by zero of a cut-off Sobolev function.** If `v ∈ W^{1,p}(U)` and `χ` is a smooth
cutoff with `tsupport χ ⊆ U`, then `χ v` (extended by zero, which it already is) has weak gradient
`χ ∇v + v ∇χ` on all of `ℝⁿ`. -/
theorem hasWeakGradientOn_univ_mul_of_tsupport_subset {n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (v : W1pFunction U p) {χ : Vec n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    HasWeakGradientOn univ (fun x => χ x * v.toFun x)
      (fun x i => χ x * v.grad x i + v.toFun x * fderiv ℝ χ x (basisVec i)) := by
  intro i ψ hψ hψc _
  simp only [Measure.restrict_univ]
  set μU : Measure (Vec n) := volume.restrict U with hμU
  set ei : Vec n := basisVec i with hei
  set dχ : Vec n → ℝ := fun x => fderiv ℝ χ x ei with hdχ
  set dψ : Vec n → ℝ := fun x => fderiv ℝ ψ x ei with hdψ
  have hχ_cont : Continuous χ := hχ.continuous
  have hψ_cont : Continuous ψ := hψ.continuous
  have hdχ_cont : Continuous dχ := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ_cont : Continuous dψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχ_c : HasCompactSupport dχ := hχc.fderiv_apply (𝕜 := ℝ) ei
  have hdψ_c : HasCompactSupport dψ := hψc.fderiv_apply (𝕜 := ℝ) ei
  have hχ0 : ∀ x ∉ U, χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχU h))
  have hdχ0 : ∀ x ∉ U, dχ x = 0 := fun x hx => by
    simp [hdχ, fderiv_of_notMem_tsupport ℝ (fun h => hx (hχU h))]
  have hv_loc : LocallyIntegrable v.toFun μU := v.memLp.locallyIntegrable hp
  have hg_loc : LocallyIntegrable (fun x => v.grad x i) μU := (v.gradMemLp i).locallyIntegrable hp
  have hI1 : Integrable (fun x => v.toFun x * (χ x * dψ x)) μU := by
    simpa [smul_eq_mul] using hv_loc.integrable_smul_right_of_hasCompactSupport
      (hχ_cont.mul hdψ_cont) (hdψ_c.mul_left)
  have hI2 : Integrable (fun x => v.toFun x * (ψ x * dχ x)) μU := by
    simpa [smul_eq_mul] using hv_loc.integrable_smul_right_of_hasCompactSupport
      (hψ_cont.mul hdχ_cont) (hdχ_c.mul_left)
  have hI3 : Integrable (fun x => v.grad x i * (χ x * ψ x)) μU := by
    simpa [smul_eq_mul] using hg_loc.integrable_smul_right_of_hasCompactSupport
      (hχ_cont.mul hψ_cont) (hψc.mul_left)
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * ψ x) := hχ.mul hψ
  have hθc : HasCompactSupport (fun x => χ x * ψ x) := hχc.mul_right
  have hθU : tsupport (fun x => χ x * ψ x) ⊆ U :=
    (tsupport_mul_subset_left (f := χ) (g := ψ)).trans hχU
  have hv := v.hasWeakGradient i (fun x => χ x * ψ x) hθ hθc hθU
  have hprod : ∀ x, fderiv ℝ (fun x => χ x * ψ x) x (basisVec i) = χ x * dψ x + ψ x * dχ x := by
    intro x
    have hχd : DifferentiableAt ℝ χ x := (hχ.differentiable (by simp)) x
    have hψd : DifferentiableAt ℝ ψ x := (hψ.differentiable (by simp)) x
    rw [fderiv_fun_mul hχd hψd]
    simp [hdχ, hdψ, hei, smul_eq_mul]
  simp_rw [hprod] at hv
  have hv' : ∫ x in U, v.toFun x * (χ x * dψ x) ∂volume =
      -∫ x in U, v.grad x i * (χ x * ψ x) ∂volume - ∫ x in U, v.toFun x * (ψ x * dχ x) ∂volume := by
    have hsplit : ∫ x in U, v.toFun x * (χ x * dψ x + ψ x * dχ x) ∂volume =
        ∫ x in U, v.toFun x * (χ x * dψ x) ∂volume +
          ∫ x in U, v.toFun x * (ψ x * dχ x) ∂volume := by
      rw [← integral_add hI1 hI2]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    linarith [hv, hsplit]
  have hL : ∫ x, χ x * v.toFun x * dψ x = ∫ x in U, v.toFun x * (χ x * dψ x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hχ0 x hx])]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  have hR : ∫ x, (χ x * v.grad x i + v.toFun x * dχ x) * ψ x =
      ∫ x in U, (v.grad x i * (χ x * ψ x) + v.toFun x * (ψ x * dχ x)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [hχ0 x hx, hdχ0 x hx])]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  change ∫ x, χ x * v.toFun x * dψ x = -∫ x, (χ x * v.grad x i + v.toFun x * dχ x) * ψ x
  rw [hL, hR, hv', integral_add hI3 hI2]
  ring

/-! ## 6. Auxiliary lemmas -/

lemma aestronglyMeasurable_of_restrict_of_eq_zero {n : ℕ} {U : Set (Vec n)}
    (hU : MeasurableSet U) {f : Vec n → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U))
    (h0 : ∀ x ∉ U, f x = 0) : AEStronglyMeasurable f volume := by
  have : f = U.indicator f := (indicator_eq_self.2 fun x hx => by
    by_contra hxU; exact hx (h0 x hxU)).symm
  rw [this]
  exact (aestronglyMeasurable_indicator_iff hU).2 hf

lemma eLpNorm_eq_restrict_of_eq_zero {n : ℕ} {U : Set (Vec n)}
    (hU : MeasurableSet U) {f : Vec n → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U))
    (h0 : ∀ x ∉ U, f x = 0) (p : ℝ≥0∞) :
    eLpNorm f p volume = eLpNorm f p (volume.restrict U) :=
  (eLpNorm_restrict_eq_of_support_subset (aestronglyMeasurable_of_restrict_of_eq_zero hU hf h0)
    fun x hx => by by_contra hxU; exact hx (h0 x hxU)).symm

/-- Choice of a small radius. -/
lemma exists_pos_le_one_mul_ofReal_le {M η : ℝ≥0∞} (hM : M ≠ ⊤) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ENNReal.ofReal r * M ≤ η := by
  rcases eq_or_ne η ⊤ with rfl | hηtop
  · exact ⟨1, one_pos, le_rfl, le_top⟩
  have hM1top : M + 1 ≠ ⊤ := by simp [hM]
  have hM1pos : M + 1 ≠ 0 := by positivity
  set r₀ := (η / (M + 1)).toReal with hr₀
  have hr₀pos : 0 < r₀ := ENNReal.toReal_pos (ENNReal.div_pos hη.ne' hM1top).ne'
    (ENNReal.div_ne_top hηtop hM1pos)
  refine ⟨min r₀ 1, lt_min hr₀pos one_pos, min_le_right _ _, ?_⟩
  calc ENNReal.ofReal (min r₀ 1) * M ≤ ENNReal.ofReal r₀ * M := by
        gcongr; exact min_le_left _ _
    _ = M * (η / (M + 1)) := by
        rw [hr₀, ENNReal.ofReal_toReal (ENNReal.div_ne_top hηtop hM1pos), mul_comm]
    _ ≤ (M + 1) * (η / (M + 1)) := by gcongr; exact le_self_add
    _ ≤ η := ENNReal.mul_div_le

/-- From `Lᵖ(ℝⁿ)` convergence to convergence of `∫_S |f_k|^p`. -/
lemma tendsto_setIntegral_abs_rpow_of_tendsto_eLpNorm {n : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp_top : p ≠ ⊤) {f : ℕ → Vec n → ℝ} (hf : ∀ k, MemLp (f k) p volume)
    (h : Tendsto (fun k => eLpNorm (f k) p volume) atTop (𝓝 0)) (S : Set (Vec n)) :
    Tendsto (fun k => ∫ x in S, |f k x| ^ p.toReal) atTop (𝓝 0) := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hI : ∀ k, ∫ x, ‖f k x‖ ^ p.toReal = (eLpNorm (f k) p volume).toReal ^ p.toReal := by
    intro k
    rw [(hf k).eLpNorm_eq_integral_rpow_norm hp0 hp_top, ENNReal.toReal_ofReal
      (by positivity), Real.rpow_inv_rpow (integral_nonneg fun x => by positivity) hP.ne']
  have hlim : Tendsto (fun k => (eLpNorm (f k) p volume).toReal ^ p.toReal) atTop (𝓝 0) := by
    have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).rpow_const
      (Or.inr hP.le)
    simpa [Real.zero_rpow hP.ne'] using h1
  refine squeeze_zero (fun k => integral_nonneg fun x => by positivity) (fun k => ?_) hlim
  rw [← hI k]
  have hint : Integrable (fun x => ‖f k x‖ ^ p.toReal) volume :=
    (hf k).integrable_norm_rpow hp0 hp_top
  calc ∫ x in S, |f k x| ^ p.toReal = ∫ x in S, ‖f k x‖ ^ p.toReal := by
        simp only [Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f k x‖ ^ p.toReal :=
        setIntegral_le_integral hint (ae_of_all _ fun x => by positivity)

/-! ## 7. Strong convergence of cut-off sequences -/

/-- **Abstract interior compactness.** Let `V k ∈ W^{1,p}(U)` be bounded in `W^{1,p}(U)` and
converge weakly to zero against continuous compactly supported test functions. Then for every
smooth cutoff `χ` with `tsupport χ ⊆ U`, `χ V k → 0` strongly in `Lᵖ(ℝⁿ)`. -/
theorem tendsto_eLpNorm_mul_cutoff_of_weak {n : ℕ} {U : Set (Vec n)} (hU : MeasurableSet U)
    (hUfin : volume U ≠ ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (V : ℕ → W1pFunction U p) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hVA : ∀ k, eLpNorm (V k).toFun p (volume.restrict U) ≤ A)
    (hVG : ∀ k i, eLpNorm (fun x => (V k).grad x i) p (volume.restrict U) ≤ A)
    (hweak : ∀ φ : Vec n → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => ∫ x in U, φ x * (V k).toFun x) atTop (𝓝 0))
    {χ : Vec n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (hχ1 : ∀ x, |χ x| ≤ 1) {L : ℝ}
    (hL : ∀ x i, |fderiv ℝ χ x (basisVec i)| ≤ L) :
    (∀ k, MemLp (fun x => χ x * (V k).toFun x) p volume) ∧
      Tendsto (fun k => eLpNorm (fun x => χ x * (V k).toFun x) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hP1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  set μU : Measure (Vec n) := volume.restrict U with hμU
  set g : ℕ → Vec n → ℝ := fun k x => χ x * (V k).toFun x with hgdef
  set G : ℕ → Vec n → Vec n := fun k x i =>
    χ x * (V k).grad x i + (V k).toFun x * fderiv ℝ χ x (basisVec i) with hGdef
  have hχ0 : ∀ x ∉ U, χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχU h))
  have hdχ0 : ∀ x ∉ U, ∀ i, fderiv ℝ χ x (basisVec i) = 0 := fun x hx i => by
    simp [fderiv_of_notMem_tsupport ℝ (fun h => hx (hχU h))]
  have hg0 : ∀ k, ∀ x ∉ U, g k x = 0 := fun k x hx => by simp [hgdef, hχ0 x hx]
  have hG0 : ∀ k i, ∀ x ∉ U, G k x i = 0 := fun k i x hx => by
    simp [hGdef, hχ0 x hx, hdχ0 x hx i]
  have hχm : AEStronglyMeasurable χ μU := hχ.continuous.aestronglyMeasurable
  have hdχm : ∀ i, AEStronglyMeasurable (fun x => fderiv ℝ χ x (basisVec i)) μU := fun i =>
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hgm : ∀ k, AEStronglyMeasurable (g k) μU := fun k =>
    hχm.mul (V k).memLp.aestronglyMeasurable
  have hGm : ∀ k i, AEStronglyMeasurable (fun x => G k x i) μU := fun k i =>
    (hχm.mul ((V k).gradMemLp i).aestronglyMeasurable).add
      ((V k).memLp.aestronglyMeasurable.mul (hdχm i))
  have hgA : ∀ k, eLpNorm (g k) p volume ≤ A := by
    intro k
    rw [eLpNorm_eq_restrict_of_eq_zero hU (hgm k) (hg0 k)]
    refine (eLpNorm_mono (hgm k) fun x => ?_).trans (hVA k)
    simp only [hgdef, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 x)
  set B : ℝ≥0∞ := A + ENNReal.ofReal L * A with hBdef
  have hB : B ≠ ⊤ := (ENNReal.add_lt_top.2 ⟨hA.lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.lt_top⟩).ne
  have hGB : ∀ k i, eLpNorm (fun x => G k x i) p volume ≤ B := by
    intro k i
    rw [eLpNorm_eq_restrict_of_eq_zero hU (hGm k i) (hG0 k i)]
    have h1 : eLpNorm (fun x => χ x * (V k).grad x i) p μU ≤ A := by
      refine (eLpNorm_mono (hχm.mul ((V k).gradMemLp i).aestronglyMeasurable)
        fun x => ?_).trans (hVG k i)
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 x)
    have h2 : eLpNorm (fun x => (V k).toFun x * fderiv ℝ χ x (basisVec i)) p μU ≤
        ENNReal.ofReal L * A := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((V k).memLp.aestronglyMeasurable.mul (hdχm i)) (ae_of_all _ fun x => ?_) p).trans
        (mul_le_mul_right (hVA k) _)
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      first
        | exact mul_le_mul_of_nonneg_right (hL x i) (abs_nonneg _)
        | (rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hL x i) (abs_nonneg _))
    have h3 := eLpNorm_add_le (f := fun x => χ x * (V k).grad x i)
      (g := fun x => (V k).toFun x * fderiv ℝ χ x (basisVec i)) (μ := μU) hp
    exact h3.trans (add_le_add h1 h2)
  have hgmem : ∀ k, MemLp (g k) p volume := fun k => lt_of_le_of_lt (hgA k) hA.lt_top
  have hGmem : ∀ k i, MemLp (fun x => G k x i) p volume := fun k i =>
    lt_of_le_of_lt (hGB k i) hB.lt_top
  have hw : ∀ k, HasWeakGradientOn univ (g k) (G k) := fun k =>
    hasWeakGradientOn_univ_mul_of_tsupport_subset hp (V k) hχ hχc hχU
  set M : ℝ≥0∞ := ∑ _i : Fin n, B with hMdef
  have hM : M ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => hB
  have hmol : ∀ (ρ : ContDiffBump (0 : Vec n)) k,
      eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k - g k) p volume ≤
        ENNReal.ofReal ρ.rOut * M := fun ρ k =>
    (eLpNorm_normed_convolution_sub_le_of_hasWeakGradient hp hp_top (hgmem k) (hGmem k) (hw k)
      ρ).trans (mul_le_mul_right (Finset.sum_le_sum fun i _ => hGB k i) _)
  have hconvlim : ∀ ρ : ContDiffBump (0 : Vec n), ρ.rOut ≤ 1 →
      Tendsto (fun k => eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k)
        p volume) atTop (𝓝 0) := by
    intro ρ hρ1
    set ρn := ρ.normed volume with hρn
    obtain ⟨Cρ, hCρ⟩ := (ρ.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous
      (ρ.continuous_normed (μ := volume))
    have hrep : ∀ k x, (ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) x =
        ∫ y in U, (ρn (x - y) * χ y) * (V k).toFun y := by
      intro k x
      rw [convolution_lsmul_swap, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by simp [hχ0 y hy])]
      exact integral_congr_ae (ae_of_all _ fun y => by simp only [hgdef, smul_eq_mul]; ring)
    have hpt : ∀ x, Tendsto (fun k => (ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) x)
        atTop (𝓝 0) := by
      intro x
      simp_rw [hrep]
      exact hweak _ ((ρ.continuous_normed.comp (continuous_const.sub continuous_id)).mul
        hχ.continuous) hχc.mul_left
    have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
      rw [ENNReal.toReal_one, div_one, sub_nonneg]
      exact div_le_one_of_le₀ hP1 hP.le
    set D : ℝ≥0∞ := ENNReal.ofReal Cρ *
      (A * μU univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)) with hDdef
    have hD : D ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hA ?_)
      refine ENNReal.rpow_ne_top_of_nonneg hexp ?_
      rw [hμU, Measure.restrict_apply_univ]; exact hUfin
    have hbd : ∀ k x, ‖(ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) x‖ₑ ≤ D := by
      intro k x
      rw [hrep]
      calc ‖∫ y in U, ρn (x - y) * χ y * (V k).toFun y‖ₑ
          ≤ ∫⁻ y in U, ‖ρn (x - y) * χ y * (V k).toFun y‖ₑ :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ y in U, ENNReal.ofReal Cρ * ‖(V k).toFun y‖ₑ := lintegral_mono fun y => by
            rw [enorm_mul, enorm_mul]
            refine mul_le_mul_left ?_ _
            calc ‖ρn (x - y)‖ₑ * ‖χ y‖ₑ ≤ ENNReal.ofReal Cρ * 1 := by
                  refine mul_le_mul' ?_ ?_
                  · rw [Real.enorm_eq_ofReal_abs]
                    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hCρ (x - y))
                  · rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
                    exact ENNReal.ofReal_le_ofReal (hχ1 y)
              _ = ENNReal.ofReal Cρ := mul_one _
        _ = ENNReal.ofReal Cρ * eLpNorm (V k).toFun 1 μU := by
            rw [lintegral_const_mul'' _ (V k).memLp.aestronglyMeasurable.enorm,
              eLpNorm_one_eq_lintegral_enorm]
            all_goals exact (V k).memLp.aestronglyMeasurable
        _ ≤ D := by
            refine mul_le_mul_right ?_ _
            refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
              (V k).memLp.aestronglyMeasurable).trans ?_
            exact mul_le_mul_left (hVA k) _
    set K : Set (Vec n) := closedBall (0 : Vec n) 1 + tsupport χ with hKdef
    have hK : IsCompact K := (isCompact_closedBall _ _).add hχc
    have hsupp : ∀ k x, x ∉ K → (ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) x = 0 := by
      intro k x hx
      by_contra hne
      apply hx
      have hmem := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
        (f := ρn) (g := g k) (Function.mem_support.2 hne)
      refine Set.add_subset_add ?_ ?_ hmem
      · rw [hρn, ρ.support_normed_eq]
        exact ball_subset_closedBall.trans (closedBall_subset_closedBall hρ1)
      · intro y hy
        apply subset_tsupport
        intro h0
        apply hy
        simp [hgdef, h0]
    have hcont : ∀ k, Continuous (ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) := fun k =>
      (EllipticPdes.contDiff_normed_convolution ρ ((hgmem k).locallyIntegrable hp)).continuous
    have hlint : Tendsto (fun k => ∫⁻ x, ‖(ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) x‖ₑ
        ^ p.toReal) atTop (𝓝 0) := by
      have hdom := tendsto_lintegral_of_dominated_convergence (μ := volume)
        (F := fun k x => ‖(ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) x‖ₑ ^ p.toReal)
        (f := fun _ => 0) (K.indicator fun _ => D ^ p.toReal)
        (fun k => (ENNReal.continuous_rpow_const.comp
          (continuous_enorm.comp (hcont k))).measurable)
        (fun k => ae_of_all _ fun x => by
          by_cases hx : x ∈ K
          · rw [indicator_of_mem hx]
            exact ENNReal.rpow_le_rpow (hbd k x) hP.le
          · simp only
            rw [hsupp k x hx]
            simp [hP])
        (by
          rw [lintegral_indicator_const hK.isClosed.measurableSet]
          exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hP.le hD)
            hK.measure_lt_top.ne)
        (ae_of_all _ fun x => by
          have h1 := (continuous_enorm.tendsto (0 : ℝ)).comp (hpt x)
          have h2 := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _).comp h1
          have h3 : ‖(0 : ℝ)‖ₑ ^ p.toReal = 0 := by simp [hP]
          rw [h3] at h2
          exact h2)
      simpa using hdom
    have heq : ∀ k, eLpNorm (ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) p volume =
        (∫⁻ x, ‖(ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) x‖ₑ ^ p.toReal) ^
          (1 / p.toReal) := fun k =>
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top (hcont k).aestronglyMeasurable
    simp_rw [heq]
    have h2 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hlint
    rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] at h2
    exact h2
  refine ⟨hgmem, ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hr1, hrM⟩ := exists_pos_le_one_mul_ofReal_le hM (ENNReal.half_pos hε.ne')
  let ρ : ContDiffBump (0 : Vec n) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hρr : ρ.rOut = r := rfl
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hconvlim ρ (hρr ▸ hr1)) (ε / 2)
    (ENNReal.half_pos hε.ne')] with k hk
  have hsplit : g k = (g k - ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) +
      ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k := (sub_add_cancel _ _).symm
  calc eLpNorm (fun x => χ x * (V k).toFun x) p volume = eLpNorm (g k) p volume := rfl
    _ = eLpNorm ((g k - ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) +
        ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) p volume := by
        rw [← hsplit]
    _ ≤ eLpNorm (g k - ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) p volume +
        eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g k) p volume :=
        eLpNorm_add_le hp
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add ?_ hk
        rw [eLpNorm_sub_comm]
        exact (hmol ρ k).trans (by rw [hρr]; exact hrM)
    _ = ε := ENNReal.add_halves ε

/-! ## 8. Interior strong convergence (Lemma 5.2, compactness ingredient) -/

/-- **Interior strong `Lᵖ` convergence (eLpNorm form).** If `w k ⇀ u` weakly in `W^{1,p}(Q)`,
then `ϑ_δ (w k a - u a) → 0` in `Lᵖ(ℝⁿ)`, where `ϑ_δ = unitCubeCollarCutoff n δ`. -/
theorem WeaklyConverges.tendsto_eLpNorm_collarCutoff_mul_sub {m n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : ℕ → SobolevMap m n (cube n 1) p}
    {u : SobolevMap m n (cube n 1) p} (h : WeaklyConverges w u) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) (a : Fin m) :
    (∀ k, MemLp (fun x => unitCubeCollarCutoff n δ x * ((w k a).toFun x - (u a).toFun x))
      p volume) ∧
    Tendsto (fun k => eLpNorm (fun x => unitCubeCollarCutoff n δ x *
      ((w k a).toFun x - (u a).toFun x)) p volume) atTop (𝓝 0) := by
  have hp : 1 ≤ p := Fact.out
  have hU : MeasurableSet (cube n 1) := measurableSet_supercellOpen n 1
  have hUfin : volume (cube n 1) ≠ ⊤ := (volume_cube_lt_top n).ne
  set μU : Measure (Vec n) := volume.restrict (cube n 1) with hμU
  set V : ℕ → W1pFunction (cube n 1) p := fun k => (w k a).sub hp (u a) with hVdef
  have hVfun : ∀ k, (V k).toFun = fun x => (w k a).toFun x - (u a).toFun x := fun k =>
    funext fun x => W1pFunction.sub_toFun hp _ _ x
  obtain ⟨C, _, hC⟩ := h.exists_eLpNorm_bound
  set A : ℝ≥0∞ := ENNReal.ofReal C + (eLpNorm (u a).toFun p μU +
    ∑ i : Fin n, eLpNorm (fun x => (u a).grad x i) p μU) with hAdef
  have hA : A ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.add_ne_top.2
      ⟨(u a).memLp.eLpNorm_ne_top, ENNReal.sum_ne_top.2 fun i _ => ?_⟩⟩
    exact ((u a).gradMemLp i).eLpNorm_ne_top
  have hVA : ∀ k, eLpNorm (V k).toFun p μU ≤ A := by
    intro k
    rw [hVfun k]
    refine (eLpNorm_sub_le (f := (w k a).toFun) (g := (u a).toFun) hp).trans
      (add_le_add (hC k a).1 ?_)
    exact le_self_add
  have hVG : ∀ k i, eLpNorm (fun x => (V k).grad x i) p μU ≤ A := by
    intro k i
    have : (fun x => (V k).grad x i) =
        (fun x => (w k a).grad x i) - (fun x => (u a).grad x i) :=
      funext fun x => W1pFunction.sub_grad hp _ _ x i
    rw [this]
    refine (eLpNorm_sub_le hp).trans (add_le_add ((hC k a).2 i) ?_)
    exact (Finset.single_le_sum (f := fun j => eLpNorm (fun x => (u a).grad x j) p μU)
      (fun j _ => zero_le) (Finset.mem_univ i)).trans le_add_self
  have hweak : ∀ φ : Vec n → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => ∫ x in cube n 1, φ x * (V k).toFun x) atTop (𝓝 0) := by
    intro φ hφ hφc
    obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ
    have hBabs : ∀ x, |φ x| ≤ B := fun x => by simpa [Real.norm_eq_abs] using hB x
    have h1 := h.tendsto_integral_mul_toFun a φ hφ.aestronglyMeasurable B hBabs
    have heq : ∀ k, ∫ x in cube n 1, φ x * (V k).toFun x =
        (∫ x in cube n 1, φ x * (w k a).toFun x) - ∫ x in cube n 1, φ x * (u a).toFun x := by
      intro k
      rw [← integral_sub, hVfun k]
      · exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
      · exact ((w k a).memLp.integrable hp).bdd_mul hφ.aestronglyMeasurable
          (ae_of_all _ fun x => hB x)
      · exact ((u a).memLp.integrable hp).bdd_mul hφ.aestronglyMeasurable
          (ae_of_all _ fun x => hB x)
    simp_rw [heq]
    simpa using h1.sub_const (∫ x in cube n 1, φ x * (u a).toFun x)
  have hχ1 : ∀ x, |unitCubeCollarCutoff n δ x| ≤ 1 := fun x => by
    have := unitCubeCollarCutoff_mem_Icc n δ x
    exact abs_le.2 ⟨by linarith [this.1], this.2⟩
  have hmain := tendsto_eLpNorm_mul_cutoff_of_weak hU hUfin hp hp_top V hA hVA hVG hweak
    (unitCubeCollarCutoff_contDiff n δ) (unitCubeCollarCutoff_hasCompactSupport n hδ)
    (unitCubeCollarCutoff_tsupport_subset_unitCube n hδ hδ') hχ1 (L := 32 / δ)
    (fun x i => unitCubeCollarCutoff_deriv_bound n hδ x i)
  simp only [hVfun] at hmain
  exact hmain

/-- **Interior strong `Lᵖ` convergence (Lemma 5.2, compactness ingredient).** If `w k ⇀ u`
weakly in `W^{1,p}(Q)`, `1 ≤ p < ∞`, then `w k a → u a` strongly in `Lᵖ([δ, 1 - δ]ⁿ)`. -/
theorem WeaklyConverges.tendsto_setIntegral_rpow_innerClosedCube {m n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : ℕ → SobolevMap m n (cube n 1) p}
    {u : SobolevMap m n (cube n 1) p} (h : WeaklyConverges w u) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) (a : Fin m) :
    Tendsto (fun k => ∫ x in innerClosedCube n δ, |(w k a).toFun x - (u a).toFun x| ^ p.toReal)
      atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  obtain ⟨hmem, hlim⟩ := h.tendsto_eLpNorm_collarCutoff_mul_sub hp_top hδ hδ' a
  refine (tendsto_setIntegral_abs_rpow_of_tendsto_eLpNorm hp0 hp_top hmem hlim
    (innerClosedCube n δ)).congr' (Eventually.of_forall fun k => ?_)
  refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
  simp only [unitCubeCollarCutoff_eq_one_on_inner n hδ hx, one_mul]

end GClosure.Homogenization.Variational
