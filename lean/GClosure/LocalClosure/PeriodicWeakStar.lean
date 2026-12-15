module

public import GClosure.LocalClosure.Inclusion
public import GClosure.LocalClosure.DomainIndependence
public import GClosure.Homogenization.PeriodicRescalingAndMollification
public import GClosure.Homogenization.MultiTileGluing
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-!
# Weak-star convergence of phase maps: periodic rescalings and diagonal selection

Tools for the proof of the reverse inclusion in Theorem 1.1 of the paper.

* `tendsto_lintegral_abs_mul_of_tendsto` : if `f_ℓ` is uniformly bounded and `f_ℓ → 0` in `L¹`,
  then `f_ℓ ψ → 0` in `L¹` for every integrable `ψ`.
* `exists_threshold_phaseWeakStarConverges_of_tendsto` : diagonal selection. If
  `χ ℓ j ⇀* θ_ℓ` as `j → ∞` for every `ℓ`, and `θ_ℓ → θ` in `L¹(Ω)` (all bounded by `1`), then
  there are thresholds `J ℓ` such that `χ ℓ (j ℓ) ⇀* θ` whenever `j ℓ ≥ J ℓ` eventually.
* `exists_threshold_phaseWeakStarConverges` : the special case `θ_ℓ = θ`.
* `tendsto_integral_periodic_smul_mul` : Riemann–Lebesgue lemma, `∫ g(J x) ψ(x) dx → (∫_Q g) ∫ ψ`
  for bounded measurable `1`-periodic `g` and `ψ ∈ L¹(ℝⁿ)`.
* `phaseWeakStarConverges_of_periodic` : `η(j_k ·) ⇀* θ` for a periodic phase map `η` with volume
  fractions `θ`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 1. Products with a sequence converging in `L¹` and bounded in `L^∞` -/

/-- If `|f_ℓ| ≤ C` a.e. and `∫ |f_ℓ| → 0`, then `∫ |f_ℓ ψ| → 0` for every integrable `ψ`. -/
theorem tendsto_lintegral_abs_mul_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {C : ℝ} (hfb : ∀ ℓ, ∀ᵐ x ∂μ, |f ℓ x| ≤ C)
    (hf : Tendsto (fun ℓ => ∫⁻ x, ENNReal.ofReal |f ℓ x| ∂μ) atTop (𝓝 0))
    {ψ : α → ℝ} (hψ : Integrable ψ μ) :
    Tendsto (fun ℓ => ∫⁻ x, ENNReal.ofReal |f ℓ x * ψ x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨g, hgm, hψg⟩ := hψ.1
  have hgL : MemLp g 1 μ := (memLp_one_iff_integrable.2 hψ).ae_eq hψg
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := by simpa using hε.ne'
  have hδ : (0 : ℝ≥0∞) < ε / 2 / ENNReal.ofReal C := by
    simp only [ENNReal.div_pos_iff, ne_eq]
    exact ⟨hε2.ne', ENNReal.ofReal_ne_top⟩
  obtain ⟨M, hM⟩ := hgL.eLpNorm_indicator_norm_ge_le hgm hδ
  have hset : MeasurableSet {x | M ≤ (‖g x‖₊ : ℝ)} :=
    measurableSet_le measurable_const hgm.measurable.nnnorm.coe_nnreal_real
  have hlim := ENNReal.Tendsto.const_mul hf (Or.inr (ENNReal.ofReal_ne_top (r := M)))
  rw [mul_zero] at hlim
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) (ε / 2) hε2] with ℓ hℓ
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal |f ℓ x * ψ x| ≤
      ENNReal.ofReal C * ‖{x | M ≤ (‖g x‖₊ : ℝ)}.indicator g x‖ₑ +
        ENNReal.ofReal M * ENNReal.ofReal |f ℓ x| := by
    filter_upwards [hfb ℓ, hψg] with x hx hxg
    rw [hxg, abs_mul]
    by_cases hMx : M ≤ (‖g x‖₊ : ℝ)
    · rw [Set.indicator_of_mem (show x ∈ {x | M ≤ (‖g x‖₊ : ℝ)} from hMx),
        Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (le_trans (abs_nonneg _) hx)]
      refine le_trans ?_ le_self_add
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    · push Not at hMx
      have hgM : |g x| ≤ M := by
        rw [coe_nnnorm, Real.norm_eq_abs] at hMx; exact hMx.le
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hgM
      rw [← ENNReal.ofReal_mul hM0]
      refine le_trans ?_ le_add_self
      exact ENNReal.ofReal_le_ofReal (by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hgM (abs_nonneg _))
  calc ∫⁻ x, ENNReal.ofReal |f ℓ x * ψ x| ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal C * ‖{x | M ≤ (‖g x‖₊ : ℝ)}.indicator g x‖ₑ +
          ENNReal.ofReal M * ENNReal.ofReal |f ℓ x|) ∂μ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal C * eLpNorm ({x | M ≤ (‖g x‖₊ : ℝ)}.indicator g) 1 μ +
          ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal |f ℓ x| ∂μ := by
        rw [lintegral_add_left' (((hgm.indicator hset).measurable.enorm).const_mul _).aemeasurable,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm]
        exact (hgm.indicator hset).aestronglyMeasurable
    _ ≤ ENNReal.ofReal C * (ε / 2 / ENNReal.ofReal C) + ε / 2 := by
        gcongr
    _ ≤ ε / 2 + ε / 2 := by gcongr; exact ENNReal.mul_div_le
    _ = ε := ENNReal.add_halves ε

/-! ## 2. Diagonal selection -/

/-- **Diagonal selection for weak-star convergence of phase maps (two-sequence version).**
If for every `ℓ` the phase maps `χ ℓ j` converge weakly-star on `Ω` to `θseq ℓ` as `j → ∞`, and
`θseq ℓ → θ` in `L¹(Ω)` componentwise, all bounded by `1` in absolute value, then there are
thresholds `J ℓ` such that `χ ℓ (j ℓ) ⇀* θ` on `Ω` for every choice `j ℓ ≥ J ℓ` (eventually). -/
theorem exists_threshold_phaseWeakStarConverges_of_tendsto {n N : ℕ} {Ω : Set (Vec n)}
    {χ : ℕ → ℕ → Vec n → Fin N} {θseq : ℕ → Vec n → Fin N → ℝ} {θ : Vec n → Fin N → ℝ}
    (hθseqm : ∀ ℓ i, AEMeasurable (fun x => θseq ℓ x i) (volume.restrict Ω))
    (hθseqb : ∀ ℓ, ∀ᵐ x ∂volume.restrict Ω, ∀ i, |θseq ℓ x i| ≤ 1)
    (hθm : ∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω))
    (hθb : ∀ᵐ x ∂volume.restrict Ω, ∀ i, |θ x i| ≤ 1)
    (hconv : ∀ i, Tendsto (fun ℓ => ∫⁻ x in Ω, ENNReal.ofReal |θseq ℓ x i - θ x i|) atTop (𝓝 0))
    (h : ∀ ℓ, PhaseWeakStarConverges Ω (χ ℓ) (θseq ℓ)) :
    ∃ J : ℕ → ℕ, ∀ j : ℕ → ℕ, (∀ᶠ ℓ in atTop, J ℓ ≤ j ℓ) →
      PhaseWeakStarConverges Ω (fun ℓ => χ ℓ (j ℓ)) θ := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 1 (volume.restrict Ω)) := Lp.SecondCountableTopology
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Lp ℝ 1 (volume.restrict Ω))
  set ψs : ℕ → Vec n → ℝ := fun s => (d s : Vec n → ℝ) with hψs_def
  have hψsi : ∀ s, IntegrableOn (ψs s) Ω := fun s => L1.integrable_coeFn (d s)
  have hev : ∀ ℓ, ∀ᶠ k in atTop, ∀ s ∈ Finset.range (ℓ + 1), ∀ i,
      dist (∫ x in Ω ∩ χ ℓ k ⁻¹' {i}, ψs s x) (∫ x in Ω, θseq ℓ x i * ψs s x)
        < 1 / ((ℓ : ℝ) + 1) := by
    intro ℓ
    rw [Filter.eventually_all_finset]
    intro s _
    rw [Filter.eventually_all]
    intro i
    exact (h ℓ i (ψs s) (hψsi s)).eventually (Metric.ball_mem_nhds _ (by positivity))
  choose J hJ using fun ℓ => eventually_atTop.1 (hev ℓ)
  refine ⟨J, fun j hj i ψ hψ => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ : ∃ s, ∫ x in Ω, |ψ x - ψs s x| < ε / 4 := by
    obtain ⟨s, hs⟩ := Metric.denseRange_iff.1 hd (hψ.toL1 ψ) (ε / 4) (by positivity)
    refine ⟨s, lt_of_eq_of_lt ?_ hs⟩
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toL1] with x hx
    rw [hx, Real.dist_eq]
  -- the `L¹` convergence `θseq ℓ → θ` tested against `ψs s`
  have hA := tendsto_lintegral_abs_mul_of_tendsto (μ := volume.restrict Ω)
    (f := fun ℓ x => θseq ℓ x i - θ x i) (C := 2)
    (fun ℓ => by
      filter_upwards [hθseqb ℓ, hθb] with x h1 h2
      calc |θseq ℓ x i - θ x i| ≤ |θseq ℓ x i| + |θ x i| := abs_sub _ _
        _ ≤ 2 := by linarith [h1 i, h2 i])
    (hconv i) (hψsi s)
  have hA' : ∀ᶠ ℓ in atTop, ∫⁻ x in Ω, ENNReal.ofReal |(θseq ℓ x i - θ x i) * ψs s x|
      < ENNReal.ofReal (ε / 4) :=
    hA.eventually (gt_mem_nhds (by simpa using hε))
  have hsmall : ∀ᶠ ℓ : ℕ in atTop, 1 / ((ℓ : ℝ) + 1) < ε / 4 := by
    have : Tendsto (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (hj.and (hA'.and (hsmall.and (eventually_ge_atTop s))))
  refine ⟨L, fun ℓ hℓ => ?_⟩
  obtain ⟨hjℓ, hAℓ, hsℓ, hsl⟩ := hL ℓ hℓ
  set E := χ ℓ (j ℓ) ⁻¹' {i}
  have hψs' := hψsi s
  -- integrability facts
  have hbdd : ∀ (t : Vec n → ℝ), AEMeasurable t (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict Ω, |t x| ≤ 1) → ∀ φ : Vec n → ℝ, IntegrableOn φ Ω →
      IntegrableOn (fun x => t x * φ x) Ω := fun t ht htb φ hφ =>
    hφ.bdd_mul ht.aestronglyMeasurable (by simpa [Real.norm_eq_abs] using htb)
  have hθb' : ∀ᵐ x ∂volume.restrict Ω, |θ x i| ≤ 1 := by
    filter_upwards [hθb] with x hx using hx i
  have hθseqb' : ∀ᵐ x ∂volume.restrict Ω, |θseq ℓ x i| ≤ 1 := by
    filter_upwards [hθseqb ℓ] with x hx using hx i
  have hI1 := hbdd _ (hθm i) hθb' ψ hψ
  have hI2 := hbdd _ (hθm i) hθb' _ hψs'
  have hI3 := hbdd _ (hθseqm ℓ i) hθseqb' _ hψs'
  -- term 1
  have hT1 : |(∫ x in Ω ∩ E, ψ x) - ∫ x in Ω ∩ E, ψs s x| ≤ ∫ x in Ω, |ψ x - ψs s x| := by
    rw [← integral_sub (hψ.mono_set inter_subset_left) (hψs'.mono_set inter_subset_left)]
    calc |∫ x in Ω ∩ E, (ψ x - ψs s x)| ≤ ∫ x in Ω ∩ E, |ψ x - ψs s x| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Ω ∩ E)) (fun x => ψ x - ψs s x)
      _ ≤ ∫ x in Ω, |ψ x - ψs s x| :=
          setIntegral_mono_set (hψ.sub hψs').abs
            (Eventually.of_forall fun x => abs_nonneg _) inter_subset_left.eventuallyLE
  -- term 2
  have hT2 := hJ ℓ (j ℓ) hjℓ s (Finset.mem_range.2 (by omega)) i
  rw [Real.dist_eq] at hT2
  -- term 3
  have hT3 : |(∫ x in Ω, θseq ℓ x i * ψs s x) - ∫ x in Ω, θ x i * ψs s x| < ε / 4 := by
    rw [← integral_sub hI3 hI2]
    have hfun : (fun x => θseq ℓ x i * ψs s x - θ x i * ψs s x) =
        fun x => (θseq ℓ x i - θ x i) * ψs s x := by funext x; ring
    rw [hfun]
    refine lt_of_le_of_lt ?_ (ENNReal.toReal_lt_of_lt_ofReal hAℓ)
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_lintegral_norm (μ := volume.restrict Ω)
        (fun x => (θseq ℓ x i - θ x i) * ψs s x)
  -- term 4
  have hT4 : |(∫ x in Ω, θ x i * ψs s x) - ∫ x in Ω, θ x i * ψ x| ≤
      ∫ x in Ω, |ψ x - ψs s x| := by
    rw [← integral_sub hI2 hI1]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le (f := fun x => θ x i * ψs s x - θ x i * ψ x)
        (g := fun x => |ψ x - ψs s x|) (hψ.sub hψs').abs (by
        filter_upwards [hθb'] with x hx
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sub_comm]
        exact mul_le_of_le_one_left (abs_nonneg _) hx)
  rw [Real.dist_eq]
  have e1 := abs_le.1 hT1
  have e2 := abs_lt.1 hT2
  have e3 := abs_lt.1 hT3
  have e4 := abs_le.1 hT4
  refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-- **Diagonal selection for weak-star convergence of phase maps.** If for every `ℓ` the phase
maps `χ ℓ j` converge weakly-star on `Ω` to `θ` as `j → ∞` (with `|θ| ≤ 1`), there are thresholds
`J ℓ` such that `χ ℓ (j ℓ) ⇀* θ` on `Ω` for every choice `j ℓ ≥ J ℓ` (eventually). -/
theorem exists_threshold_phaseWeakStarConverges {n N : ℕ} {Ω : Set (Vec n)}
    {χ : ℕ → ℕ → Vec n → Fin N} {θ : Vec n → Fin N → ℝ}
    (hθm : ∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω))
    (hθb : ∀ᵐ x ∂volume.restrict Ω, ∀ i, |θ x i| ≤ 1)
    (h : ∀ ℓ, PhaseWeakStarConverges Ω (χ ℓ) θ) :
    ∃ J : ℕ → ℕ, ∀ j : ℕ → ℕ, (∀ᶠ ℓ in atTop, J ℓ ≤ j ℓ) →
      PhaseWeakStarConverges Ω (fun ℓ => χ ℓ (j ℓ)) θ :=
  exists_threshold_phaseWeakStarConverges_of_tendsto (θseq := fun _ => θ)
    (fun _ i => hθm i) (fun _ => hθb) hθm hθb
    (fun i => by simp only [sub_self, abs_zero, ENNReal.ofReal_zero, lintegral_zero]
                 exact tendsto_const_nhds) h

/-! ## 3. Riemann–Lebesgue lemma for periodic functions -/

open GClosure.Homogenization.Variational (periodicBoxN cellIndexFinsetN intShiftVecN
  integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN)

/-- Change of variables `y = c • x` in `∫ F(c x) φ(x) dx`. -/
theorem integral_smul_mul_eq {n : ℕ} {c : ℝ} (hc : 0 < c) (F φ : Vec n → ℝ) :
    ∫ x, F (c • x) * φ x = (c ^ n)⁻¹ * ∫ y, F y * φ (c⁻¹ • y) := by
  have h := Measure.integral_comp_smul (volume : Measure (Vec n))
    (fun y => F y * φ (c⁻¹ • y)) c
  simp only [inv_smul_smul₀ hc.ne', Module.finrank_fin_fun, smul_eq_mul] at h
  rw [h, abs_of_pos (by positivity)]

/-- A vector of sup-norm at most `N` lies in `[-N, N+1)ⁿ`. -/
lemma mem_periodicBoxN_of_norm_le {n N : ℕ} {y : Vec n} (hy : ‖y‖ ≤ N) :
    y ∈ periodicBoxN n 1 N := by
  intro i _
  have h := (norm_le_pi_norm y i).trans hy
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [Nat.cast_one, mul_one, Set.mem_Ico]
  exact ⟨h.1, by linarith [h.2]⟩

/-- `#{-N, …, N}ⁿ = (2N+1)ⁿ`. -/
lemma card_cellIndexFinsetN_real (n N : ℕ) :
    ((cellIndexFinsetN n N).card : ℝ) = (2 * (N : ℝ) + 1) ^ n := by
  rw [GClosure.Homogenization.Variational.cellIndexFinsetN, Fintype.card_piFinset_const,
    Int.card_Icc]
  have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [this]
  push_cast
  ring

/-- Points of the open unit cube have sup-norm at most `1`. -/
lemma norm_le_one_of_mem_supercellOpen {n : ℕ} {y : Vec n} (hy : y ∈ supercellOpen n 1) :
    ‖y‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hy i).1], (hy i).2.le⟩

/-- The open unit cube has volume `1`. -/
lemma volume_supercellOpen_one (n : ℕ) : volume (supercellOpen n 1) = 1 := by
  rw [volume_supercellOpen n zero_le_one]; simp

/-- **Riemann–Lebesgue lemma for periodic functions, continuous compactly supported tests.**
If `g` is bounded, measurable and `1`-periodic, then `∫ g(J x) φ(x) dx → (∫_Q g) ∫ φ` for
every continuous compactly supported `φ`. -/
theorem tendsto_integral_periodic_smul_mul_of_hasCompactSupport {n : ℕ} {g : Vec n → ℝ}
    (hgm : Measurable g) (hgper : IsPeriodicOnSupercell 1 g) {B : ℝ} (hgB : ∀ x, |g x| ≤ B)
    {φ : Vec n → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    Tendsto (fun J : ℕ => ∫ x, g ((J : ℝ) • x) * φ x) atTop
      (𝓝 ((∫ y in supercellOpen n 1, g y) * ∫ x, φ x)) := by
  set m := ∫ y in supercellOpen n 1, g y with hm_def
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hgB 0)
  have hvolQ := volume_supercellOpen_one n
  have hvolQr : volume.real (supercellOpen n 1) = 1 := by
    rw [measureReal_def, hvolQ]; simp
  have hQfin : volume (supercellOpen n 1) ≠ ∞ := by rw [hvolQ]; exact ENNReal.one_ne_top
  have hconstQ : ∀ a : ℝ, IntegrableOn (fun _ => a) (supercellOpen n 1) :=
    fun a => integrableOn_const hQfin
  have hgQ : IntegrableOn g (supercellOpen n 1) :=
    (hconstQ B).mono' hgm.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hgB x)
  have hcube : (GClosure.Homogenization.Variational.cube n ((1 : ℕ) : ℝ) : Set (Vec n)) =
      supercellOpen n 1 := by
    simp [GClosure.Homogenization.Variational.cube]
  -- a radius for the support of `φ`
  obtain ⟨C, hC⟩ := hφs.isCompact.isBounded.exists_norm_le
  set R : ℕ := ⌈C⌉₊ + 1 with hR
  have hR1 : (1 : ℝ) ≤ R := by simp [hR]
  have hCR : ∀ x ∈ tsupport φ, ‖x‖ ≤ R := fun x hx =>
    (hC x hx).trans ((Nat.le_ceil C).trans (by simp [hR]))
  have huc := hφs.uniformContinuous_of_continuous hφc
  set K : ℝ := (B + |m|) * (3 * R) ^ n with hK
  have hK0 : 0 ≤ K := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (K + 1) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuous_iff.1 huc ε' hε'pos
  obtain ⟨J0, hJ0⟩ := exists_nat_gt (1 / δ)
  refine ⟨J0, fun J hJ => ?_⟩
  have hJδ : 1 / δ < (J : ℝ) := hJ0.trans_le (by exact_mod_cast hJ)
  have hJpos : (0 : ℝ) < J := lt_trans (by positivity) hJδ
  have hJ1 : (1 : ℝ) ≤ J := by
    have : 0 < J := by exact_mod_cast hJpos
    exact_mod_cast this
  have hJinv : (J : ℝ)⁻¹ < δ := by
    rw [one_div] at hJδ; exact (inv_lt_comm₀ hδ hJpos).1 hJδ
  set c : ℝ := (J : ℝ) with hc
  set N : ℕ := J * R with hN
  set η : Vec n → ℝ := fun y => φ (c⁻¹ • y) with hη
  have hηc : Continuous η := hφc.comp (continuous_const_smul _)
  have hηs : HasCompactSupport η := hφs.comp_smul (inv_ne_zero hJpos.ne')
  have hηsub : tsupport η ⊆ periodicBoxN n 1 N := by
    refine subset_trans ?_ (fun y (hy : ‖y‖ ≤ (N : ℝ)) => mem_periodicBoxN_of_norm_le hy)
    refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const)
    intro y hy
    have h1 := hCR _ (subset_tsupport φ hy)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hJpos, inv_mul_le_iff₀ hJpos] at h1
    change ‖y‖ ≤ ((J * R : ℕ) : ℝ)
    push_cast
    exact h1
  set S : Vec n → ℝ := fun y => ∑ k ∈ cellIndexFinsetN n N, η (y + intShiftVecN 1 k) with hS
  have hfold1 : ∫ x, g x * η x = ∫ y in supercellOpen n 1, g y * S y := by
    have := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN (L := 1) le_rfl N
      (F := g) (η := η) (by rw [hcube]; exact hgQ) hgper hηc hηs hηsub
    rw [hcube] at this
    exact this
  have hfold2 : ∫ x, η x = ∫ y in supercellOpen n 1, S y := by
    have := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN (L := 1) le_rfl N
      (F := fun _ => (1 : ℝ)) (η := η) (by rw [hcube]; exact hconstQ 1) (fun _ _ => rfl)
      hηc hηs hηsub
    rw [hcube] at this
    simpa only [one_mul] using this
  have hA : ∫ x, g (c • x) * φ x = (c ^ n)⁻¹ * ∫ y, g y * η y :=
    integral_smul_mul_eq hJpos g φ
  have hB : ∫ x, φ x = (c ^ n)⁻¹ * ∫ y, η y := by
    simpa only [one_mul] using integral_smul_mul_eq hJpos (fun _ => (1 : ℝ)) φ
  -- integrability on the cell
  have hSc : Continuous S :=
    continuous_finsetSum _ fun k _ => hηc.comp (continuous_id.add continuous_const)
  have hSQ : IntegrableOn S (supercellOpen n 1) :=
    (hSc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec n) 1)).mono_set
      fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_le_one_of_mem_supercellOpen hy
  have hgS : IntegrableOn (fun y => g y * S y) (supercellOpen n 1) :=
    hSQ.bdd_mul (c := B) hgm.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hgB x)
  -- the key identity
  have hkey : (∫ y in supercellOpen n 1, g y * S y) - m * ∫ y in supercellOpen n 1, S y =
      ∫ y in supercellOpen n 1, (g y - m) * (S y - S 0) := by
    have e1 : (∫ y in supercellOpen n 1, (g y - m) * (S y - S 0)) =
        ∫ y in supercellOpen n 1, ((g y * S y - m * S y) - (g y - m) * S 0) := by
      congr 1; funext y; ring
    have i1 : (∫ y in supercellOpen n 1, ((g y * S y - m * S y) - (g y - m) * S 0)) =
        (∫ y in supercellOpen n 1, (g y * S y - m * S y)) -
          ∫ y in supercellOpen n 1, (g y - m) * S 0 :=
      integral_sub (hgS.sub (hSQ.const_mul m)) ((hgQ.sub (hconstQ m)).mul_const _)
    have i2 : (∫ y in supercellOpen n 1, (g y * S y - m * S y)) =
        (∫ y in supercellOpen n 1, g y * S y) - ∫ y in supercellOpen n 1, m * S y :=
      integral_sub hgS (hSQ.const_mul m)
    have i3 : (∫ y in supercellOpen n 1, (g y - m)) =
        (∫ y in supercellOpen n 1, g y) - ∫ y in supercellOpen n 1, m :=
      integral_sub hgQ (hconstQ m)
    have i4 : (∫ y in supercellOpen n 1, (g y - m) * S 0) =
        (∫ y in supercellOpen n 1, (g y - m)) * S 0 := integral_mul_const _ _
    have i5 : (∫ y in supercellOpen n 1, m * S y) = m * ∫ y in supercellOpen n 1, S y :=
      integral_const_mul _ _
    rw [e1, i1, i2, i4, i3, i5, setIntegral_const, hvolQr, ← hm_def]
    simp
  -- pointwise bound
  have hbound : ∀ y ∈ supercellOpen n 1, ‖(g y - m) * (S y - S 0)‖ ≤
      (B + |m|) * (((cellIndexFinsetN n N).card : ℝ) * ε') := by
    intro y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |g y - m| ≤ B + |m| := (abs_sub _ _).trans (by linarith [hgB y])
    have h2 : |S y - S 0| ≤ ((cellIndexFinsetN n N).card : ℝ) * ε' := by
      simp only [hS, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
      have hd : dist (c⁻¹ • (y + intShiftVecN 1 k)) (c⁻¹ • (0 + intShiftVecN 1 k)) < δ := by
        rw [dist_eq_norm, ← smul_sub, zero_add, add_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos hJpos]
        calc c⁻¹ * ‖y‖ ≤ c⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (norm_le_one_of_mem_supercellOpen hy) (by positivity)
          _ < δ := by rw [mul_one]; exact hJinv
      have := hδφ hd
      rw [Real.dist_eq] at this
      exact this.le
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hint : |∫ y in supercellOpen n 1, (g y - m) * (S y - S 0)| ≤
      (B + |m|) * (((cellIndexFinsetN n N).card : ℝ) * ε') := by
    have := norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 hQfin) hbound
    rwa [hvolQr, mul_one, Real.norm_eq_abs] at this
  have hcard : ((cellIndexFinsetN n N).card : ℝ) ≤ c ^ n * (3 * R) ^ n := by
    rw [card_cellIndexFinsetN_real, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have hNc : ((N : ℕ) : ℝ) = c * R := by simp [hN, hc]
    rw [hNc]
    nlinarith [mul_le_mul hJ1 hR1 zero_le_one (by positivity : (0 : ℝ) ≤ J)]
  have hcn : 0 < c ^ n := by positivity
  rw [Real.dist_eq, hA, hB, hfold1, hfold2,
    show (c ^ n)⁻¹ * (∫ y in supercellOpen n 1, g y * S y) -
        m * ((c ^ n)⁻¹ * ∫ y in supercellOpen n 1, S y) =
        (c ^ n)⁻¹ * ((∫ y in supercellOpen n 1, g y * S y) -
          m * ∫ y in supercellOpen n 1, S y) by ring,
    hkey, abs_mul, abs_of_pos (inv_pos.2 hcn)]
  calc (c ^ n)⁻¹ * |∫ y in supercellOpen n 1, (g y - m) * (S y - S 0)|
      ≤ (c ^ n)⁻¹ * ((B + |m|) * (((cellIndexFinsetN n N).card : ℝ) * ε')) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ ≤ (c ^ n)⁻¹ * ((B + |m|) * ((c ^ n * (3 * R) ^ n) * ε')) := by gcongr
    _ = K * ε' := by rw [hK]; field_simp
    _ < ε := by
        rw [hε', mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Riemann–Lebesgue lemma for periodic functions.** If `g` is bounded, measurable and
`1`-periodic, then `∫ g(J x) ψ(x) dx → (∫_Q g) ∫ ψ` for every `ψ ∈ L¹(ℝⁿ)`. -/
theorem tendsto_integral_periodic_smul_mul {n : ℕ} {g : Vec n → ℝ}
    (hgm : Measurable g) (hgper : IsPeriodicOnSupercell 1 g) {B : ℝ} (hgB : ∀ x, |g x| ≤ B)
    {ψ : Vec n → ℝ} (hψ : Integrable ψ) :
    Tendsto (fun J : ℕ => ∫ x, g ((J : ℝ) • x) * ψ x) atTop
      (𝓝 ((∫ y in supercellOpen n 1, g y) * ∫ x, ψ x)) := by
  set m := ∫ y in supercellOpen n 1, g y with hm_def
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hgB 0)
  set K : ℝ := B + |m| + 1 with hK
  have hKpos : 0 < K := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, hφs, hψφ, hφc, hφi⟩ :=
    hψ.exists_hasCompactSupport_integral_sub_le (show 0 < ε / (4 * K) by positivity)
  obtain ⟨J0, hJ0⟩ := Metric.tendsto_atTop.1
    (tendsto_integral_periodic_smul_mul_of_hasCompactSupport hgm hgper hgB hφc hφs)
    (ε / 2) (by positivity)
  refine ⟨J0, fun J hJ => ?_⟩
  have h1 := hJ0 J hJ
  rw [Real.dist_eq] at h1 ⊢
  have hgJ : Measurable fun x : Vec n => g ((J : ℝ) • x) := hgm.comp (measurable_const_smul _)
  have hbJ : ∀ᵐ x ∂(volume : Measure (Vec n)), ‖g ((J : ℝ) • x)‖ ≤ B :=
    ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hgB _
  have hI1 : Integrable (fun x => g ((J : ℝ) • x) * ψ x) := hψ.bdd_mul hgJ.aestronglyMeasurable hbJ
  have hI2 : Integrable (fun x => g ((J : ℝ) • x) * φ x) := hφi.bdd_mul hgJ.aestronglyMeasurable hbJ
  have hdiff : |(∫ x, g ((J : ℝ) • x) * ψ x) - ∫ x, g ((J : ℝ) • x) * φ x| ≤ B * (ε / (4 * K)) := by
    rw [← integral_sub hI1 hI2]
    calc |∫ x, (g ((J : ℝ) • x) * ψ x - g ((J : ℝ) • x) * φ x)|
        ≤ ∫ x, B * ‖ψ x - φ x‖ := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((hψ.sub hφi).norm.const_mul B) ?_
          filter_upwards [hbJ] with x hx
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = B * ∫ x, ‖ψ x - φ x‖ := integral_const_mul _ _
      _ ≤ B * (ε / (4 * K)) := mul_le_mul_of_nonneg_left hψφ hB0
  have hdiff2 : |m * (∫ x, φ x) - m * ∫ x, ψ x| ≤ |m| * (ε / (4 * K)) := by
    rw [← mul_sub, abs_mul, ← integral_sub hφi hψ]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x => ?_)) hψφ
    exact norm_sub_rev _ _
  have hsum : (B + |m|) * (ε / (4 * K)) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg m]
  have e1 := abs_le.1 hdiff
  have e2 := abs_le.1 hdiff2
  have e3 := abs_lt.1 h1
  refine abs_lt.2 ⟨?_, ?_⟩ <;> nlinarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- **Riemann–Lebesgue lemma for periodic phase maps.** If `η` is a measurable `Q`-periodic phase
map with volume fractions `θ` and `j k → ∞`, then the rescaled phase maps `x ↦ η(j_k x)`
converge weakly-star to the constant `θ` on every measurable `Ω`. -/
theorem phaseWeakStarConverges_of_periodic {n N : ℕ} {η : Vec n → Fin N} (hη : Measurable η)
    (hper : IsPeriodicOnSupercell 1 η) {θ : Fin N → ℝ} (hθ : ∀ i, phaseFraction η i = θ i)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (Ω : Set (Vec n)) (hΩ : MeasurableSet Ω) :
    PhaseWeakStarConverges Ω (fun k x => η ((j k : ℝ) • x)) (fun _ => θ) := by
  intro i ψ hψ
  set g : Vec n → ℝ := (η ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) with hg
  have hE : MeasurableSet (η ⁻¹' {i}) := hη (measurableSet_singleton i)
  have hgm : Measurable g := measurable_const.indicator hE
  have hgper : IsPeriodicOnSupercell 1 g := fun x k => by
    simp only [hg, Set.indicator, Set.mem_preimage, hper x k]
  have hgB : ∀ x, |g x| ≤ 1 := fun x => by
    by_cases hx : x ∈ η ⁻¹' {i} <;> simp [hg, hx]
  have hmean : ∫ y in supercellOpen n 1, g y = θ i := by
    rw [hg, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, ← hθ i,
      phaseFraction, measureReal_def]
  have hφ : Integrable (Ω.indicator ψ) := hψ.integrable_indicator hΩ
  have hlim := (tendsto_integral_periodic_smul_mul hgm hgper hgB hφ).comp hj
  rw [hmean, integral_indicator hΩ] at hlim
  have e2 : (∫ x in Ω, (fun _ => θ) x i * ψ x) = θ i * ∫ x in Ω, ψ x := integral_const_mul _ _
  rw [e2]
  refine hlim.congr fun k => ?_
  simp only [Function.comp]
  have hEk : MeasurableSet ((fun x : Vec n => η ((j k : ℝ) • x)) ⁻¹' {i}) :=
    (hη.comp (measurable_const_smul _)) (measurableSet_singleton i)
  rw [← integral_indicator (hΩ.inter hEk)]
  congr 1
  funext x
  by_cases h1 : x ∈ Ω <;> by_cases h2 : η ((j k : ℝ) • x) = i <;>
    simp [hg, h1, h2, Set.indicator]

end GClosure.Registry
