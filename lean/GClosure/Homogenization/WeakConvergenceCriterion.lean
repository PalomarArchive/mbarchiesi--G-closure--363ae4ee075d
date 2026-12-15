module

public import GClosure.Homogenization.WeakSobolevComparison
public import GClosure.Homogenization.InteriorStrongConvergence

@[expose] public section

/-!
# A weak convergence criterion in `Lᵖ` and in `W^{1,p}`

* Section 1: `Lᵖ`–`L^q` duality on a finite measure space for `1 < p < ∞`: the Radon–Nikodym
  density `w` of a functional `ℓ ∈ (Lᵖ)^*` (from `WeakSobolevComparison.lean`) lies in `L^q` and
  represents `ℓ` on all of `Lᵖ`.
* Section 2: a weak convergence criterion: `Lᵖ`-bounded sequences converging against a
  `L^q`-dense family of test functions converge weakly; a Hahn–Banach density criterion.
* Section 3: Sobolev maps on the unit cube whose values converge strongly in `Lᵖ` and whose
  gradients are bounded in `Lᵖ` converge weakly (`weaklyConverges_of_tendsto_value_of_bounded_grad`).
-/

open MeasureTheory Set Filter Topology
open GClosure.Foundations GClosure.Compactness
open scoped ENNReal NNReal Topology

namespace GClosure.Homogenization.Variational

/-! ## 1. `Lᵖ`–`L^q` duality on a finite measure space -/

section Duality

variable {α : Type*} [MeasurableSpace α]

/-- Hölder's inequality in the form `|∫ f h| ≤ ‖f‖_p ‖h‖_q` (with real exponents). -/
lemma abs_integral_mul_le_of_holderConjugate (μ : Measure α) {p q : ℝ}
    (hpq : p.HolderConjugate q) {f h : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hh : MemLp h (ENNReal.ofReal q) μ) :
    |∫ x, f x * h x ∂μ| ≤ (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |h x| ^ q ∂μ) ^ (1 / q) := by
  calc |∫ x, f x * h x ∂μ| ≤ ∫ x, |f x * h x| ∂μ := abs_integral_le_integral_abs
    _ = ∫ x, |f x| * |h x| ∂μ := by simp_rw [abs_mul]
    _ ≤ _ := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Eventually.of_forall fun x => abs_nonneg (f x))
        (Eventually.of_forall fun x => abs_nonneg (h x)) hf.abs hh.abs

/-- Elementary inequality: if `0 ≤ I ≤ L · I^{1/p}` then `I ≤ L^q` (`p, q` conjugate). -/
lemma le_rpow_of_le_mul_rpow_inv {I L P q : ℝ} (hpq : P.HolderConjugate q) (hI : 0 ≤ I)
    (hL : 0 ≤ L) (h : I ≤ L * I ^ P⁻¹) : I ≤ L ^ q := by
  rcases hI.eq_or_lt with rfl | hIpos
  · exact Real.rpow_nonneg hL q
  have hsplit : I = I ^ q⁻¹ * I ^ P⁻¹ := by
    rw [← Real.rpow_add hIpos, add_comm, hpq.inv_add_inv_eq_one, Real.rpow_one]
  have h1 : I ^ q⁻¹ ≤ L := by
    have hpos : 0 < I ^ P⁻¹ := Real.rpow_pos_of_pos hIpos _
    have h' : I ^ q⁻¹ * I ^ P⁻¹ ≤ L * I ^ P⁻¹ := by
      calc I ^ q⁻¹ * I ^ P⁻¹ = I := hsplit.symm
        _ ≤ _ := h
    exact le_of_mul_le_mul_right h' hpos
  calc I = (I ^ q⁻¹) ^ q := (Real.rpow_inv_rpow hI hpq.symm.ne_zero).symm
    _ ≤ L ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hI _) h1 hpq.symm.nonneg

/-- `L^q` bound for the Radon–Nikodym density of a functional `ℓ ∈ (Lᵖ(μ))^*`:
`w := (signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ` belongs to `L^q(μ)`, `q` the conjugate
exponent of `p`. -/
theorem memLp_rnDeriv_signedMeasureOfLpDual (μ : Measure α) [IsFiniteMeasure μ] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {q : ℝ} (hpq : p.toReal.HolderConjugate q)
    (ℓ : StrongDual ℝ (Lp ℝ p μ)) :
    MemLp ((signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ) (ENNReal.ofReal q) μ := by
  set w := (signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ with hw_def
  set P := p.toReal with hP_def
  have hw_meas : Measurable w := SignedMeasure.measurable_rnDeriv _ μ
  have hq1 : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := hpq.symm.pos
  have hP0 : 0 < P := hpq.pos
  have hp0 : p ≠ 0 := by
    intro h; rw [hP_def, h] at hP0; simp at hP0
  -- truncations
  let m : ℕ → α → ℝ := fun N x => min |w x| N
  have hm_meas : ∀ N, Measurable (m N) := fun N => (continuous_abs.measurable.comp hw_meas).min measurable_const
  have hm_nn : ∀ N x, 0 ≤ m N x := fun N x => le_min (abs_nonneg _) (Nat.cast_nonneg N)
  have hm_le : ∀ N x, m N x ≤ N := fun N x => min_le_right _ _
  have hm_le_abs : ∀ N x, m N x ≤ |w x| := fun N x => min_le_left _ _
  let g : ℕ → α → ℝ := fun N x => if 0 ≤ w x then m N x ^ (q - 1) else -(m N x ^ (q - 1))
  have hg_meas : ∀ N, Measurable (g N) := fun N =>
    Measurable.ite (measurableSet_le measurable_const hw_meas)
      ((hm_meas N).pow_const _) ((hm_meas N).pow_const _).neg
  have hg_abs : ∀ N x, |g N x| = m N x ^ (q - 1) := by
    intro N x
    have h0 : 0 ≤ m N x ^ (q - 1) := Real.rpow_nonneg (hm_nn N x) _
    simp only [g]
    split_ifs
    · exact abs_of_nonneg h0
    · rw [abs_neg]; exact abs_of_nonneg h0
  have hg_bdd : ∀ N x, |g N x| ≤ (N : ℝ) ^ (q - 1) := by
    intro N x
    rw [hg_abs]
    exact Real.rpow_le_rpow (hm_nn N x) (hm_le N x) (by linarith)
  have hg_lp : ∀ N, MemLp (g N) p μ := fun N =>
    MemLp.of_bound (hg_meas N).aestronglyMeasurable ((N : ℝ) ^ (q - 1))
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg_bdd N x)
  have hgw : ∀ N x, m N x ^ q ≤ g N x * w x := by
    intro N x
    have hsplit : m N x ^ q = m N x ^ (q - 1) * m N x := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add' (hm_nn N x) (by linarith), Real.rpow_one]
    have hprod : g N x * w x = m N x ^ (q - 1) * |w x| := by
      simp only [g]
      split_ifs with hw0
      · rw [abs_of_nonneg hw0]
      · rw [abs_of_neg (not_le.mp hw0)]; ring
    rw [hsplit, hprod]
    exact mul_le_mul_of_nonneg_left (hm_le_abs N x) (Real.rpow_nonneg (hm_nn N x) _)
  have hgP : ∀ N x, |g N x| ^ P = m N x ^ q := by
    intro N x
    rw [hg_abs, ← Real.rpow_mul (hm_nn N x), hpq.symm.sub_one_mul_conj]
  have hmq_int : ∀ N, Integrable (fun x => m N x ^ q) μ := fun N =>
    Integrable.of_bound ((hm_meas N).pow_const q).aestronglyMeasurable ((N : ℝ) ^ q)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hm_nn N x) _)]
        exact Real.rpow_le_rpow (hm_nn N x) (hm_le N x) hq0.le)
  -- the key estimate
  have hI : ∀ N, ∫ x, m N x ^ q ∂μ ≤ ‖ℓ‖ ^ q := by
    intro N
    set I := ∫ x, m N x ^ q ∂μ
    have hI0 : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (hm_nn N x) _
    have hrep := apply_toLp_eq_integral_rnDeriv_of_bdd μ hp_top ℓ (hg_meas N) (hg_bdd N) (hg_lp N)
    have hnorm : ‖(hg_lp N).toLp (g N)‖ = I ^ P⁻¹ := by
      rw [Lp.norm_toLp, (hg_lp N).eLpNorm_eq_integral_rpow_norm hp0 hp_top,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)]
      congr 2
      funext x
      rw [Real.norm_eq_abs, hgP]
    have hgw_int : Integrable (fun x => g N x * w x) μ :=
      integrable_mul_of_bdd (hg_meas N) (hg_bdd N) (SignedMeasure.integrable_rnDeriv _ μ)
    refine le_rpow_of_le_mul_rpow_inv hpq hI0 (norm_nonneg ℓ) ?_
    calc I ≤ ∫ x, g N x * w x ∂μ := integral_mono (hmq_int N) hgw_int (hgw N)
      _ = ℓ ((hg_lp N).toLp (g N)) := hrep.symm
      _ ≤ ‖ℓ ((hg_lp N).toLp (g N))‖ := Real.le_norm_self _
      _ ≤ ‖ℓ‖ * ‖(hg_lp N).toLp (g N)‖ := ℓ.le_opNorm _
      _ = ‖ℓ‖ * I ^ P⁻¹ := by rw [hnorm]
  -- monotone convergence
  have hlin : ∀ N, ∫⁻ x, ENNReal.ofReal (m N x ^ q) ∂μ ≤ ENNReal.ofReal (‖ℓ‖ ^ q) := by
    intro N
    rw [← ofReal_integral_eq_lintegral_ofReal (hmq_int N)
      (Eventually.of_forall fun x => Real.rpow_nonneg (hm_nn N x) _)]
    exact ENNReal.ofReal_le_ofReal (hI N)
  have hmono := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (f := fun N x => ENNReal.ofReal (m N x ^ q)) (F := fun x => ENNReal.ofReal (|w x| ^ q))
    (fun N => (((hm_meas N).pow_const q).ennreal_ofReal).aemeasurable)
    (Eventually.of_forall fun x => fun N₁ N₂ hN => by
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hm_nn N₁ x) ?_ hq0.le)
      exact min_le_min le_rfl (Nat.cast_le.mpr hN))
    (Eventually.of_forall fun x => by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |w x|
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
      have : m N x = |w x| :=
        min_eq_left (le_trans hN₀.le (Nat.cast_le.mpr hN))
      simp only [this])
  have hfin : ∫⁻ x, ENNReal.ofReal (|w x| ^ q) ∂μ ≤ ENNReal.ofReal (‖ℓ‖ ^ q) :=
    le_of_tendsto' hmono hlin
  have hint : Integrable (fun x => ‖w x‖ ^ (ENNReal.ofReal q).toReal) μ := by
    rw [ENNReal.toReal_ofReal hq0.le]
    refine ⟨(hw_meas.norm.pow_const q).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
    simp_rw [Real.norm_eq_abs]
    exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top
  exact (integrable_norm_rpow_iff hw_meas.aestronglyMeasurable
    (by simpa using hq0) ENNReal.ofReal_ne_top).mp hint

/-- **Full Radon–Nikodym representation** of a functional `ℓ ∈ (Lᵖ(μ))^*`, `1 < p < ∞`, on a
finite measure space: `ℓ f = ∫ f w dμ` for every `f ∈ Lᵖ(μ)`, with
`w = (signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ ∈ L^q(μ)`. -/
theorem apply_toLp_eq_integral_rnDeriv (μ : Measure α) [IsFiniteMeasure μ] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {q : ℝ} (hpq : p.toReal.HolderConjugate q)
    (ℓ : StrongDual ℝ (Lp ℝ p μ)) {f : α → ℝ} (hf : MemLp f p μ) :
    ℓ (hf.toLp f) = ∫ x, f x * (signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ x ∂μ := by
  set w := (signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ with hw_def
  have hwq : MemLp w (ENNReal.ofReal q) μ := memLp_rnDeriv_signedMeasureOfLpDual μ hp_top hpq ℓ
  have : ENNReal.HolderConjugate p (ENNReal.ofReal q) := by
    have := hpq.ennrealOfReal
    rwa [ENNReal.ofReal_toReal hp_top] at this
  -- reduce to a measurable representative
  set f' := hf.aestronglyMeasurable.mk f with hf'_def
  have hff' : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf' : MemLp f' p μ := hf.ae_eq hff'
  have e1 : hf.toLp f = hf'.toLp f' := MemLp.toLp_congr _ _ hff'
  have e2 : ∫ x, f x * w x ∂μ = ∫ x, f' x * w x ∂μ :=
    integral_congr_ae (hff'.mul (EventuallyEq.refl _ w))
  rw [e1, e2]
  let approx : ℕ → SimpleFunc α ℝ :=
    SimpleFunc.approxOn f' hf'_meas Set.univ 0 (Set.mem_univ 0)
  have h_approx_lp : ∀ n, MemLp (approx n) p μ :=
    fun n => SimpleFunc.memLp_approxOn hf'_meas hf' (Set.mem_univ 0) MemLp.zero n
  have h_tendsto_lp : Tendsto (fun n => (h_approx_lp n).toLp (approx n)) atTop
      (𝓝 (hf'.toLp f')) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    refine SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'_meas (Set.mem_univ 0) hp_top ?_ ?_
    · filter_upwards with x using subset_closure (Set.mem_univ _)
    · simpa using hf'.eLpNorm_lt_top
  have h_lhs : Tendsto (fun n => ℓ ((h_approx_lp n).toLp (approx n))) atTop
      (𝓝 (ℓ (hf'.toLp f'))) :=
    (ℓ.continuous.tendsto (hf'.toLp f')).comp h_tendsto_lp
  have hdom : Integrable (fun x => 2 * (‖f' x‖ * ‖w x‖)) μ :=
    (hf'.norm.integrable_mul hwq.norm).const_mul 2
  have h_rhs : Tendsto (fun n => ∫ x, approx n x * w x ∂μ) atTop (𝓝 (∫ x, f' x * w x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * (‖f' x‖ * ‖w x‖)) ?_ hdom ?_ ?_
    · exact fun n => ((approx n).measurable.aestronglyMeasurable).mul hwq.aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [norm_mul]
      have h1 := SimpleFunc.norm_approxOn_zero_le hf'_meas (Set.mem_univ (0 : ℝ)) x n
      have h2 : ‖approx n x‖ * ‖w x‖ ≤ (‖f' x‖ + ‖f' x‖) * ‖w x‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      linarith
    · filter_upwards with x
      have hpt : Tendsto (fun n => approx n x) atTop (𝓝 (f' x)) :=
        SimpleFunc.tendsto_approxOn hf'_meas (Set.mem_univ 0) (by simp)
      exact hpt.mul tendsto_const_nhds
  have h_eq : (fun n => ℓ ((h_approx_lp n).toLp (approx n))) =
      fun n => ∫ x, approx n x * w x ∂μ := by
    funext n
    exact apply_toLp_simpleFunc_eq_integral_rnDeriv μ hp_top ℓ (approx n) (h_approx_lp n)
  rw [h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

end Duality

/-! ## 2. Weak convergence criterion and a Hahn–Banach density criterion -/

section Criterion

variable {α : Type*} [MeasurableSpace α]

/-- **Weak convergence criterion in `Lᵖ(μ)`**, `1 < p < ∞`, `μ` finite, `q` the conjugate
exponent: a sequence `g k` with uniformly bounded `∫ |g k|^p`, converging against every test
function of a family `D ⊆ L^q(μ)` which is dense in `L^q(μ)` (in the sense
`∫ |w - ψ|^q ≤ ε`), converges weakly in `Lᵖ(μ)`. -/
theorem tendsto_weakSpace_Lp_of_bounded_of_forall_tendsto_integral_mul (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {q : ℝ}
    (hpq : p.toReal.HolderConjugate q)
    {g : ℕ → α → ℝ} {g₀ : α → ℝ} (hg : ∀ k, MemLp (g k) p μ) (hg₀ : MemLp g₀ p μ)
    {C : ℝ} (hbdd : ∀ k, ∫ x, |g k x| ^ p.toReal ∂μ ≤ C)
    (D : Set (α → ℝ)) (hD_mem : ∀ ψ ∈ D, MemLp ψ (ENNReal.ofReal q) μ)
    (hD_dense : ∀ w : α → ℝ, MemLp w (ENNReal.ofReal q) μ → ∀ ε > 0,
      ∃ ψ ∈ D, ∫ x, |w x - ψ x| ^ q ∂μ ≤ ε)
    (hconv : ∀ ψ ∈ D,
      Tendsto (fun k => ∫ x, g k x * ψ x ∂μ) atTop (𝓝 (∫ x, g₀ x * ψ x ∂μ))) :
    Tendsto (fun k => toWeakSpace ℝ (Lp ℝ p μ) ((hg k).toLp (g k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) (hg₀.toLp g₀))) := by
  rw [tendsto_toWeakSpace_iff]
  intro ℓ
  set w := (signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ with hw_def
  have hwq : MemLp w (ENNReal.ofReal q) μ := memLp_rnDeriv_signedMeasureOfLpDual μ hp_top hpq ℓ
  have e1 : ∀ k, ℓ ((hg k).toLp (g k)) = ∫ x, g k x * w x ∂μ := fun k =>
    apply_toLp_eq_integral_rnDeriv μ hp_top hpq ℓ (hg k)
  have e0 : ℓ (hg₀.toLp g₀) = ∫ x, g₀ x * w x ∂μ :=
    apply_toLp_eq_integral_rnDeriv μ hp_top hpq ℓ hg₀
  simp_rw [e1, e0]
  have : ENNReal.HolderConjugate p (ENNReal.ofReal q) := by
    have := hpq.ennrealOfReal
    rwa [ENNReal.ofReal_toReal hp_top] at this
  set P := p.toReal with hP_def
  have hP0 : 0 < P := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpP : ENNReal.ofReal P = p := ENNReal.ofReal_toReal hp_top
  have hgP : ∀ k, MemLp (g k) (ENNReal.ofReal P) μ := fun k => by rw [hpP]; exact hg k
  have hg₀P : MemLp g₀ (ENNReal.ofReal P) μ := by rw [hpP]; exact hg₀
  set A := max C (∫ x, |g₀ x| ^ P ∂μ) with hA_def
  have hA0 : 0 ≤ A := le_max_of_le_right (integral_nonneg fun x => by positivity)
  set K := A ^ (1 / P) with hK_def
  have hK0 : 0 ≤ K := Real.rpow_nonneg hA0 _
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / (3 * (K + 1)) with hη_def
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨ψ, hψD, hψ⟩ := hD_dense w hwq (η ^ q) (Real.rpow_pos_of_pos hη q)
  have hψq := hD_mem ψ hψD
  have hdiff : MemLp (fun x => w x - ψ x) (ENNReal.ofReal q) μ := hwq.sub hψq
  have hsmall : (∫ x, |w x - ψ x| ^ q ∂μ) ^ (1 / q) ≤ η := by
    calc (∫ x, |w x - ψ x| ^ q ∂μ) ^ (1 / q) ≤ (η ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun x => by positivity) hψ (by positivity)
      _ = η := by rw [one_div, Real.rpow_rpow_inv hη.le hq0.ne']
  have hHol : ∀ f : α → ℝ, MemLp f (ENNReal.ofReal P) μ → ∫ x, |f x| ^ P ∂μ ≤ A →
      |∫ x, f x * (w x - ψ x) ∂μ| ≤ K * η := by
    intro f hf hfA
    calc |∫ x, f x * (w x - ψ x) ∂μ|
        ≤ (∫ x, |f x| ^ P ∂μ) ^ (1 / P) * (∫ x, |w x - ψ x| ^ q ∂μ) ^ (1 / q) :=
          abs_integral_mul_le_of_holderConjugate μ hpq hf hdiff
      _ ≤ K * η := mul_le_mul
          (Real.rpow_le_rpow (integral_nonneg fun x => by positivity) hfA (by positivity))
          hsmall (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _) hK0
  have hKη : K * η < ε / 3 := by
    have h1 : K * η = ε / 3 * (K / (K + 1)) := by
      rw [hη_def]; field_simp
    have h2 : K / (K + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [h1]
    exact mul_lt_of_lt_one_right (by positivity) h2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv ψ hψD) (ε / 3) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have hk1 := hHol (g k) (hgP k) ((hbdd k).trans (le_max_left _ _))
  have hk0 := hHol g₀ hg₀P (le_max_right _ _)
  have hkN := hN k hk
  rw [Real.dist_eq] at hkN ⊢
  have hint_kw : Integrable (fun x => g k x * w x) μ := (hg k).integrable_mul hwq
  have hint_kψ : Integrable (fun x => g k x * ψ x) μ := (hg k).integrable_mul hψq
  have hint_0w : Integrable (fun x => g₀ x * w x) μ := hg₀.integrable_mul hwq
  have hint_0ψ : Integrable (fun x => g₀ x * ψ x) μ := hg₀.integrable_mul hψq
  have hs1 : ∫ x, g k x * (w x - ψ x) ∂μ = (∫ x, g k x * w x ∂μ) - ∫ x, g k x * ψ x ∂μ := by
    rw [← integral_sub hint_kw hint_kψ]; simp_rw [mul_sub]
  have hs0 : ∫ x, g₀ x * (w x - ψ x) ∂μ = (∫ x, g₀ x * w x ∂μ) - ∫ x, g₀ x * ψ x ∂μ := by
    rw [← integral_sub hint_0w hint_0ψ]; simp_rw [mul_sub]
  rw [hs1] at hk1
  rw [hs0] at hk0
  calc |(∫ x, g k x * w x ∂μ) - ∫ x, g₀ x * w x ∂μ|
      = |((∫ x, g k x * w x ∂μ) - ∫ x, g k x * ψ x ∂μ) +
          ((∫ x, g k x * ψ x ∂μ) - ∫ x, g₀ x * ψ x ∂μ) -
          ((∫ x, g₀ x * w x ∂μ) - ∫ x, g₀ x * ψ x ∂μ)| := by ring_nf
    _ ≤ |(∫ x, g k x * w x ∂μ) - ∫ x, g k x * ψ x ∂μ| +
          |(∫ x, g k x * ψ x ∂μ) - ∫ x, g₀ x * ψ x ∂μ| +
          |(∫ x, g₀ x * w x ∂μ) - ∫ x, g₀ x * ψ x ∂μ| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Hahn–Banach density criterion in `L^q(μ)`**, `1 < q < ∞`, `μ` finite: a linear space `D` of
bounded measurable functions whose annihilator among integrable functions is trivial
(`∫ ψ h = 0` for all `ψ ∈ D` forces `h = 0` a.e.) is dense in `L^q(μ)`. -/
theorem exists_mem_integral_abs_sub_rpow_le_of_annihilator (μ : Measure α) [IsFiniteMeasure μ]
    {q : ℝ} (hq : 1 < q) (D : Set (α → ℝ))
    (hD_meas : ∀ ψ ∈ D, Measurable ψ) (hD_bdd : ∀ ψ ∈ D, ∃ B, ∀ x, |ψ x| ≤ B)
    (hD_zero : (0 : α → ℝ) ∈ D) (hD_add : ∀ ψ ∈ D, ∀ φ ∈ D, ψ + φ ∈ D)
    (hD_smul : ∀ c : ℝ, ∀ ψ ∈ D, c • ψ ∈ D)
    (hD_ann : ∀ h : α → ℝ, Integrable h μ → (∀ ψ ∈ D, ∫ x, ψ x * h x ∂μ = 0) → h =ᵐ[μ] 0)
    {w : α → ℝ} (hw : MemLp w (ENNReal.ofReal q) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ D, ∫ x, |w x - ψ x| ^ q ∂μ ≤ ε := by
  set Q := ENNReal.ofReal q with hQ_def
  have hQ1 : 1 < Q := ENNReal.one_lt_ofReal.mpr hq
  have : Fact (1 ≤ Q) := ⟨hQ1.le⟩
  have hQ_top : Q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hQ0 : Q ≠ 0 := ne_of_gt (zero_lt_one.trans hQ1)
  have hQr : Q.toReal = q := ENNReal.toReal_ofReal (by linarith)
  have hQconj : Q.toReal.HolderConjugate (Real.conjExponent q) := by
    rw [hQr]; exact Real.HolderConjugate.conjExponent hq
  have hD_lp : ∀ ψ ∈ D, MemLp ψ Q μ := fun ψ hψ => by
    obtain ⟨B, hB⟩ := hD_bdd ψ hψ
    exact MemLp.of_bound (hD_meas ψ hψ).aestronglyMeasurable B
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  let S : Submodule ℝ (Lp ℝ Q μ) :=
    { carrier := {F | ∃ ψ ∈ D, (F : α → ℝ) =ᵐ[μ] ψ}
      add_mem' := by
        rintro F G ⟨ψ, hψ, hF⟩ ⟨φ, hφ, hG⟩
        exact ⟨ψ + φ, hD_add ψ hψ φ hφ, (Lp.coeFn_add F G).trans (hF.add hG)⟩
      zero_mem' := ⟨0, hD_zero, Lp.coeFn_zero ℝ Q μ⟩
      smul_mem' := by
        rintro c F ⟨ψ, hψ, hF⟩
        exact ⟨c • ψ, hD_smul c ψ hψ, (Lp.coeFn_smul c F).trans (hF.const_smul c)⟩ }
  have hmem : hw.toLp w ∈ closure (S : Set (Lp ℝ Q μ)) := by
    by_contra hnot
    obtain ⟨f, u, hfu, hux⟩ :=
      geometric_hahn_banach_closed_point S.convex.closure isClosed_closure hnot
    have hS0 : ∀ F ∈ S, f F = 0 := by
      intro F hF
      by_contra hne
      have hcF : ((u + 1) / f F) • F ∈ S := S.smul_mem _ hF
      have h1 := hfu _ (subset_closure hcF)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
      linarith
    have hu0 : 0 < u := by
      have h1 := hfu 0 (subset_closure S.zero_mem)
      simpa using h1
    set h := (signedMeasureOfLpDual μ hQ_top f).rnDeriv μ with hh_def
    have hh_int : Integrable h μ := SignedMeasure.integrable_rnDeriv _ μ
    have hh0 : h =ᵐ[μ] 0 := hD_ann h hh_int (fun ψ hψ => by
      obtain ⟨B, hB⟩ := hD_bdd ψ hψ
      rw [← apply_toLp_eq_integral_rnDeriv_of_bdd μ hQ_top f (hD_meas ψ hψ) hB (hD_lp ψ hψ)]
      exact hS0 _ ⟨ψ, hψ, MemLp.coeFn_toLp _⟩)
    have hfx : f (hw.toLp w) = 0 := by
      rw [apply_toLp_eq_integral_rnDeriv μ hQ_top hQconj f hw]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hh0] with x hx
      simp [hh_def] at hx ⊢
      simp [hx]
    linarith
  obtain ⟨F, ⟨ψ, hψD, hFψ⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp hmem (ε ^ q⁻¹) (Real.rpow_pos_of_pos hε _)
  refine ⟨ψ, hψD, ?_⟩
  rw [Lp.dist_def] at hdist
  have he : eLpNorm (⇑(hw.toLp w) - ⇑F) Q μ = eLpNorm (w - ψ) Q μ :=
    eLpNorm_congr_ae ((hw.coeFn_toLp).sub hFψ)
  rw [he, (hw.sub (hD_lp ψ hψD)).eLpNorm_eq_integral_rpow_norm hQ0 hQ_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _),
    hQr] at hdist
  have h2 := (Real.rpow_lt_rpow_iff (integral_nonneg fun x => by positivity) hε.le
    (inv_pos.mpr (by linarith))).mp hdist
  simpa [Real.norm_eq_abs] using h2.le

end Criterion

/-! ## 3. Weak convergence of Sobolev maps on the unit cube -/

section Sobolev

/-- Strong `Lᵖ` convergence, expressed through `∫ |f k - f₀|^p → 0`, implies weak convergence. -/
lemma tendsto_weakSpace_Lp_of_tendsto_integral_abs_sub_rpow {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ k, MemLp (f k) p μ) (hf₀ : MemLp f₀ p μ)
    (h : Tendsto (fun k => ∫ x, |f k x - f₀ x| ^ p.toReal ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => toWeakSpace ℝ (Lp ℝ p μ) ((hf k).toLp (f k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) (hf₀.toLp f₀))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hstrong : Tendsto (fun k => (hf k).toLp (f k)) atTop (𝓝 (hf₀.toLp f₀)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have e : ∀ k, eLpNorm (f k - f₀) p μ =
        ENNReal.ofReal ((∫ x, |f k x - f₀ x| ^ p.toReal ∂μ) ^ p.toReal⁻¹) := fun k => by
      rw [((hf k).sub hf₀).eLpNorm_eq_integral_rpow_norm hp0 hp_top]
      simp [Real.norm_eq_abs]
    simp_rw [e]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h2 := h.rpow_const (p := p.toReal⁻¹) (Or.inr (inv_nonneg.mpr hP0.le))
    rwa [Real.zero_rpow (inv_ne_zero hP0.ne')] at h2
  rw [tendsto_toWeakSpace_iff]
  intro ℓ
  exact (ℓ.continuous.tendsto _).comp hstrong

/-- Smooth test functions compactly supported in the open unit cube. -/
def cubeTestFunctions (n : ℕ) : Set (Vec n → ℝ) :=
  {ψ | ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ cube n 1}

/-- The smooth test functions compactly supported in the open unit cube have trivial annihilator
among integrable functions on the cube. -/
lemma ae_eq_zero_of_forall_cubeTestFunctions {n : ℕ} {h : Vec n → ℝ}
    (hh : Integrable h (volume.restrict (cube n 1)))
    (H : ∀ ψ ∈ cubeTestFunctions n, ∫ x in cube n 1, ψ x * h x = 0) :
    h =ᵐ[volume.restrict (cube n 1)] 0 := by
  have hU : IsOpen (cube n 1) := isOpen_supercellOpen n 1
  have hmeas : MeasurableSet (cube n 1) := measurableSet_supercellOpen n 1
  have key := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := h)
    (show IntegrableOn h (cube n 1) volume from hh).locallyIntegrableOn
    (fun ψ hψ hψc hsub => by
      have e : ∫ x in cube n 1, ψ x * h x = ∫ x, ψ x * h x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hsub h')), zero_mul])
      simp only [smul_eq_mul]
      rw [← e]
      exact H ψ ⟨hψ, hψc, hsub⟩)
  rw [Filter.EventuallyEq, ae_restrict_iff' hmeas]
  filter_upwards [key] with x hx hxU using hx hxU

/-- Density of smooth test functions compactly supported in the open unit cube in
`L^q(cube)`, `1 < q < ∞`. -/
theorem exists_cubeTestFunction_integral_abs_sub_rpow_le {n : ℕ} {q : ℝ} (hq : 1 < q)
    {w : Vec n → ℝ} (hw : MemLp w (ENNReal.ofReal q) (volume.restrict (cube n 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ cubeTestFunctions n, ∫ x in cube n 1, |w x - ψ x| ^ q ≤ ε := by
  have : IsFiniteMeasure (volume.restrict (cube n 1)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
  refine exists_mem_integral_abs_sub_rpow_le_of_annihilator _ hq (cubeTestFunctions n)
    (fun ψ hψ => hψ.1.continuous.measurable) (fun ψ hψ => ?_) ?_ ?_ ?_
    (fun h hh H => ae_eq_zero_of_forall_cubeTestFunctions hh H) hw hε
  · obtain ⟨B, hB⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
    exact ⟨B, fun x => by simpa [Real.norm_eq_abs] using hB x⟩
  · refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp [tsupport_zero]
  · intro ψ hψ φ hφ
    exact ⟨hψ.1.add hφ.1, hψ.2.1.add hφ.2.1,
      (tsupport_add ψ φ).trans (union_subset hψ.2.2 hφ.2.2)⟩
  · intro c ψ hψ
    exact ⟨hψ.1.const_smul c, hψ.2.1.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) ψ).trans hψ.2.2⟩

/-- **Weak `W^{1,p}` convergence from strong convergence of values and bounded gradients.**
Let `1 < p < ∞`. If Sobolev maps `v k` on the unit cube satisfy
`∫_Q |v k a - u a|^p → 0` for every component `a` and `∫_Q |∂_i (v k a)|^p ≤ C` uniformly, then
`v k → u` weakly (`WeaklyConverges v u`). -/
theorem weaklyConverges_of_tendsto_value_of_bounded_grad {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {v : ℕ → SobolevMap m n (cube n 1) p} {u : SobolevMap m n (cube n 1) p}
    (hval : ∀ a, Tendsto (fun k => ∫ x in cube n 1, |(v k a).toFun x - (u a).toFun x| ^ p.toReal)
      atTop (𝓝 0))
    {C : ℝ} (hgrad : ∀ k a i, ∫ x in cube n 1, |(v k a).grad x i| ^ p.toReal ≤ C) :
    WeaklyConverges v u := by
  have : IsFiniteMeasure (volume.restrict (cube n 1)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
  have hP1 : 1 < p.toReal := by
    have h1 := ENNReal.toReal_strict_mono hp_top hp
    simpa using h1
  have hpq : p.toReal.HolderConjugate (Real.conjExponent p.toReal) :=
    Real.HolderConjugate.conjExponent hP1
  have hq1 : 1 < Real.conjExponent p.toReal := hpq.symm.lt
  have hpP : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  have : ENNReal.HolderConjugate p (ENNReal.ofReal (Real.conjExponent p.toReal)) := by
    have h1 := hpq.ennrealOfReal
    rwa [hpP] at h1
  refine weaklyConverges_of_forall_component (fun a => ?_) (fun a i => ?_)
  · exact tendsto_weakSpace_Lp_of_tendsto_integral_abs_sub_rpow _ hp_top _ _ (hval a)
  refine tendsto_weakSpace_Lp_of_bounded_of_forall_tendsto_integral_mul _ hp_top hpq
    (fun k => (v k a).gradMemLp i) ((u a).gradMemLp i) (fun k => hgrad k a i)
    (cubeTestFunctions n) (fun ψ hψ => hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1)
    (fun w hw ε hε => exists_cubeTestFunction_integral_abs_sub_rpow_le hq1 hw hε) ?_
  intro ψ hψ
  have hdψ_cont : Continuous (fun x => (fderiv ℝ ψ x) (basisVec i)) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ_c : HasCompactSupport (fun x => (fderiv ℝ ψ x) (basisVec i)) :=
    hψ.2.1.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have hdψ_q : MemLp (fun x => (fderiv ℝ ψ x) (basisVec i))
      (ENNReal.ofReal (Real.conjExponent p.toReal)) (volume.restrict (cube n 1)) :=
    hdψ_cont.memLp_of_hasCompactSupport hdψ_c
  have hk : ∀ k, ∫ x in cube n 1, (v k a).grad x i * ψ x =
      -∫ x in cube n 1, (v k a).toFun x * (fderiv ℝ ψ x) (basisVec i) := fun k => by
    have h1 := (v k a).hasWeakGradient i ψ hψ.1 hψ.2.1 hψ.2.2
    simp only at h1
    rw [h1, neg_neg]
  have hu : ∫ x in cube n 1, (u a).grad x i * ψ x =
      -∫ x in cube n 1, (u a).toFun x * (fderiv ℝ ψ x) (basisVec i) := by
    have h1 := (u a).hasWeakGradient i ψ hψ.1 hψ.2.1 hψ.2.2
    simp only at h1
    rw [h1, neg_neg]
  rw [hu]
  refine Tendsto.congr (fun k => (hk k).symm) (Tendsto.neg ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ k,
      ‖(∫ x in cube n 1, (v k a).toFun x * (fderiv ℝ ψ x) (basisVec i)) -
        ∫ x in cube n 1, (u a).toFun x * (fderiv ℝ ψ x) (basisVec i)‖ ≤
      (∫ x in cube n 1, |(v k a).toFun x - (u a).toFun x| ^ p.toReal) ^ (1 / p.toReal) *
        (∫ x in cube n 1, |(fderiv ℝ ψ x) (basisVec i)| ^ Real.conjExponent p.toReal) ^
          (1 / Real.conjExponent p.toReal) := by
    intro k
    have hvP : MemLp (v k a).toFun (ENNReal.ofReal p.toReal) (volume.restrict (cube n 1)) := by
      rw [hpP]; exact (v k a).memLp
    have huP : MemLp (u a).toFun (ENNReal.ofReal p.toReal) (volume.restrict (cube n 1)) := by
      rw [hpP]; exact (u a).memLp
    have i1 : Integrable (fun x => (v k a).toFun x * (fderiv ℝ ψ x) (basisVec i))
        (volume.restrict (cube n 1)) := (v k a).memLp.integrable_mul hdψ_q
    have i2 : Integrable (fun x => (u a).toFun x * (fderiv ℝ ψ x) (basisVec i))
        (volume.restrict (cube n 1)) := (u a).memLp.integrable_mul hdψ_q
    rw [Real.norm_eq_abs, ← integral_sub i1 i2]
    simp_rw [← sub_mul]
    exact abs_integral_mul_le_of_holderConjugate _ hpq (hvP.sub huP) hdψ_q
  refine squeeze_zero (fun k => norm_nonneg _) hbound ?_
  have h2 := ((hval a).rpow_const (p := 1 / p.toReal) (Or.inr (by positivity))).mul_const
    ((∫ x in cube n 1, |(fderiv ℝ ψ x) (basisVec i)| ^ Real.conjExponent p.toReal) ^
      (1 / Real.conjExponent p.toReal))
  rwa [Real.zero_rpow (by positivity), zero_mul] at h2

end Sobolev

end GClosure.Homogenization.Variational
