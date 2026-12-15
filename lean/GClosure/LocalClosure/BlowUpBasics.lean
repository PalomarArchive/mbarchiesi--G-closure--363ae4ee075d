module

public import GClosure.LocalClosure.GammaBasics
public import GClosure.LocalClosure.PeriodicWeakStar
public import GClosure.LocalClosure.DomainIndependence
public import Mathlib.MeasureTheory.Covering.DensityTheorem

@[expose] public section

/-!
# Affine pullbacks and differentiation on shrinking cubes

These facts apply both to the density in the freezing lemma and to the
phase fractions in the proof of Theorem 1.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 1. Pull-backs along affine maps -/

section Pull

variable {n : ℕ}

/-- An almost-everywhere statement on `Ω` pulls back along an affine map sending `A` into `Ω`. -/
theorem ae_comp_affMap {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A Ω : Set (Vec n)}
    (hsub : affMap ρ a '' A ⊆ Ω) {P : Vec n → Prop} (h : ∀ᵐ x ∂volume.restrict Ω, P x) :
    ∀ᵐ y ∂volume.restrict A, P (affMap ρ a y) := by
  have h1 : ∀ᵐ x ∂volume.restrict (affMap ρ a '' A), P x :=
    ae_restrict_of_ae_restrict_of_subset hsub h
  have h2 : ∀ᵐ x ∂(volume.restrict A).map (affMap ρ a), P x := by
    rw [map_affMap_volume_restrict hρ]
    show ∀ᶠ x in ae (ENNReal.ofReal ((ρ ^ n)⁻¹) • volume.restrict (affMap ρ a '' A)), P x
    rw [Measure.ae_ennreal_smul_measure_eq (ofReal_inv_pow_ne_zero hρ)]
    exact h1
  exact (measurableEmbedding_affMap hρ.ne' a).ae_map_iff.1 h2

/-- Almost-everywhere measurability on `Ω` pulls back along an affine map sending `A` into
`Ω`. -/
theorem aemeasurable_comp_affMap {β : Type*} [MeasurableSpace β] {ρ : ℝ} (hρ : 0 < ρ)
    (a : Vec n) {A Ω : Set (Vec n)} (hsub : affMap ρ a '' A ⊆ Ω) {g : Vec n → β}
    (hg : AEMeasurable g (volume.restrict Ω)) :
    AEMeasurable (fun y => g (affMap ρ a y)) (volume.restrict A) := by
  have h1 : AEMeasurable g ((volume.restrict A).map (affMap ρ a)) := by
    rw [map_affMap_volume_restrict hρ]
    exact (hg.mono_measure (Measure.restrict_mono hsub le_rfl)).smul_measure _
  exact h1.comp_aemeasurable (measurable_affMap ρ a).aemeasurable

/-- `𝓕(α, p, Ω)` is stable under composition with an affine map sending `A` into `Ω`. -/
theorem InGrowthClassOn.comp_affMap {m : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (a : Vec n) {A Ω : Set (Vec n)} (hsub : affMap ρ a '' A ⊆ Ω) {f : Vec n → Mat m n → ℝ}
    (h : InGrowthClassOn p α₁ α₂ α₃ Ω f) :
    InGrowthClassOn p α₁ α₂ α₃ A (fun y ξ => f (affMap ρ a y) ξ) :=
  ⟨fun ξ => aemeasurable_comp_affMap hρ a hsub (h.1 ξ), ae_comp_affMap hρ a hsub h.2⟩

/-- Weak-star convergence of the phases to a (variable) limit `θ` pulls back along an affine map
`φ` with `φ(Ω') ⊆ Ω`; the limit becomes `θ ∘ φ`. -/
theorem PhaseWeakStarConverges.pull_comp {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n)
    {Ω Ω' : Set (Vec n)} (hsub : affMap ρ a '' Ω' ⊆ Ω) (hΩ' : MeasurableSet Ω')
    {χ : ℕ → Vec n → Fin N} (hχ : ∀ k, Measurable (χ k)) {θ : Vec n → Fin N → ℝ}
    (h : PhaseWeakStarConverges Ω χ θ) :
    PhaseWeakStarConverges Ω' (fun k y => χ k (affMap ρ a y)) (fun y => θ (affMap ρ a y)) := by
  intro i ψ hψ
  set B := affMap ρ a '' Ω' with hBdef
  have hB : MeasurableSet B := (measurableEmbedding_affMap hρ.ne' a).measurableSet_image.2 hΩ'
  set ψt : Vec n → ℝ := fun x => ψ (ρ⁻¹ • (x - a)) with hψtdef
  have hψt : ∀ y, ψt (affMap ρ a y) = ψ y := fun y => by
    simp [ψt, affMap, smul_smul, hρ.ne']
  have hψtB : IntegrableOn ψt B := by
    rw [hBdef, ← integrableOn_comp_affMap_iff hρ]
    simpa only [hψt] using hψ
  have hint : IntegrableOn (B.indicator ψt) Ω := (hψtB.integrable_indicator hB).integrableOn
  have hmeas : ∀ k, MeasurableSet (χ k ⁻¹' {i}) := fun k =>
    hχ k (measurableSet_singleton i)
  have hmeas' : ∀ k, MeasurableSet ((fun y => χ k (affMap ρ a y)) ⁻¹' {i}) := fun k =>
    ((hχ k).comp (measurable_affMap ρ a)) (measurableSet_singleton i)
  have hkey : ∀ k, ∫ y in Ω' ∩ (fun y => χ k (affMap ρ a y)) ⁻¹' {i}, ψ y =
      (ρ ^ n)⁻¹ * ∫ x in Ω ∩ χ k ⁻¹' {i}, B.indicator ψt x := by
    intro k
    rw [← setIntegral_indicator (hmeas' k)]
    have hpt : ∀ y, ((fun y => χ k (affMap ρ a y)) ⁻¹' {i}).indicator ψ y =
        (χ k ⁻¹' {i}).indicator ψt (affMap ρ a y) := by
      intro y
      by_cases hy : χ k (affMap ρ a y) = i
      · rw [Set.indicator_of_mem (by exact hy), Set.indicator_of_mem (by exact hy), hψt]
      · rw [Set.indicator_of_notMem (by exact hy), Set.indicator_of_notMem (by exact hy)]
    have hset : Ω ∩ χ k ⁻¹' {i} ∩ B = B ∩ χ k ⁻¹' {i} := by
      ext x
      simp only [mem_inter_iff]
      constructor
      · rintro ⟨⟨_, hxi⟩, hxB⟩; exact ⟨hxB, hxi⟩
      · rintro ⟨hxB, hxi⟩; exact ⟨⟨hsub hxB, hxi⟩, hxB⟩
    simp only [hpt]
    rw [integral_comp_affMap hρ a Ω' (fun x => (χ k ⁻¹' {i}).indicator ψt x),
      setIntegral_indicator (hmeas k), setIntegral_indicator hB, hset]
  simp only [hkey]
  have hlim := (h i (B.indicator ψt) hint).const_mul ((ρ ^ n)⁻¹)
  convert hlim using 2
  have hind : (fun x => θ x i * B.indicator ψt x) = B.indicator (fun x => θ x i * ψt x) := by
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [hind, setIntegral_indicator hB, Set.inter_eq_right.2 hsub,
    ← integral_comp_affMap hρ a Ω' (fun x => θ x i * ψt x)]
  simp only [hψt]

end Pull

/-! ## 2. Lebesgue points along shrinking cubes -/

section Lebesgue

variable {n : ℕ}

/-- In the sup norm, the image of the unit cube under `y ↦ ρ • y + x₀` lies in the closed ball
of centre `x₀ + (ρ / 2) • 𝟙` and radius `ρ / 2` (the closed cube `x₀ + ρ • [0,1]ⁿ`). -/
theorem image_affMap_subset_closedBall {ρ : ℝ} (hρ : 0 < ρ) (x₀ : Vec n) :
    affMap ρ x₀ '' supercellOpen n 1 ⊆
      Metric.closedBall (x₀ + (ρ / 2) • (fun _ => (1 : ℝ))) (ρ / 2) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
  intro i
  have hzi : z i ∈ Ioo (0 : ℝ) 1 := hz i
  have h1 := mul_pos hρ hzi.1
  have h2 := mul_lt_mul_of_pos_left hzi.2 hρ
  simp only [affMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq, mul_one]
  rw [abs_le]
  constructor <;> linarith

/-- The base point `x₀` lies in the closed ball of `image_affMap_subset_closedBall`. -/
theorem mem_closedBall_shift {ρ : ℝ} (hρ : 0 < ρ) (x₀ : Vec n) :
    x₀ ∈ Metric.closedBall (x₀ + (ρ / 2) • (fun _ => (1 : ℝ))) (1 * (ρ / 2)) := by
  rw [Metric.mem_closedBall, one_mul, dist_pi_le_iff (by positivity)]
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq, mul_one]
  have : x₀ i - (x₀ i + ρ / 2) = -(ρ / 2) := by ring
  rw [this, abs_neg, abs_of_pos (by positivity)]

/-- Cap the finitely many large scales so that every rescaled cube lies in the domain. -/
theorem exists_scales_in_domain {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {x₀ : Vec n} (hx : x₀ ∈ Ω) {ρ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hlim : Tendsto ρ atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ ρ =ᶠ[atTop] r ∧
      ∀ k, affMap (r k) x₀ '' supercellOpen n 1 ⊆ Ω := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx
  let r (k : ℕ) := min (ρ k) (δ / 2)
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hr : ∀ k, 0 < r k := fun k => lt_min (hρ k) hhalf
  refine ⟨r, hr, ?_, ?_⟩
  · filter_upwards [hlim.eventually (gt_mem_nhds hhalf)] with k hk
    exact (min_eq_left hk.le).symm
  · rintro k _ ⟨y, hy, rfl⟩
    apply hball
    rw [Metric.mem_ball, affMap, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (hr k)]
    exact (mul_le_of_le_one_right (hr k).le (norm_le_one_of_mem_supercellOpen hy)).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hδ))

/-- Lebesgue differentiation along affine copies of the unit cube in the norm of the target. -/
theorem ae_tendsto_lintegral_cube_norm_sub {E : Type*} [NormedAddCommGroup E]
    {g : Vec n → E} (hg : LocallyIntegrable g volume) :
    ∀ᵐ x₀ ∂(volume : Measure (Vec n)), ∀ ρ : ℕ → ℝ,
      (∀ ℓ, 0 < ρ ℓ) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun ℓ => ∫⁻ y in supercellOpen n 1,
        ENNReal.ofReal ‖g (affMap (ρ ℓ) x₀ y) - g x₀‖) atTop (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hg 1]
    with x₀ hleb ρ hρ hρlim
  let c (ℓ : ℕ) := x₀ + (ρ ℓ / 2) • (fun _ => (1 : ℝ))
  let B (ℓ : ℕ) := Metric.closedBall (c ℓ) (ρ ℓ / 2)
  have hδ : Tendsto (fun ℓ => ρ ℓ / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun ℓ => ?_⟩
    · simpa using hρlim.div_const 2
    · exact half_pos (hρ ℓ)
  have havg := hleb c (fun ℓ => ρ ℓ / 2) hδ
    (Eventually.of_forall fun ℓ => mem_closedBall_shift (hρ ℓ) x₀)
  have hlim : Tendsto (fun ℓ => ENNReal.ofReal (⨍ y in B ℓ, ‖g y - g x₀‖)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, B] using
      (ENNReal.continuous_ofReal.tendsto 0).comp havg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun ℓ => ?_
  have hρℓ := hρ ℓ
  have hvol : volume (B ℓ) = ENNReal.ofReal (ρ ℓ ^ n) := by
    change volume (Metric.closedBall (c ℓ) (ρ ℓ / 2)) = _
    rw [Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin]
    congr 2
    ring
  have hint : IntegrableOn (fun y => ‖g y - g x₀‖) (B ℓ) := by
    have hgB : IntegrableOn g (B ℓ) := hg.integrableOn_isCompact (isCompact_closedBall _ _)
    exact (hgB.sub (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))).norm
  calc
    ∫⁻ y in supercellOpen n 1, ENNReal.ofReal ‖g (affMap (ρ ℓ) x₀ y) - g x₀‖ =
        ENNReal.ofReal ((ρ ℓ ^ n)⁻¹) *
          ∫⁻ z in affMap (ρ ℓ) x₀ '' supercellOpen n 1, ENNReal.ofReal ‖g z - g x₀‖ :=
      lintegral_comp_affMap hρℓ x₀ _ (fun z => ENNReal.ofReal ‖g z - g x₀‖)
    _ ≤ ENNReal.ofReal ((ρ ℓ ^ n)⁻¹) * ∫⁻ y in B ℓ, ENNReal.ofReal ‖g y - g x₀‖ :=
      mul_le_mul' le_rfl (lintegral_mono_set (image_affMap_subset_closedBall hρℓ x₀))
    _ = ENNReal.ofReal (⨍ y in B ℓ, ‖g y - g x₀‖) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => norm_nonneg _),
        setAverage_eq, measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]

/-- **Lebesgue points along shrinking cubes.** For a locally integrable `f`, almost every `x₀`
satisfies `∫_Q |f(x₀ + ρ_ℓ z) - f(x₀)| dz → 0` for every sequence `ρ_ℓ → 0⁺`. -/
theorem ae_tendsto_lintegral_cube_sub {f : Vec n → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x₀ ∂(volume : Measure (Vec n)), ∀ ρ : ℕ → ℝ, (∀ ℓ, 0 < ρ ℓ) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun ℓ => ∫⁻ z in supercellOpen n 1,
        ENNReal.ofReal |f (affMap (ρ ℓ) x₀ z) - f x₀|) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using ae_tendsto_lintegral_cube_norm_sub hf

end Lebesgue

end GClosure.Registry
