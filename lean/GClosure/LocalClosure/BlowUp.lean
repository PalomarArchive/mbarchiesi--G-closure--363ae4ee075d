module

public import GClosure.LocalClosure.EffectiveQuasiconvexity
public import GClosure.LocalClosure.Freezing
public import GClosure.LocalClosure.InclusionCore

@[expose] public section

/-!
# Theorem 1.1, implication (i) ⇒ (ii): blow-up at Lebesgue points

Let `W*` be the localized effective density on `Ω` of phase maps `χ_k ⇀* θ`. At almost every
`x₀ ∈ Ω` (freezing lemma, Lebesgue point of `θ`, growth and fraction conditions) we blow up
around `x₀`: `χ_{ℓ,k}(y) = χ_k(x₀ + ρ_ℓ y)` on the unit cube `Q`. For fixed `ℓ` the mixtures
`Γ`-converge on `Q` to `W*(x₀ + ρ_ℓ ·)` and `χ_{ℓ,k} ⇀* θ(x₀ + ρ_ℓ ·)`; as `ℓ → ∞` these limits
converge to `W*(x₀)` (freezing lemma) and to `θ(x₀)` in `L¹(Q)` (Lebesgue points). A diagonal
sequence then realizes `W*(x₀)` on `Q` with fractions `θ(x₀)`, so `W*(x₀) ∈ G_{θ(x₀)}` by
`mem_periodicClosureClass_of_gammaConvergesOn_unitCube`.

The theorem `freezingLemma` supplies the freezing step without literature hypotheses.
The theorem `effectiveDensityQuasiconvex` supplies quasiconvexity of the localized limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 1. The blow-up at a good point -/

/-- The entries of a fraction vector lie in `[0, 1]`. -/
theorem IsFractionVector.abs_le_one {N : ℕ} {t : Fin N → ℝ} (h : IsFractionVector t)
    (i : Fin N) : |t i| ≤ 1 := by
  rw [abs_of_nonneg (h.1 i)]
  calc t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)
    _ = 1 := h.2

/-- **Blow-up at a point.** Let `W*` be the localized effective density on `Ω` of phase maps
`χ_k ⇀* θ`. If at `x₀` the blown-up densities `W*(x₀ + ρ_ℓ ·)` `Γ`-converge on the unit cube to
`W*(x₀)` and `θ(x₀ + ρ_ℓ ·) → θ(x₀)` in `L¹(Q)`, along scales `ρ_ℓ > 0` with
`x₀ + ρ_ℓ Q ⊆ Ω`, then `W*(x₀) ∈ G_{θ(x₀)}`. -/
theorem mem_periodicClosureClass_of_blowUp {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    {Ω : Set (Vec n)}
    {θ : Vec n → Fin N → ℝ} (hθm : ∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω))
    (hθ : ∀ᵐ x ∂volume.restrict Ω, IsFractionVector (θ x))
    {Wstar : Vec n → Mat m n → ℝ} (hWstar : InGrowthClassOn p α₁ α₂ α₃ Ω Wstar)
    {χ : ℕ → Vec n → Fin N} (hχ : ∀ k, Measurable (χ k))
    (hweak : PhaseWeakStarConverges Ω χ θ) (heff : IsEffectiveDensity p W Ω χ Wstar)
    {x₀ : Vec n} {ρ : ℕ → ℝ} (hρ : ∀ ℓ, 0 < ρ ℓ)
    (hsub : ∀ ℓ, affMap (ρ ℓ) x₀ '' supercellOpen n 1 ⊆ Ω)
    (hgr : InGrowthClass p α₁ α₂ α₃ (Wstar x₀)) (hfrac : IsFractionVector (θ x₀))
    (hfreeze : GammaConvergesOn p (supercellOpen n 1) (fun ℓ y ξ => Wstar (x₀ + ρ ℓ • y) ξ)
      (fun _ => Wstar x₀))
    (hconv : ∀ i, Tendsto (fun ℓ => ∫⁻ z in supercellOpen n 1,
      ENNReal.ofReal |θ (affMap (ρ ℓ) x₀ z) i - θ x₀ i|) atTop (𝓝 0)) :
    Wstar x₀ ∈ PeriodicClosureClass p α₁ α₂ α₃ W (θ x₀) := by
  have hQ : IsOpenBox (supercellOpen n 1) := isOpenBox_supercellOpen n
  have hχ' : ∀ ℓ k, Measurable (fun y => χ k (affMap (ρ ℓ) x₀ y)) := fun ℓ k =>
    (hχ k).comp (measurable_affMap _ _)
  have hBopen : ∀ ℓ, IsOpen (affMap (ρ ℓ) x₀ '' supercellOpen n 1) := fun ℓ => by
    rw [← coe_affHomeomorph (ρ ℓ) (hρ ℓ).ne' x₀]
    exact (affHomeomorph (ρ ℓ) (hρ ℓ).ne' x₀).isOpenMap _ hQ.isOpen
  -- Γ-convergence in `k` for fixed `ℓ`
  have hΓk : ∀ ℓ, GammaConvergesOn p (supercellOpen n 1)
      (fun k => mixtureDensity W (fun y => χ k (affMap (ρ ℓ) x₀ y)))
      (fun y ξ => Wstar (affMap (ρ ℓ) x₀ y) ξ) := fun ℓ =>
    (heff _ (hBopen ℓ) (hsub ℓ)).pull hp_top.ne (hρ ℓ) x₀ rfl
  -- Γ-convergence in `ℓ`
  have hΓℓ : GammaConvergesOn p (supercellOpen n 1)
      (fun ℓ y ξ => Wstar (affMap (ρ ℓ) x₀ y) ξ) (fun _ => Wstar x₀) := by
    have heq : (fun ℓ y ξ => Wstar (x₀ + ρ ℓ • y) ξ) =
        (fun ℓ y ξ => Wstar (affMap (ρ ℓ) x₀ y) ξ) := by
      funext ℓ y ξ
      simp only [affMap, add_comm]
    rw [← heq]
    exact hfreeze
  obtain ⟨J₁, hJ₁⟩ := gammaDiagonalProperty m n p α₁ α₂ α₃ hp hp_top (supercellOpen n 1) hQ
    (fun ℓ k => mixtureDensity W (fun y => χ k (affMap (ρ ℓ) x₀ y)))
    (fun ℓ y ξ => Wstar (affMap (ρ ℓ) x₀ y) ξ) (fun _ => Wstar x₀)
    (fun ℓ k => inGrowthClassOn_mixtureDensity hW (hχ' ℓ k) _)
    (fun ℓ => hWstar.comp_affMap (hρ ℓ) x₀ (hsub ℓ))
    (inGrowthClassOn_const hgr _) hΓk hΓℓ
  -- weak-star convergence
  have hwk : ∀ ℓ, PhaseWeakStarConverges (supercellOpen n 1)
      (fun k y => χ k (affMap (ρ ℓ) x₀ y)) (fun z => θ (affMap (ρ ℓ) x₀ z)) := fun ℓ =>
    hweak.pull_comp (hρ ℓ) x₀ (hsub ℓ) hQ.measurableSet hχ
  obtain ⟨J₂, hJ₂⟩ := exists_threshold_phaseWeakStarConverges_of_tendsto
    (Ω := supercellOpen n 1) (χ := fun ℓ k y => χ k (affMap (ρ ℓ) x₀ y))
    (θseq := fun ℓ z => θ (affMap (ρ ℓ) x₀ z)) (θ := fun _ => θ x₀)
    (fun ℓ i => aemeasurable_comp_affMap (hρ ℓ) x₀ (hsub ℓ) (hθm i))
    (fun ℓ => ae_comp_affMap (hρ ℓ) x₀ (hsub ℓ) (hθ.mono fun x hx i => hx.abs_le_one i))
    (fun _ => aemeasurable_const) (Eventually.of_forall fun _ i => hfrac.abs_le_one i)
    hconv hwk
  -- diagonal sequence
  have hΓfin := hJ₁ (fun ℓ => max (J₁ ℓ) (J₂ ℓ))
    (Eventually.of_forall fun ℓ => le_max_left _ _)
  have hwfin := hJ₂ (fun ℓ => max (J₁ ℓ) (J₂ ℓ))
    (Eventually.of_forall fun ℓ => le_max_right _ _)
  exact mem_periodicClosureClass_of_gammaConvergesOn_unitCube hn hp hp_top hW hfrac hgr
    (χ := fun ℓ y => χ (max (J₁ ℓ) (J₂ ℓ)) (affMap (ρ ℓ) x₀ y))
    (fun ℓ => hχ' ℓ _) (fun i => tendsto_phaseFraction_of_phaseWeakStarConverges hwfin i)
    hΓfin

/-! ## 2. The implication (i) ⇒ (ii) -/

/-- **Theorem 1.1, implication (i) ⇒ (ii)**. If `W* ∈ 𝓕(α, p, Ω)`
is the localized effective density on the bounded open set `Ω` of measurable phase maps
`χ_k ⇀* θ`, then `W*(x, ·) ∈ G_{θ(x)}` for almost every `x ∈ Ω`. -/
theorem ae_mem_periodicClosureClass_of_isEffectiveDensity {m n N : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {θ : Vec n → Fin N → ℝ} (hθm : ∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω))
    (hθ : ∀ᵐ x ∂volume.restrict Ω, IsFractionVector (θ x))
    {Wstar : Vec n → Mat m n → ℝ} (hWstar : InGrowthClassOn p α₁ α₂ α₃ Ω Wstar)
    {χ : ℕ → Vec n → Fin N} (hχ : ∀ k, Measurable (χ k))
    (hweak : PhaseWeakStarConverges Ω χ θ) (heff : IsEffectiveDensity p W Ω χ Wstar) :
    ∀ᵐ x ∂volume.restrict Ω, Wstar x ∈ PeriodicClosureClass p α₁ α₂ α₃ W (θ x) := by
  -- (a) freezing lemma
  have hquasi : ∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (Wstar x) :=
    effectiveDensityQuasiconvex m n p α₁ α₂ α₃ hp hp_top Ω hΩ hΩb
      (fun k => mixtureDensity W (χ k)) Wstar
      (fun k => inGrowthClassOn_mixtureDensity hW (hχ k) Ω) hWstar heff
  have hfr := freezingLemma m n p α₁ α₂ α₃
    hp hp_top Ω hΩ hΩb Wstar hWstar hquasi
  -- (d) Lebesgue points of integrable representatives of `θ · i`
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hθt : ∀ i, Integrable (Ω.indicator ((hθm i).mk _)) volume := fun i => by
    have hfin : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
    have hint : IntegrableOn ((hθm i).mk _) Ω := by
      refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) hfin)
        (hθm i).measurable_mk.aestronglyMeasurable ?_
      filter_upwards [(hθm i).ae_eq_mk, hθ] with x hx hxθ
      rw [Real.norm_eq_abs, ← hx]
      exact hxθ.abs_le_one i
    exact hint.integrable_indicator hΩm
  have hleb : ∀ᵐ x₀ ∂volume.restrict Ω, ∀ i, ∀ ρ : ℕ → ℝ, (∀ ℓ, 0 < ρ ℓ) →
      Tendsto ρ atTop (𝓝 0) → Tendsto (fun ℓ => ∫⁻ z in supercellOpen n 1,
        ENNReal.ofReal |Ω.indicator ((hθm i).mk _) (affMap (ρ ℓ) x₀ z) -
          Ω.indicator ((hθm i).mk _) x₀|) atTop (𝓝 0) :=
    ae_restrict_of_ae (ae_all_iff.2 fun i =>
      ae_tendsto_lintegral_cube_sub (hθt i).locallyIntegrable)
  have hmk : ∀ᵐ x ∂volume.restrict Ω, x ∈ Ω ∧ ∀ i, (hθm i).mk _ x = θ x i := by
    filter_upwards [ae_restrict_mem hΩm, ae_all_iff.2 fun i => (hθm i).ae_eq_mk] with x hx hx'
    exact ⟨hx, fun i => (hx' i).symm⟩
  filter_upwards [hfr, hWstar.2, hθ, hleb, hmk] with x₀ hfr0 hgr0 hfrac0 hleb0 hmk0
  -- scales
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hmk0.1
  set ρ : ℕ → ℝ := fun ℓ => r / ((ℓ : ℝ) + 2) with hρdef
  have hρ : ∀ ℓ, 0 < ρ ℓ := fun ℓ => by positivity
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hsub : ∀ ℓ, affMap (ρ ℓ) x₀ '' supercellOpen n 1 ⊆ Ω := by
    rintro ℓ _ ⟨z, hz, rfl⟩
    apply hball
    rw [Metric.mem_ball, affMap, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (hρ ℓ)]
    have hz1 : ‖z‖ ≤ 1 := norm_le_one_of_mem_supercellOpen hz
    have hρr : ρ ℓ < r := div_lt_self hr (by have := ℓ.cast_nonneg (α := ℝ); linarith)
    calc ρ ℓ * ‖z‖ ≤ ρ ℓ * 1 := mul_le_mul_of_nonneg_left hz1 (hρ ℓ).le
      _ < r := by rw [mul_one]; exact hρr
  -- `L¹` convergence of the blown-up fractions
  have hconv : ∀ i, Tendsto (fun ℓ => ∫⁻ z in supercellOpen n 1,
      ENNReal.ofReal |θ (affMap (ρ ℓ) x₀ z) i - θ x₀ i|) atTop (𝓝 0) := by
    intro i
    have h := hleb0 i ρ hρ hρlim
    rw [Set.indicator_of_mem hmk0.1, hmk0.2 i] at h
    refine h.congr fun ℓ => lintegral_congr_ae ?_
    filter_upwards [ae_comp_affMap (hρ ℓ) x₀ (hsub ℓ) hmk] with z hz
    rw [Set.indicator_of_mem hz.1, hz.2 i]
  exact mem_periodicClosureClass_of_blowUp hn hp hp_top hW hθm hθ hWstar hχ hweak heff
    hρ hsub hgr0 hfrac0 (hfr0 ρ hρ hρlim) hconv

end GClosure.Registry
