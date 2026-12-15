module

public import GClosure.LocalClosure.BlowUpBasics

@[expose] public section

/-!
# Lebesgue points of densities at a fixed gradient
-/

open GClosure.Foundations MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

/-- At almost every base point of a bounded open set, the rescaled density at a fixed
matrix converges in `L¹` on the unit cube to its value at the base point. -/
theorem ae_tendsto_density_cube_sub {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : Vec n → Mat m n → ℝ} (hf : InGrowthClassOn p α₁ α₂ α₃ Ω f) (ξ : Mat m n) :
    ∀ᵐ x₀ ∂volume.restrict Ω, ∀ ρ : ℕ → ℝ, (∀ ℓ, 0 < ρ ℓ) → Tendsto ρ atTop (𝓝 0) →
      (∀ ℓ, affMap (ρ ℓ) x₀ '' supercellOpen n 1 ⊆ Ω) →
      Tendsto (fun ℓ => ∫⁻ y in supercellOpen n 1,
        ENNReal.ofReal |f (affMap (ρ ℓ) x₀ y) ξ - f x₀ ξ|) atTop (𝓝 0) := by
  have hint : IntegrableOn (fun x => f x ξ) Ω := by
    refine (integrableOn_const (C := α₃ * (1 + matNorm ξ ^ p.toReal))
      hΩb.measure_lt_top.ne).mono' (hf.1 ξ).aestronglyMeasurable ?_
    filter_upwards [hf.ae_bounds ξ] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hΩm := ae_restrict_mem (μ := volume) hΩ.measurableSet
  filter_upwards [ae_restrict_of_ae
    (ae_tendsto_lintegral_cube_sub (hint.integrable_indicator hΩ.measurableSet).locallyIntegrable),
    hΩm] with x₀ hleb hx₀ ρ hρ hρlim hsub
  have h := hleb ρ hρ hρlim
  rw [Set.indicator_of_mem hx₀] at h
  refine h.congr fun ℓ => lintegral_congr_ae ?_
  filter_upwards [ae_comp_affMap (hρ ℓ) x₀ (hsub ℓ) hΩm] with y hy
  rw [Set.indicator_of_mem hy]

end GClosure.Registry
