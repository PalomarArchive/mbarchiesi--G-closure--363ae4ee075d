module

public import GClosure.LocalClosure.Inclusion

@[expose] public section

/-!
# The inclusion `𝒢_θ ⊆ G_θ` from convergence on the unit cube alone

The proof of `localizedGClass_subset_periodicClosure` only uses `Γ`-convergence of the mixture
functionals on the unit cube and convergence of the volume fractions. This file records that
stronger form, which is the one needed in the blow-up argument of Theorem 1.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- If the mixture functionals of measurable phase maps `χ k` `Γ`-converge on the unit cube to
the homogeneous density `W* ∈ 𝓕(α, p)` and the volume fractions of `χ k` converge to `θ`, then
`W* ∈ G_θ`. No localized convergence on subsets is needed. -/
theorem mem_periodicClosureClass_of_gammaConvergesOn_unitCube {m n N : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    {W : Fin N → Mat m n → ℝ} {θ : Fin N → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    (hθ : IsFractionVector θ) {Wstar : Mat m n → ℝ} (hgrowth : InGrowthClass p α₁ α₂ α₃ Wstar)
    {χ : ℕ → Vec n → Fin N} (hχm : ∀ k, Measurable (χ k))
    (hfrac0 : ∀ i, Tendsto (fun k => phaseFraction (χ k) i) atTop (𝓝 (θ i)))
    (hΓ : GammaConvergesOn p (supercellOpen n 1) (fun k => mixtureDensity W (χ k))
      (fun _ => Wstar)) :
    Wstar ∈ PeriodicClosureClass p α₁ α₂ α₃ W θ := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; have := hθ.2; simp at this
    · exact h
  have hχpm : ∀ k, Measurable (periodizePhase (χ k)) :=
    fun k => measurable_periodizePhase (hχm k)
  have hχpper : ∀ k, IsPeriodicOnSupercell 1 (periodizePhase (χ k)) :=
    fun k => isPeriodicOnSupercell_periodizePhase (χ k)
  have hΓp : GammaConvergesOnUnitCube p (fun k => mixtureDensity W (periodizePhase (χ k)))
      (fun _ => Wstar) :=
    gammaConvergesOnUnitCube_iff.2 (GammaConvergesOn.congr
      (f := fun k => mixtureDensity W (χ k)) (g := fun k => mixtureDensity W (periodizePhase (χ k)))
      (fun k G => integralFunctional_mixture_congr W
        (fun _ hx => periodizePhase_eq_of_mem (χ k) hx) G) hΓ)
  have hfrac : ∀ i, Tendsto (fun k => phaseFraction (periodizePhase (χ k)) i) atTop
      (𝓝 (θ i)) := fun i => by
    simpa only [phaseFraction_periodizePhase] using hfrac0 i
  obtain ⟨χe, hχem, hχeper, hχefrac, hsmall⟩ :=
    exists_periodic_exact_correction hn hθ (fun k => periodizePhase (χ k)) hχpm hfrac
  have hlim : ∀ ξ, Tendsto
      (fun k => (homogenizedEnergy p (mixtureDensity W (periodizePhase (χ k))) ξ).toReal)
      atTop (𝓝 (Wstar ξ)) := by
    intro ξ
    have h := (homogeneous_effective_density m n p hp hp_top
      (fun k => mixtureDensity W (periodizePhase (χ k))) Wstar α₁ α₂ α₃ α₃
      (fun k => isPeriodicCaratheodoryDensity_mixtureDensity hW (hχpm k) (hχpper k))
      (isPeriodicCaratheodoryDensity_const hgrowth)
      (fun k => hasPGrowth_mixtureDensity hW hN (periodizePhase (χ k)))
      (Eventually.of_forall fun _ A => (hgrowth.2.2.2.2 A).2.2) hΓp ξ).1
    have h' := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
    rwa [ENNReal.toReal_ofReal (hgrowth.2.2.2.2 ξ).1] at h'
  refine ⟨hgrowth, fun k ξ => (homogenizedEnergy p (mixtureDensity W (χe k)) ξ).toReal,
    fun k => ⟨χe k, hχem k, hχeper k, hχefrac k, fun ξ => rfl⟩, fun ξ => ?_⟩
  have hsub := tendsto_homogenizedEnergy_mixture_sub hp hp_top.ne hW
    (fun k => periodizePhase (χ k)) χe hχpm hχem hχpper hχeper hsmall ξ
  have := hsub.add (hlim ξ)
  simp only [zero_add, sub_add_cancel] at this
  exact this

end GClosure.Registry
