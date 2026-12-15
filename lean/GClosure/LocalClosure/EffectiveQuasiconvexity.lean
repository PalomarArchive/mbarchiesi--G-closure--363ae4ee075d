module

public import GClosure.LocalClosure.FrozenComparison
public import GClosure.LocalClosure.LiteratureLocal
public import GClosure.LocalClosure.OscillatingTest
public import GClosure.LocalClosure.PeriodicTest
public import GClosure.LocalClosure.UniformFreezingPoints

@[expose] public section

/-!
# Quasiconvexity of the density of a localized Γ-limit

Differentiate the density as a continuous function on each compact matrix box.
This gives a common full-measure set before choosing either the matrix or the
Lipschitz test. On each small cube the Γ-limit is lower semicontinuous along
the oscillatory tests. Their gradients stay in one box, so the two energy
comparisons with the frozen density have vanishing error.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- **Former H6.** A localized integral Γ-limit with common growth has a
quasiconvex density at almost every point. -/
theorem effectiveDensityQuasiconvex (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (α₁ α₂ α₃ : ℝ) : EffectiveDensityQuasiconvex m n p α₁ α₂ α₃ := by
  intro hp hpt Ω hΩ hΩb fSeq f hF hf hΓ
  have hQ := isOpenBox_supercellOpen n
  filter_upwards [ae_restrict_mem hΩ.measurableSet, hf.2, ae_uniform_freezing hΩ hΩb hf]
    with x₀ hx hg hfreeze ξ φ hint
  obtain ⟨Ψ, hΨ, M, hM⟩ := exists_periodic_test p φ
  obtain ⟨R, u, v, hv, huR, hvR, haff, hosc⟩ := exists_oscillating_test hp hpt.ne ξ Ψ hM
  obtain ⟨ρ, hρ, heq, hsub⟩ := exists_scales_in_domain hΩ hx
    (ρ := fun ℓ => 1 / ((ℓ : ℝ) + 1)) (fun ℓ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨e, he, herr, hlim⟩ :=
    hfreeze R ρ hρ (tendsto_one_div_add_atTop_nhds_zero_nat.congr' heq) hsub
  let F (ℓ k : ℕ) (y : Vec n) := fSeq k (affMap (ρ ℓ) x₀ y)
  let g (ℓ : ℕ) (y : Vec n) := f (affMap (ρ ℓ) x₀ y)
  have hFg : ∀ ℓ k, InGrowthClassOn p α₁ α₂ α₃ (supercellOpen n 1) (F ℓ k) :=
    fun ℓ k => (hF k).comp_affMap (hρ ℓ) x₀ (hsub ℓ)
  have hΓg (ℓ : ℕ) : GammaConvergesOn p (supercellOpen n 1) (F ℓ) (g ℓ) := by
    have hopen : IsOpen (affMap (ρ ℓ) x₀ '' supercellOpen n 1) := by
      rw [← coe_affHomeomorph (ρ ℓ) (hρ ℓ).ne' x₀]
      exact (affHomeomorph (ρ ℓ) (hρ ℓ).ne' x₀).isOpenMap _ hQ.isOpen
    exact (hΓ _ hopen (hsub ℓ)).pull hpt.ne (hρ ℓ) x₀ rfl
  have hn (y : Vec n) : 0 ≤ f x₀ (ξ + gradMatrix φ.val y) := (hg.2.2.2.2 _).1
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp
  rw [← haff (f x₀), ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hn)]
  refine frozen_integralFunctional_le hp hpt.ne hQ hFg hΓg he herr hlim hv huR hvR ?_
  intro k
  rw [hosc (f x₀) k]
  exact le_of_eq (lintegral_congr_ae (hΨ.mono fun _ hy =>
    congrArg (fun A => ENNReal.ofReal (f x₀ (ξ + A))) hy))

end GClosure.Registry
