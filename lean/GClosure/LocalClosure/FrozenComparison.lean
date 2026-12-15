module

public import GClosure.LocalClosure.GammaLimitLSC

@[expose] public section

/-!
# Comparing the Γ-limit with a frozen density

For a fixed matrix box, one integrable error controls the affine map and every
oscillatory test in the box. First take the weak limit at fixed spatial scale.
The remaining two error integrals vanish as the spatial scale shrinks.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations

variable {m n : ℕ} {U : Set (Vec n)} {R : ℕ}

/-- An error uniform in the matrix argument controls any bounded gradient field. -/
theorem integralFunctional_le_add_error {f g : Vec n → Mat m n → ℝ}
    {e : Vec n → ℝ≥0∞} (he : AEMeasurable e (volume.restrict U))
    (herr : ∀ᵐ y ∂volume.restrict U, ∀ ξ : Mat m n, (∀ a i, |ξ a i| ≤ (R : ℝ)) →
      ENNReal.ofReal |f y ξ - g y ξ| ≤ e y)
    {G : Vec n → Mat m n} (hG : ∀ y a i, |G y a i| ≤ (R : ℝ)) :
    integralFunctional f U G ≤ integralFunctional g U G + ∫⁻ y in U, e y := by
  unfold integralFunctional
  rw [← lintegral_add_right' _ he]
  refine lintegral_mono_ae ?_
  filter_upwards [herr] with y hy
  have h : f y (G y) ≤ g y (G y) + |f y (G y) - g y (G y)| := by
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  exact (ENNReal.ofReal_le_ofReal h).trans
    (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (hy _ (hG y))))

/-- Lower semicontinuity for bounded gradients passes to a density obtained by
freezing the localized Γ-limits uniformly on the same matrix box. -/
theorem frozen_integralFunctional_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {α₁ α₂ α₃ : ℝ}
    (hp : 1 < p) (hpt : p ≠ ⊤) (hU : IsOpenBox U)
    {F : ℕ → ℕ → Vec n → Mat m n → ℝ} {f : ℕ → Vec n → Mat m n → ℝ}
    (hF : ∀ ℓ k, InGrowthClassOn p α₁ α₂ α₃ U (F ℓ k))
    (hΓ : ∀ ℓ, GammaConvergesOn p U (F ℓ) (f ℓ))
    {W : Mat m n → ℝ} {e : ℕ → Vec n → ℝ≥0∞}
    (he : ∀ ℓ, AEMeasurable (e ℓ) (volume.restrict U))
    (herr : ∀ ℓ, ∀ᵐ y ∂volume.restrict U, ∀ ξ : Mat m n, (∀ a i, |ξ a i| ≤ (R : ℝ)) →
      ENNReal.ofReal |f ℓ y ξ - W ξ| ≤ e ℓ y)
    (hlim : Tendsto (fun ℓ => ∫⁻ y in U, e ℓ y) atTop (𝓝 0))
    {v : ℕ → SobolevPair m n U p} {u : SobolevPair m n U p}
    (hv : SobolevWeaklyConverges v u) (huR : ∀ y a i, |u.val.2 y a i| ≤ (R : ℝ))
    (hvR : ∀ k y a i, |(v k).val.2 y a i| ≤ (R : ℝ))
    {E : ℝ≥0∞} (hE : ∀ k, integralFunctional (fun _ => W) U (v k).val.2 ≤ E) :
    integralFunctional (fun _ => W) U u.val.2 ≤ E := by
  have hbound (ℓ : ℕ) : integralFunctional (fun _ => W) U u.val.2 ≤
      E + (∫⁻ y in U, e ℓ y) + ∫⁻ y in U, e ℓ y := by
    have hrev : ∀ᵐ y ∂volume.restrict U, ∀ ξ : Mat m n, (∀ a i, |ξ a i| ≤ (R : ℝ)) →
        ENNReal.ofReal |W ξ - f ℓ y ξ| ≤ e ℓ y := by
      filter_upwards [herr ℓ] with y hy ξ hξ
      rw [abs_sub_comm]
      exact hy ξ hξ
    refine (integralFunctional_le_add_error (g := f ℓ) (he ℓ) hrev huR).trans
      (add_le_add (integralFunctional_le_of_gamma_limit hp hpt hU (hF ℓ) (hΓ ℓ) hv ?_) le_rfl)
    intro k
    exact (integralFunctional_le_add_error (g := fun _ => W) (he ℓ) (herr ℓ) (hvR k)).trans
      (add_le_add (hE k) le_rfl)
  have ht := ((tendsto_const_nhds (x := E)).add hlim).add hlim
  simpa only [add_zero] using ge_of_tendsto ht (Eventually.of_forall hbound)

end GClosure.Registry
