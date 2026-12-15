module

public import GClosure.Example.Wells
public import GClosure.Homogenization.RegistryStatement

@[expose] public section

/-!
# Section 8: the periodic mixture as a density of the class `𝓕(α, 4, Q)`

`twoPhaseDensity x A = twoPhaseW (twoPhaseChi x) A`. The facts about the constituents are in
`Wells.lean` (`exists_inGrowthClass_twoPhaseW`, `continuous_twoPhaseW`, `wellDensity_nonneg`),
those about the phase map in `Arithmetic.lean` (`measurable_twoPhaseChi`,
`isPeriodicOnSupercell_twoPhaseChi`, `twoPhaseChi_eq_of_mem_triangle`).

## Proof routes

* `x ↦ twoPhaseDensity x A` is the composition of the measurable map `twoPhaseChi` with a
  function on the finite type `Fin 2` (every function on `Fin 2` is measurable).
* Growth: `InGrowthClass 4 α₁ α₂ α₃ (twoPhaseW s)` for both `s` gives the bounds for every
  `x`, not only almost every `x`.
* Finiteness of the cell energy: use the zero corrector (the pair of zero functions is a
  `PeriodicSobolevCorrector`); then `twoPhaseDensity x (ξ + 0) ≤ α₃ (1 + |ξ|⁴)` for every `x`,
  and `volume (supercellOpen 2 L) = ENNReal.ofReal (L ^ 2)` (`volume_supercellOpen` in
  `Foundations/Quasiconvexity.lean`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

theorem twoPhaseDensity_apply (x : Vec 2) (A : Mat 2 2) :
    twoPhaseDensity x A = twoPhaseW (twoPhaseChi x) A := by
  rfl

theorem twoPhaseDensity_nonneg (x : Vec 2) (A : Mat 2 2) : 0 ≤ twoPhaseDensity x A := by
  rw [twoPhaseDensity_apply]
  exact wellDensity_nonneg _

/-- On the open triangle `(k,h) + T_s` the density is `W_s`. -/
theorem twoPhaseDensity_eq_of_mem_triangle {k h : ℤ} {s : Fin 2} {x : Vec 2}
    (hx : x ∈ triangle k h s) (A : Mat 2 2) : twoPhaseDensity x A = twoPhaseW s A := by
  rw [twoPhaseDensity_apply, twoPhaseChi_eq_of_mem_triangle hx]

theorem measurable_twoPhaseDensity (A : Mat 2 2) : Measurable (fun x => twoPhaseDensity x A) := by
  exact (measurable_of_finite (fun s : Fin 2 => twoPhaseW s A)).comp measurable_twoPhaseChi

/-- The mixture is a nonnegative periodic Carathéodory density. -/
theorem isPeriodicCaratheodoryDensity_twoPhaseDensity :
    IsPeriodicCaratheodoryDensity twoPhaseDensity := by
  refine ⟨Eventually.of_forall fun x A => twoPhaseDensity_nonneg x A,
    fun A => (measurable_twoPhaseDensity A).aemeasurable,
    Eventually.of_forall fun x => continuous_twoPhaseW (twoPhaseChi x), ?_⟩
  intro A x i
  have h := isPeriodicOnSupercell_twoPhaseChi x i
  simp only [Nat.cast_one] at h
  rw [twoPhaseDensity_apply, twoPhaseDensity_apply, h]

/-- The mixture belongs to `𝓕(α, 4, Q)`. -/
theorem exists_hasPGrowth_twoPhaseDensity :
    ∃ α₁ α₂ α₃ : ℝ, HasPGrowth twoPhaseDensity 4 α₁ α₂ α₃ := by
  obtain ⟨α₁, α₂, α₃, h⟩ := exists_inGrowthClass_twoPhaseW
  refine ⟨α₁, α₂, α₃, (h 0).1, (h 0).2.1, (h 0).2.2.1, ?_, ?_⟩
  · exact Eventually.of_forall fun x A => ((h (twoPhaseChi x)).2.2.2.2 A).2.1
  · exact Eventually.of_forall fun x A => ((h (twoPhaseChi x)).2.2.2.2 A).2.2

private lemma rpow_four_toReal (t : ℝ) : t ^ (4 : ℝ≥0∞).toReal = t ^ 4 := by
  rw [ENNReal.toReal_ofNat, Real.rpow_ofNat]

/-- The zero corrector. -/
private noncomputable def zeroCorr (L : ℕ) : PeriodicSobolevCorrector 2 2 4 L :=
  PeriodicSobolevCorrector.ofVariational
    (GClosure.Homogenization.Variational.PeriodicCorrector.zero 2 2 4 L)

private lemma zeroCorr_grad (L : ℕ) (x : Vec 2) : (zeroCorr L).val.2 x = 0 := rfl

/-- Pointwise two-sided quartic bounds, for every `x`. -/
theorem exists_twoPhaseDensity_bounds :
    ∃ α₁ α₂ α₃ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ ∀ (x : Vec 2) (A : Mat 2 2),
      α₁ * matNorm A ^ 4 - α₂ ≤ twoPhaseDensity x A ∧
      twoPhaseDensity x A ≤ α₃ * (1 + matNorm A ^ 4) := by
  obtain ⟨α₁, α₂, α₃, h⟩ := exists_inGrowthClass_twoPhaseW
  refine ⟨α₁, α₂, α₃, (h 0).1, (h 0).2.1, (h 0).2.2.1, fun x A => ?_⟩
  have hb := ((h (twoPhaseChi x)).2.2.2.2 A).2
  rw [rpow_four_toReal] at hb
  exact hb

/-- The cell energies of the mixture are finite. -/
theorem cellEnergy_twoPhaseDensity_ne_top {L : ℕ} (hL : 1 ≤ L) (ξ : Mat 2 2) :
    cellEnergy 4 twoPhaseDensity L ξ ≠ ⊤ := by
  obtain ⟨α₁, α₂, α₃, h⟩ := exists_inGrowthClass_twoPhaseW
  set B : ℝ≥0∞ := ENNReal.ofReal (α₃ * (1 + matNorm ξ ^ (4 : ℝ≥0∞).toReal)) with hB
  have hVpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  have hle : cellEnergy 4 twoPhaseDensity L ξ ≤
      (ENNReal.ofReal ((L : ℝ) ^ 2))⁻¹ *
        integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ + (zeroCorr L).val.2 x) :=
    iInf_le (fun φ : PeriodicSobolevCorrector 2 2 4 L => (ENNReal.ofReal ((L : ℝ) ^ 2))⁻¹ *
        integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ + φ.val.2 x)) (zeroCorr L)
  have hint : integralFunctional twoPhaseDensity (supercellOpen 2 L)
      (fun x => ξ + (zeroCorr L).val.2 x) ≤ B * volume (supercellOpen 2 (L : ℝ)) := by
    unfold integralFunctional
    rw [← setLIntegral_const]
    apply lintegral_mono
    intro x
    simp only [zeroCorr_grad, add_zero]
    exact ENNReal.ofReal_le_ofReal ((h (twoPhaseChi x)).2.2.2.2 ξ).2.2
  refine ne_top_of_le_ne_top ?_ (hle.trans (mul_le_mul_of_nonneg_left hint zero_le))
  refine ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
  · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hVpos).ne'
  · rw [volume_supercellOpen 2 (Nat.cast_nonneg L)]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem twoPhaseGap_le_cellEnergy (L : ℕ) (ξ : Mat 2 2) :
    twoPhaseGap L ≤ cellEnergy 4 twoPhaseDensity L ξ := by
  exact iInf_le _ ξ

theorem twoPhaseGap_ne_top {L : ℕ} (hL : 1 ≤ L) : twoPhaseGap L ≠ ⊤ := by
  exact ne_top_of_le_ne_top (cellEnergy_twoPhaseDensity_ne_top hL 0) (twoPhaseGap_le_cellEnergy L 0)

/-- The gap is a lower bound for the mean energy of every competitor. -/
theorem twoPhaseGap_le_integralFunctional (L : ℕ) (ξ : Mat 2 2)
    (φ : PeriodicSobolevCorrector 2 2 4 L) :
    twoPhaseGap L ≤ (ENNReal.ofReal ((L : ℝ) ^ 2))⁻¹ *
      integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ + φ.val.2 x) := by
  exact (twoPhaseGap_le_cellEnergy L ξ).trans
    (iInf_le (fun φ : PeriodicSobolevCorrector 2 2 4 L => (ENNReal.ofReal ((L : ℝ) ^ 2))⁻¹ *
        integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ + φ.val.2 x)) φ)

end GClosure.Example
