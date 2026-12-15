module

public import GClosure.Example.UpperBound
public import GClosure.Example.Chain
public import GClosure.Example.Attainment

@[expose] public section

/-!
# Theorem 1.2: assembly

Each theorem below has, as its statement, the text of one of the seven statements
`Theorem_1_2_*` of `Statements.lean` (in the namespace of the library), and is obtained
from the lemmas of Section 8:

* constituents: `Wells.lean`, `Arithmetic.lean`;
* `f_hom(0) = 0` and the upper bounds: `UpperBound.lean` (Lemma 8.2);
* the lower bound from planar geometric rigidity in `Chain.lean` (Lemma 8.3);
* attainment: `Attainment.lean` (Lemma 8.1);
* positivity, with no assumed result: attainment and
  `integralFunctional_twoPhaseDensity_ne_zero` (`Chain.lean`, exact rigidity);
* envelopes: constants are quasiconvex (`le_quasiconvexEnvelope_of_forall_le`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

/-- **Theorem 1.2, the constituents.** -/
theorem theorem_1_2_constituents :
    (∃ α₁ α₂ α₃ : ℝ, ∀ s, InGrowthClass 4 α₁ α₂ α₃ (twoPhaseW s)) ∧
    (∀ (s : Fin 2) (R A : Mat 2 2), IsSO2 R → twoPhaseW s (R * A) = twoPhaseW s A) ∧
    (∀ s, IsPolyconvex2D (twoPhaseW s)) ∧
    Measurable twoPhaseChi ∧ IsPeriodicOnSupercell 1 twoPhaseChi ∧
    (∀ s, phaseFraction twoPhaseChi s = 1 / 2) :=
  ⟨exists_inGrowthClass_twoPhaseW, fun s _ A hR => twoPhaseW_rot_mul s hR A,
    isPolyconvex2D_twoPhaseW, measurable_twoPhaseChi, isPeriodicOnSupercell_twoPhaseChi,
    phaseFraction_twoPhaseChi⟩

/-- **Theorem 1.2, `f_hom(0) = 0`.** -/
theorem theorem_1_2_hom_zero : homogenizedEnergy 4 twoPhaseDensity 0 = 0 :=
  homogenizedEnergy_twoPhaseDensity_zero

/-- **Theorem 1.2, attainment.** -/
theorem theorem_1_2_attained :
    ∀ L : ℕ, 1 ≤ L → ∃ (ξ₀ : Mat 2 2) (φ₀ : PeriodicSobolevCorrector 2 2 4 L),
      (ENNReal.ofReal ((L : ℝ) ^ 2))⁻¹ *
        integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ₀ + φ₀.val.2 x) =
        twoPhaseGap L :=
  fun _ hL => exists_minimizer_twoPhaseGap hL

/-- **Theorem 1.2, the upper bounds in (1.3).** -/
theorem theorem_1_2_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      twoPhaseGap L ≤ cellEnergy 4 twoPhaseDensity L 0 ∧
      cellEnergy 4 twoPhaseDensity L 0 ≤ ENNReal.ofReal (C * twoPhaseRate L) ∧
      cellEnergy 4 twoPhaseDensity L 0 ≤ ENNReal.ofReal (C / (L : ℝ) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_cellEnergy_zero_le
  refine ⟨C, hC, fun L hL => ⟨twoPhaseGap_le_cellEnergy L 0, h L hL, (h L hL).trans ?_⟩⟩
  apply ENNReal.ofReal_le_ofReal
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos hLr 2
  have h1 : twoPhaseRate L ≤ 1 / (4 * (L : ℝ) ^ 2) := twoPhaseRate_le hL
  have h2 : (1 : ℝ) / (4 * (L : ℝ) ^ 2) ≤ 1 / (L : ℝ) ^ 2 :=
    one_div_le_one_div_of_le hL2 (by linarith)
  calc C * twoPhaseRate L ≤ C * (1 / (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hC.le
    _ = C / (L : ℝ) ^ 2 := by rw [mul_one_div]

/-- **Theorem 1.2, the lower bound in (1.3).** -/
theorem theorem_1_2_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L → ENNReal.ofReal (c * twoPhaseRate L) ≤ twoPhaseGap L :=
  exists_twoPhaseGap_lower_bound

/-- **Theorem 1.2, positivity**, with no assumed result. -/
theorem theorem_1_2_positive :
    ∀ L : ℕ, 1 ≤ L → 0 < twoPhaseGap L ∧ twoPhaseGap L ≠ ⊤ := by
  intro L hL
  refine ⟨?_, twoPhaseGap_ne_top hL⟩
  obtain ⟨ξ₀, φ₀, h⟩ := exists_minimizer_twoPhaseGap hL
  rw [← h]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (integralFunctional_twoPhaseDensity_ne_zero hL ξ₀ φ₀)

/-- **Theorem 1.2, quasiconvex envelopes.** -/
theorem theorem_1_2_envelope :
    (∀ L : ℕ, 1 ≤ L → ∀ ξ : Mat 2 2,
      twoPhaseGap L ≤ cellEnergy 4 twoPhaseDensity L ξ ∧
      (twoPhaseGap L).toReal ≤
        quasiconvexEnvelope (fun η => (cellEnergy 4 twoPhaseDensity L η).toReal) ξ) ∧
    (∀ J : ℕ, 1 ≤ J →
      0 < (⨅ j : {j : ℕ // 1 ≤ j ∧ j ≤ J}, twoPhaseGap j.val) ∧
      (⨅ j : {j : ℕ // 1 ≤ j ∧ j ≤ J}, twoPhaseGap j.val).toReal ≤
        quasiconvexEnvelope
          (fun η => (⨅ j : {j : ℕ // 1 ≤ j ∧ j ≤ J}, cellEnergy 4 twoPhaseDensity j.val η).toReal)
          0) := by
  refine ⟨fun L hL ξ => ⟨twoPhaseGap_le_cellEnergy L ξ, ?_⟩, fun J hJ => ?_⟩
  · exact le_quasiconvexEnvelope_of_forall_le
      (fun A => ENNReal.toReal_mono (cellEnergy_twoPhaseDensity_ne_top hL A)
        (twoPhaseGap_le_cellEnergy L A)) ξ
  · have hfin : Finite {j : ℕ // 1 ≤ j ∧ j ≤ J} := (Set.finite_Icc 1 J).to_subtype
    have hne : Nonempty {j : ℕ // 1 ≤ j ∧ j ≤ J} := ⟨⟨1, le_rfl, hJ⟩⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite
        (f := fun j : {j : ℕ // 1 ≤ j ∧ j ≤ J} => twoPhaseGap j.val)
      rw [← hj]
      exact (theorem_1_2_positive j.val j.property.1).1
    · refine le_quasiconvexEnvelope_of_forall_le (fun A => ?_) 0
      refine ENNReal.toReal_mono ?_ (iInf_mono fun j => twoPhaseGap_le_cellEnergy j.val A)
      exact ne_top_of_le_ne_top (cellEnergy_twoPhaseDensity_ne_top le_rfl A)
        (iInf_le (fun j : {j : ℕ // 1 ≤ j ∧ j ≤ J} => cellEnergy 4 twoPhaseDensity j.val A)
          ⟨1, le_rfl, hJ⟩)

end GClosure.Example
