module

public import GClosure.Example.MainTheorem
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

@[expose] public section

/-!
# Corollary 8.4. Error for a finite family of periods

For every positive period `j`, the distance from `√2 j` to the integers is at least
`1 / (4j)`. Dirichlet approximation supplies a period `j ≤ J` with distance at most
`1 / (J + 1)`, so this period is at least `J / 4`. Applying Theorem 1.2 gives the
rate `J⁻⁴` for the minimum of the cell energies and its quasiconvex envelope at zero.
The lower estimate uses the proved geometric rigidity theorem.
-/

open scoped ENNReal

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

/-- The nonzero integer |2j² − k²| is at least one. -/
private theorem separation {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ distInt (Real.sqrt 2 * j) * (4 * j) := by
  let k := round (Real.sqrt 2 * j)
  let x := Real.sqrt 2 * (j : ℝ)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hx : x ^ 2 = 2 * (j : ℝ) ^ 2 := by
    unfold x
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hdiff : x - k ≠ 0 :=
    sub_ne_zero.mpr (sqrt_two_mul_nat_ne_int hj k)
  have hsum : x + k ≠ 0 := by
    rw [← sub_neg_eq_add, ← Int.cast_neg]
    exact sub_ne_zero.mpr (sqrt_two_mul_nat_ne_int hj (-k))
  have heq : (((2 : ℤ) * j ^ 2 - k ^ 2 : ℤ) : ℝ) = (x - k) * (x + k) := by
    push_cast
    rw [← hx]
    ring
  have hne : (2 : ℤ) * j ^ 2 - k ^ 2 ≠ 0 := by
    intro hz
    exact mul_ne_zero hdiff hsum (heq.symm.trans (by rw [hz, Int.cast_zero]))
  have hInt : (1 : ℤ) ≤ |(2 : ℤ) * j ^ 2 - k ^ 2| := by
    have := abs_pos.mpr hne
    omega
  have h : (1 : ℝ) ≤ |(((2 : ℤ) * j ^ 2 - k ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast hInt
  rw [heq, abs_mul] at h
  have hx₀ : 0 ≤ x := by unfold x; positivity
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hx₁ : x ≤ 3 / 2 * j := mul_le_mul_of_nonneg_right hs (by positivity)
  have hb : |x - k| ≤ 1 / 2 := abs_sub_round x
  have hk := abs_le.mp hb
  have hs' : |x + k| ≤ 4 * (j : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  exact h.trans (mul_le_mul_of_nonneg_left hs' (abs_nonneg _))

/-- Every period through `J` has arithmetic scale at least `1 / (16 J⁴)`. -/
private theorem lowerRate {j J : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ J) :
    1 / (16 * (J : ℝ) ^ 4) ≤ twoPhaseRate j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hjJ' : (j : ℝ) ≤ J := by exact_mod_cast hjJ
  have hJ' := hj'.trans_le hjJ'
  let d := distInt (Real.sqrt 2 * j)
  have hd : 0 ≤ d := abs_nonneg _
  have h : (j : ℝ) ≤ d * (4 * J ^ 2) := calc
    (j : ℝ) ≤ d * (4 * j) * j := le_mul_of_one_le_left hj'.le (separation hj)
    _ = d * (4 * (j : ℝ) ^ 2) := by ring
    _ ≤ d * (4 * (J : ℝ) ^ 2) := by gcongr
  change _ ≤ d ^ 2 / (j : ℝ) ^ 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [pow_le_pow_left₀ hj'.le h 2]

/-- Dirichlet approximation gives at least one period with arithmetic scale at most `16 / J⁴`. -/
private theorem upperRate {J : ℕ} (hJ : 1 ≤ J) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ twoPhaseRate j ≤ 16 / (J : ℝ) ^ 4 := by
  obtain ⟨j, hj, hjJ, hd⟩ := Real.exists_nat_abs_mul_sub_round_le (Real.sqrt 2) hJ
  refine ⟨j, hj, hjJ, ?_⟩
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [mul_comm (j : ℝ)] at hd
  let d := distInt (Real.sqrt 2 * j)
  have hd₀ : 0 ≤ d := abs_nonneg _
  have hdJ : d * J ≤ 1 := by
    have h : d ≤ 1 / (J : ℝ) := hd.trans (by gcongr; linarith)
    exact (le_div_iff₀ hJ').mp h
  have hJj : (J : ℝ) ≤ 4 * j := calc
    (J : ℝ) ≤ d * (4 * j) * J := le_mul_of_one_le_left hJ'.le (separation hj)
    _ = d * J * (4 * j) := by ring
    _ ≤ 4 * j := mul_le_of_le_one_left (by positivity) hdJ
  have h : d * (J : ℝ) ^ 2 ≤ 4 * j := by
    rw [sq, ← mul_assoc]
    exact (mul_le_of_le_one_left hJ'.le hdJ).trans hJj
  change d ^ 2 / (j : ℝ) ^ 2 ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [pow_le_pow_left₀ (by positivity) h 2]

/-- Minimum of the cell energies over the positive periods through `J`, for `J ≥ 1`. -/
noncomputable def twoPhaseBest (J : ℕ) (A : Mat 2 2) : ℝ :=
  (⨅ j : {j : ℕ // 1 ≤ j ∧ j ≤ J}, cellEnergy 4 twoPhaseDensity j.val A).toReal

/-- An upper bound for the envelope, using the zero minorant to ensure nonemptiness. -/
theorem quasiconvexEnvelope_le_twoPhaseBest (J : ℕ) (A : Mat 2 2) :
    quasiconvexEnvelope (twoPhaseBest J) A ≤ twoPhaseBest J A := by
  apply csSup_le
  · exact ⟨0, fun _ => 0, isQuasiconvex_const 0,
        fun _ => ENNReal.toReal_nonneg, rfl⟩
  · rintro b ⟨g, _, h, rfl⟩
    exact h A

/-- The upper half of Corollary 8.4 needs no rigidity assumption. -/
theorem corollary_8_4_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 1 ≤ J → twoPhaseBest J 0 ≤ C / (J : ℝ) ^ 4 := by
  obtain ⟨C, hC, hu⟩ := theorem_1_2_upper
  refine ⟨16 * C, by positivity, ?_⟩
  intro J hJ
  obtain ⟨j, hj, hjJ, hr⟩ := upperRate hJ
  have ht := (hu j hj).2.1
  have h : (⨅ i : {i : ℕ // 1 ≤ i ∧ i ≤ J}, cellEnergy 4 twoPhaseDensity i.val 0) ≤
      ENNReal.ofReal (16 * C / (J : ℝ) ^ 4) := by
    refine (iInf_le _ (⟨j, hj, hjJ⟩ : {i : ℕ // 1 ≤ i ∧ i ≤ J})).trans ?_
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * twoPhaseRate j ≤ C * (16 / (J : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hr hC.le
         _ = _ := by ring
  simpa only [twoPhaseBest, ENNReal.toReal_ofReal (by positivity : 0 ≤ 16 * C / (J : ℝ) ^ 4)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- **Corollary 8.4.** The two-sided estimate. -/
theorem corollary_8_4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ J : ℕ, 1 ≤ J →
      c / (J : ℝ) ^ 4 ≤ quasiconvexEnvelope (twoPhaseBest J) 0 ∧
      quasiconvexEnvelope (twoPhaseBest J) 0 ≤ twoPhaseBest J 0 ∧
      twoPhaseBest J 0 ≤ C / (J : ℝ) ^ 4 := by
  obtain ⟨c, hc, hl⟩ := theorem_1_2_lower
  obtain ⟨C, hC, hu⟩ := corollary_8_4_upper
  refine ⟨c / 16, C, by positivity, hC, fun J hJ =>
    ⟨?_, quasiconvexEnvelope_le_twoPhaseBest J 0, hu J hJ⟩⟩
  refine le_trans ?_ ((theorem_1_2_envelope.2 J hJ).2)
  let I := {j : ℕ // 1 ≤ j ∧ j ≤ J}
  have hfin : (⨅ j : I, twoPhaseGap j.val) ≠ ⊤ :=
    ne_top_of_le_ne_top (twoPhaseGap_ne_top le_rfl)
      (iInf_le (fun j : I => twoPhaseGap j.val) ⟨1, le_rfl, hJ⟩)
  have hlow : ENNReal.ofReal (c / 16 / (J : ℝ) ^ 4) ≤ ⨅ j : I, twoPhaseGap j.val := by
    refine le_iInf fun j => le_trans (ENNReal.ofReal_le_ofReal ?_) (hl j.val j.property.1)
    calc c / 16 / (J : ℝ) ^ 4 = c * (1 / (16 * (J : ℝ) ^ 4)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (lowerRate j.property.1 j.property.2) hc.le
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ c / 16 / (J : ℝ) ^ 4)]
    using ENNReal.toReal_mono hfin hlow

end GClosure.Example
