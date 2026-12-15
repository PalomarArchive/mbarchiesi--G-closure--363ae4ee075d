module

public import GClosure.LocalClosure.QuasiconvexClosure

@[expose] public section

/-!
# Uniform estimate for shifts of the gradient

The local Lipschitz estimate bounds the change in energy on a ball containing both
gradients. When the shift is small relative to `max 1 (matNorm A)`, coercivity
absorbs this change. Otherwise the radius can be bounded in terms of the shift.
-/

open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- Triangle inequality for the Frobenius norm in arbitrary dimensions. -/
lemma matNorm_add_le {m n : ℕ} (A B : Mat m n) :
    matNorm (A + B) ≤ matNorm A + matNorm B := by
  let e (M : Mat m n) : EuclideanSpace ℝ (Fin m × Fin n) :=
    WithLp.toLp 2 (fun k => M k.1 k.2)
  have he (M : Mat m n) : matNorm M = ‖e M‖ := by
    rw [EuclideanSpace.norm_eq, matNorm, Fintype.sum_prod_type]
    simp [e, Real.norm_eq_abs, sq_abs]
  have hadd : e (A + B) = e A + e B := rfl
  rw [he, he, he, hadd]
  exact norm_add_le _ _

/-- The change under a gradient shift can be absorbed into an arbitrarily small multiple
of the energy and a term of order `matNorm B ^ p.toReal`, uniformly over the growth class. -/
theorem exists_quasiconvex_shift_bound (m n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpt : p ≠ ⊤) (α₁ α₂ α₃ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Mat m n → ℝ, InGrowthClass p α₁ α₂ α₃ W →
      IsQuasiconvex W → ∀ A B : Mat m n,
        W (A + B) ≤ (1 + ε) * W A + ε + C * matNorm B ^ p.toReal := by
  by_cases hα : 0 < α₁ ∧ 0 < α₂
  · let P := p.toReal
    let q := P - 1
    have hP : 1 < P := by
      simpa [P] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
    have hq : 0 ≤ q := sub_nonneg.mpr hP.le
    have hpow (r : ℝ) (hr : 0 ≤ r) : r ^ q * r = r ^ P := by
      have hsum : q + 1 = P := sub_add_cancel P 1
      rw [← Real.rpow_add_one' hr (hsum.trans_ne (zero_lt_one.trans hP).ne'), hsum]
    obtain ⟨L, hL, hLip⟩ := quasiconvexLocallyLipschitz m n p hp hpt.lt_top α₃
    let K := L * (2 + (2 : ℝ) ^ q)
    have hK : 0 ≤ K := mul_nonneg hL (by positivity)
    let D := 1 + (1 + α₂) / α₁
    have hD : 1 ≤ D := le_add_of_nonneg_right (div_nonneg (add_nonneg zero_le_one hα.2.le) hα.1.le)
    have hdenom : 0 < 1 + K * D := add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hK (zero_le_one.trans hD))
    let δ := min 1 (ε / (1 + K * D))
    have hδ : 0 < δ := lt_min one_pos (div_pos hε hdenom)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδK : K * δ * D ≤ ε := by
      have h := (le_div_iff₀ hdenom).mp (min_le_right 1 (ε / (1 + K * D)))
      change δ * (1 + K * D) ≤ ε at h
      linarith only [h, hδ.le]
    let C := K * (δ⁻¹) ^ q
    have hC : 0 ≤ C := mul_nonneg hK (Real.rpow_nonneg (inv_nonneg.mpr hδ.le) _)
    refine ⟨C, hC, ?_⟩
    intro W hW hWq A B
    obtain ⟨_, _, _, hcont, hbounds⟩ := hW
    let a := matNorm A
    let b := matNorm B
    have ha0 : 0 ≤ a := matNorm_nonneg A
    have hb0 : 0 ≤ b := matNorm_nonneg B
    have hWA : 0 ≤ W A := (hbounds A).1
    have hshift (r : ℝ) (hr : 1 ≤ r) (ha : a ≤ r) (hb : b ≤ r) :
        W (A + B) - W A ≤ K * r ^ q * b := by
      have hr0 : 0 ≤ r := zero_le_one.trans hr
      have hAB : matNorm (A + B) ≤ 2 * r := by
        calc
          matNorm (A + B) ≤ a + b := matNorm_add_le A B
          _ ≤ 2 * r := by linarith only [ha, hb]
      have hABpow := Real.rpow_le_rpow (matNorm_nonneg _) hAB hq
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0] at hABpow
      have hweight : 1 + matNorm (A + B) ^ q + a ^ q ≤ (2 + (2 : ℝ) ^ q) * r ^ q := by
        linarith only [Real.one_le_rpow hr hq, Real.rpow_le_rpow ha0 ha hq, hABpow]
      have h := hLip W hcont hWq (fun M => ⟨(hbounds M).1, (hbounds M).2.2⟩) (A + B) A
      rw [add_sub_cancel_left] at h
      change |W (A + B) - W A| ≤ L * (1 + matNorm (A + B) ^ q + a ^ q) * b at h
      calc
        W (A + B) - W A ≤ |W (A + B) - W A| := le_abs_self _
        _ ≤ L * (1 + matNorm (A + B) ^ q + a ^ q) * b := h
        _ ≤ L * ((2 + (2 : ℝ) ^ q) * r ^ q) * b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hL) hb0
        _ = K * r ^ q * b := by simp only [K, mul_assoc]
    let R := max 1 a
    have hR : 1 ≤ R := le_max_left _ _
    have haR : a ≤ R := le_max_right _ _
    by_cases hbR : b ≤ δ * R
    · have hsmall : W (A + B) - W A ≤ K * δ * R ^ P := by
        have hR0 : 0 ≤ R := zero_le_one.trans hR
        calc
          W (A + B) - W A ≤ K * R ^ q * b :=
            hshift R hR haR (hbR.trans (mul_le_of_le_one_left hR0 hδ1))
          _ ≤ K * R ^ q * (δ * R) :=
            mul_le_mul_of_nonneg_left hbR (mul_nonneg hK (Real.rpow_nonneg hR0 _))
          _ = K * δ * (R ^ q * R) := by ring
          _ = K * δ * R ^ P := by rw [hpow R hR0]
      have hone : 1 ≤ 1 + W A := le_add_of_nonneg_right hWA
      have hRcoercive : R ^ P ≤ D * (1 + W A) := by
        change (max 1 a) ^ P ≤ _
        rw [Real.rpow_max zero_le_one ha0 (zero_le_one.trans hP.le), Real.one_rpow]
        refine max_le (one_le_mul_of_one_le_of_one_le hD hone) ?_
        have hcoercive : α₁ * a ^ P - α₂ ≤ W A := (hbounds A).2.1
        calc
          a ^ P ≤ (W A + α₂) / α₁ := by
            apply (le_div_iff₀ hα.1).2
            linarith only [hcoercive]
          _ ≤ ((1 + α₂) * (1 + W A)) / α₁ := by
            apply div_le_div_of_nonneg_right _ hα.1.le
            linarith only [mul_nonneg hα.2.le hWA]
          _ = ((1 + α₂) / α₁) * (1 + W A) := by ring
          _ ≤ D * (1 + W A) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hone)
      have hchange : W (A + B) - W A ≤ ε * (1 + W A) := by
        calc
          W (A + B) - W A ≤ K * δ * R ^ P := hsmall
          _ ≤ K * δ * (D * (1 + W A)) :=
            mul_le_mul_of_nonneg_left hRcoercive (mul_nonneg hK hδ.le)
          _ = (K * δ * D) * (1 + W A) := by ring
          _ ≤ ε * (1 + W A) := mul_le_mul_of_nonneg_right hδK (zero_le_one.trans hone)
      linarith only [hchange, mul_nonneg hC (Real.rpow_nonneg hb0 P)]
    · have hRlarge : R ≤ δ⁻¹ * b := by
        rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hδ, mul_comm]
        exact le_of_not_ge hbR
      have hblarge : b ≤ δ⁻¹ * b := le_mul_of_one_le_left hb0 ((one_le_inv₀ hδ).2 hδ1)
      have h := hshift (δ⁻¹ * b) (hR.trans hRlarge) (haR.trans hRlarge) hblarge
      rw [Real.mul_rpow (inv_nonneg.mpr hδ.le) hb0] at h
      have hchange : W (A + B) - W A ≤ C * b ^ P := by
        calc
          W (A + B) - W A ≤ K * ((δ⁻¹) ^ q * b ^ q) * b := h
          _ = C * (b ^ q * b) := by simp only [C, mul_assoc]
          _ = C * b ^ P := by rw [hpow b hb0]
      linarith only [hchange, mul_nonneg hε.le hWA, hε]
  · exact ⟨0, le_rfl, fun _ hW => (hα ⟨hW.1, hW.2.1⟩).elim⟩

end GClosure.Registry
