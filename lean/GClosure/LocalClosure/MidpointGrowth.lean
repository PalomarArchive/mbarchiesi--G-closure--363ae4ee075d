module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

@[expose] public section

/-! # Growth estimates from midpoint convexity -/

namespace GClosure.Registry

/-- A positive distance at most `2 * R` can be doubled into the interval `[R, 2 * R]`. -/
private lemma dyadic_scale {R a : ℝ} (ha : 0 < a) (haR : a ≤ 2 * R) :
    ∃ k : ℕ, R ≤ (2 : ℝ) ^ k * a ∧ (2 : ℝ) ^ k * a ≤ 2 * R := by
  by_cases h : R ≤ a
  · exact ⟨0, by simpa using h, by simpa using haR⟩
  have hratio : 1 ≤ R / a := by
    rw [le_div_iff₀ ha, one_mul]
    exact (lt_of_not_ge h).le
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + 1, ((div_lt_iff₀ ha).mp hk').le, ?_⟩
  rw [pow_succ]
  calc
    (2 : ℝ) ^ k * 2 * a = 2 * ((2 : ℝ) ^ k * a) := by ring
    _ ≤ 2 * R := mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp hk) zero_le_two

private lemma midpoint_dyadic (g : ℝ → ℝ)
    (hmid : ∀ s t, 2 * g s ≤ g (s + t) + g (s - t)) (d : ℝ) (k : ℕ) :
    (2 : ℝ) ^ k * (g d - g 0) ≤ g ((2 : ℝ) ^ k * d) - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hstep := hmid ((2 : ℝ) ^ k * d) ((2 : ℝ) ^ k * d)
    rw [sub_self, show (2 : ℝ) ^ k * d + 2 ^ k * d = 2 ^ k * 2 * d by ring] at hstep
    linarith only [mul_le_mul_of_nonneg_left ih zero_le_two, hstep]

/-- Midpoint convexity and a local growth bound control the increment from the origin. -/
theorem midpoint_growth_bound (q M : ℝ) (hq : 1 < q) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R d : ℝ) (g : ℝ → ℝ), 1 ≤ R → |d| ≤ 2 * R →
      (∀ t, 0 ≤ g t) → (∀ t, |t| ≤ 2 * R → g t ≤ M * (1 + (5 * R) ^ q)) →
      (∀ s t, 2 * g s ≤ g (s + t) + g (s - t)) →
      g d - g 0 ≤ C * R ^ (q - 1) * |d| := by
  let C := M * (1 + (5 : ℝ) ^ q)
  have hC : 0 ≤ C := mul_nonneg hM (add_nonneg zero_le_one (Real.rpow_nonneg (by norm_num) _))
  refine ⟨C, hC, ?_⟩
  intro R d g hR hd hnonneg hupper hmid
  by_cases hd0 : d = 0
  · simp [hd0]
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨k, hk, hk'⟩ := dyadic_scale (abs_pos.mpr hd0) hd
  have hkpos : 0 < (2 : ℝ) ^ k := pow_pos zero_lt_two _
  have hx : |(2 : ℝ) ^ k * d| ≤ 2 * R := by rwa [abs_mul, abs_of_pos hkpos]
  have hRpow : 1 ≤ R ^ q := Real.one_le_rpow hR (zero_le_one.trans hq.le)
  have hbound : M * (1 + (5 * R) ^ q) ≤ C * R ^ q := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hRpos.le]
    calc
      M * (1 + (5 : ℝ) ^ q * R ^ q) ≤ M * (R ^ q + (5 : ℝ) ^ q * R ^ q) :=
        mul_le_mul_of_nonneg_left (add_le_add hRpow le_rfl) hM
      _ = C * R ^ q := by
        dsimp [C]
        ring
  have hRpow_eq : R ^ q = R ^ (q - 1) * R := by
    rw [← Real.rpow_add_one hRpos.ne', sub_add_cancel]
  apply (mul_le_mul_iff_right₀ hkpos).mp
  calc
    (2 : ℝ) ^ k * (g d - g 0) ≤ g ((2 : ℝ) ^ k * d) - g 0 := midpoint_dyadic g hmid d k
    _ ≤ g ((2 : ℝ) ^ k * d) := sub_le_self _ (hnonneg 0)
    _ ≤ M * (1 + (5 * R) ^ q) := hupper _ hx
    _ ≤ C * R ^ q := hbound
    _ = (C * R ^ (q - 1)) * R := by
      rw [hRpow_eq]
      exact (mul_assoc _ _ _).symm
    _ ≤ (C * R ^ (q - 1)) * ((2 : ℝ) ^ k * |d|) :=
      mul_le_mul_of_nonneg_left hk (mul_nonneg hC (Real.rpow_nonneg hRpos.le _))
    _ = (2 : ℝ) ^ k * (C * R ^ (q - 1) * |d|) := by ring

end GClosure.Registry
