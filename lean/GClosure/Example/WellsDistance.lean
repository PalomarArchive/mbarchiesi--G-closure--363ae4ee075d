module

public import GClosure.Example.Wells

@[expose] public section

/-!
# Section 8: distance to the rotations and energy of the approximate prototypes

No analysis:
everything is about `2 × 2` real matrices. The file `GClosure/Example/Wells.lean` provides
the norm inequalities (`matNorm_add_le`, `matNorm_sub_le`, `matNorm_mul_le`), the description
of `SO(2)` (`isSO2_iff_exists_rotC`), frame indifference and the invertibility of the
prototypes; its statements can be used as they are, whether or not they are proved yet.

Notation: `D(B) = wellResidual B = (B 0 1 + B 1 0, B 1 1 - B 0 0)`,
`g(B) = |D(B)|² + |D(B)|⁴ + (det B - 1)² = wellDensity B`, `W_s(A) = g(A P_s⁻¹)`.

## Proof routes

* **A6.** With `λ = ((B 0 0 + B 1 1) + i (B 1 0 - B 0 1))/2`,
  `μ = ((B 0 0 - B 1 1) + i (B 1 0 + B 0 1))/2`: `|D|² = 4|μ|²`, `det B = |λ|² - |μ|²`,
  `|B - R_w|² = 2(|λ - w|² + |μ|²)` for a unit `w`. Take `w = λ/|λ|` (any unit `w` if
  `λ = 0`): `dist² ≤ 2(|λ| - 1)² + 2|μ|²`, and `(|λ| - 1)² ≤ (|λ|² - 1)² =
  ((det B - 1) + |μ|²)² ≤ 2 (det B - 1)² + 2|μ|⁴`.
* **A6b.** `SO(2)` is the image of the unit circle under `rotC`, compact; `matNorm` is
  continuous (`continuous_matNorm_entries`) and equals Mathlib's Frobenius norm
  (`matNorm_eq_frobeniusNorm`), so the triangle inequality is available.
* **A7.** `D(1) = 0` and `D` is linear, so `D(1 + E) = D(E)`, `|D(E)|² ≤ 2|E|²`;
  `det(1 + E) - 1 = tr E + det E`, `|tr E| ≤ √2 |E|`, `|det E| ≤ |E|²/2`.
* **A8.** `protoP w 1 = protoP w 0 * S` and `twoPhaseP 1 = twoPhaseP 0 * S` with `S` the
  swap of the two columns; `S * S = 1`; `(P S)⁻¹ = S⁻¹ P⁻¹` (`Matrix.mul_inv_rev`).
* **A9.** `P_+(w) P_+⁻¹ - 1 = (P_+(w) - P_+) P_+⁻¹`; the columns of `P_+(w) - P_+` are
  `w - z` and `(w - z)(w + z - 1)`, and `|w + z - 1| ≤ 3`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

/-! ## 1. Distance to the rotations (A6, A6b) -/

private lemma matNorm_sq_entries' (A : Mat 2 2) :
    matNorm A ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  rw [matNorm_sq]
  simp only [Fin.sum_univ_two]
  ring

private lemma isSO2_one' : IsSO2 (1 : Mat 2 2) := by
  have h := isSO2_rotC (w := 1) (by simp)
  rwa [rotC_one] at h

private lemma continuous_matNorm' : Continuous (matNorm : Mat 2 2 → ℝ) := by
  unfold matNorm
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2).sqrt

private lemma bddBelow_distSO2 (B : Mat 2 2) :
    BddBelow (Set.range fun R : {R : Mat 2 2 // IsSO2 R} => matNorm (B - R.val)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨R, rfl⟩
  exact matNorm_nonneg _

private lemma matNorm_eq_zero_iff' (A : Mat 2 2) : matNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have h2 := matNorm_sq_entries' A
    rw [h] at h2
    have a := sq_nonneg (A 0 0)
    have b := sq_nonneg (A 0 1)
    have c := sq_nonneg (A 1 0)
    have d := sq_nonneg (A 1 1)
    have e00 : A 0 0 = 0 := by nlinarith
    have e01 : A 0 1 = 0 := by nlinarith
    have e10 : A 1 0 = 0 := by nlinarith
    have e11 : A 1 1 = 0 := by nlinarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
  · rintro rfl
    simp [matNorm]

theorem distSO2_nonneg (B : Mat 2 2) : 0 ≤ distSO2 B := by
  unfold distSO2
  exact Real.iInf_nonneg fun _ => matNorm_nonneg _

theorem distSO2_le {R : Mat 2 2} (hR : IsSO2 R) (B : Mat 2 2) :
    distSO2 B ≤ matNorm (B - R) := by
  unfold distSO2
  exact ciInf_le (bddBelow_distSO2 B) (⟨R, hR⟩ : {R : Mat 2 2 // IsSO2 R})

/-- The distance to `SO(2)` is attained. -/
theorem exists_isSO2_distSO2_eq (B : Mat 2 2) :
    ∃ R : Mat 2 2, IsSO2 R ∧ distSO2 B = matNorm (B - R) := by
  have hrot : Continuous rotC := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [rotC] <;> fun_prop
  have hf : Continuous fun w : ℂ => matNorm (B - rotC w) :=
    continuous_matNorm'.comp (continuous_const.sub hrot)
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    ⟨1, by simp⟩ hf.continuousOn
  have hw₀' : ‖w₀‖ = 1 := by simpa using hw₀
  refine ⟨rotC w₀, isSO2_rotC hw₀', le_antisymm (distSO2_le (isSO2_rotC hw₀') B) ?_⟩
  have : Nonempty {R : Mat 2 2 // IsSO2 R} := ⟨⟨1, isSO2_one'⟩⟩
  unfold distSO2
  refine le_ciInf fun R => ?_
  obtain ⟨w, hw, hRw⟩ := (isSO2_iff_exists_rotC R.val).1 R.property
  rw [hRw]
  exact hmin (by simpa using hw)

/-- The distance to `SO(2)` is 1-Lipschitz for the Frobenius norm. -/
theorem distSO2_le_add (A B : Mat 2 2) : distSO2 A ≤ distSO2 B + matNorm (A - B) := by
  obtain ⟨R, hR, hB⟩ := exists_isSO2_distSO2_eq B
  have h1 := distSO2_le hR A
  have h2 := matNorm_sub_le A B R
  linarith

theorem continuous_distSO2 : Continuous distSO2 := by
  refine continuous_iff_continuousAt.2 fun B => ?_
  have hl : Continuous fun A : Mat 2 2 => distSO2 B - matNorm (B - A) :=
    continuous_const.sub (continuous_matNorm'.comp (continuous_const.sub continuous_id))
  have hu : Continuous fun A : Mat 2 2 => distSO2 B + matNorm (A - B) :=
    continuous_const.add (continuous_matNorm'.comp (continuous_id.sub continuous_const))
  have h0 : matNorm (B - B) = 0 := by rw [sub_self]; simp [matNorm]
  have tl := hl.tendsto B
  have tu := hu.tendsto B
  simp only [h0, sub_zero, add_zero] at tl tu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tl tu (fun A => ?_) (fun A => ?_)
  · have := distSO2_le_add B A
    show distSO2 B - matNorm (B - A) ≤ distSO2 A
    linarith
  · exact distSO2_le_add A B

theorem distSO2_eq_zero_iff (B : Mat 2 2) : distSO2 B = 0 ↔ IsSO2 B := by
  constructor
  · intro h
    obtain ⟨R, hR, hB⟩ := exists_isSO2_distSO2_eq B
    rw [h, eq_comm, matNorm_eq_zero_iff', sub_eq_zero] at hB
    rwa [hB]
  · intro hB
    have h1 := distSO2_le hB B
    have h2 := distSO2_nonneg B
    rw [sub_self, (matNorm_eq_zero_iff' 0).2 rfl] at h1
    linarith

private lemma wellDensity_eq' (B : Mat 2 2) :
    wellDensity B = ((B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2) +
      ((B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2) ^ 2 +
      (B 0 0 * B 1 1 - B 0 1 * B 1 0 - 1) ^ 2 := by
  have h : vecNorm (wellResidual B) ^ 2 = (B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2 := by
    rw [vecNorm_sq_two]
    simp [wellResidual, matCol, matVecMul, Fin.sum_univ_two]
  unfold wellDensity
  rw [Matrix.det_fin_two, show vecNorm (wellResidual B) ^ 4 =
    (vecNorm (wellResidual B) ^ 2) ^ 2 by ring, h]

private lemma key_ineq {ρ E : ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E) :
    (ρ - 2) ^ 2 / 2 + E / 2 ≤ 4 * (E + E ^ 2 + ((ρ ^ 2 - E - 4) / 4) ^ 2) := by
  have h1 : (ρ - 2) ^ 2 * 4 ≤ (ρ ^ 2 - 4) ^ 2 := by
    have : (ρ ^ 2 - 4) ^ 2 - (ρ - 2) ^ 2 * 4 = (ρ - 2) ^ 2 * ((ρ + 2) ^ 2 - 4) := by ring
    have h2 : 0 ≤ (ρ + 2) ^ 2 - 4 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (ρ - 2)) h2]
  have h3 : (ρ ^ 2 - 4) ^ 2 ≤ 2 * (ρ ^ 2 - E - 4) ^ 2 + 2 * E ^ 2 := by
    nlinarith [sq_nonneg (ρ ^ 2 - E - 4 - E)]
  nlinarith [sq_nonneg E]

/-- Equation (8.7): $\operatorname{dist}(B, \mathrm{SO}(2))^2 \le 4\, g(B)$. -/
theorem distSO2_sq_le_four_mul_wellDensity (B : Mat 2 2) :
    distSO2 B ^ 2 ≤ 4 * wellDensity B := by
  set s := B 0 0 + B 1 1 with hs
  set t := B 1 0 - B 0 1 with ht
  set ρ := Real.sqrt (s ^ 2 + t ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨p, q, hpq, hps⟩ : ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ p * s + q * t = ρ := by
    by_cases h : ρ = 0
    · refine ⟨1, 0, by norm_num, ?_⟩
      have hs0 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      rw [h, hs0]; ring
    · refine ⟨s / ρ, t / ρ, ?_, ?_⟩
      · field_simp
        linarith
      · field_simp
        linarith
  have hR : IsSO2 (!![p, -q; q, p] : Mat 2 2) := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
    · rw [Matrix.det_fin_two]
      simp
      nlinarith
  have hd := distSO2_le hR B
  have hd0 := distSO2_nonneg B
  have hsq : distSO2 B ^ 2 ≤ matNorm (B - !![p, -q; q, p]) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  refine hsq.trans ?_
  rw [matNorm_sq_entries', wellDensity_eq']
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  set E := (B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hN : (B 0 0 - p) ^ 2 + (B 0 1 - -q) ^ 2 + (B 1 0 - q) ^ 2 + (B 1 1 - p) ^ 2 =
      (ρ - 2) ^ 2 / 2 + E / 2 := by
    have : (B 0 0 - p) ^ 2 + (B 0 1 - -q) ^ 2 + (B 1 0 - q) ^ 2 + (B 1 1 - p) ^ 2 =
        (s ^ 2 + t ^ 2 + E) / 2 - 2 * (p * s + q * t) + 2 * (p ^ 2 + q ^ 2) := by
      rw [hs, ht, hE]; ring
    rw [this, hpq, hps, ← hρ2]; ring
  have hδ : B 0 0 * B 1 1 - B 0 1 * B 1 0 - 1 = (ρ ^ 2 - E - 4) / 4 := by
    rw [hρ2, hs, ht, hE]; ring
  rw [hN, hδ]
  exact key_ineq hρ0 hE0

/-! ## 2. The energy of the approximate prototypes (A7, A8, A9) -/

/-- $g(I + E) \le C |E|^2$ on bounded sets. -/
theorem exists_wellDensity_one_add_le (R₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Mat 2 2, matNorm E ≤ R₀ →
      wellDensity (1 + E) ≤ C * matNorm E ^ 2 := by
  refine ⟨6 + 5 * R₀ ^ 2, by positivity, fun E hE => ?_⟩
  have hn0 := matNorm_nonneg E
  have hnR : matNorm E ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ hn0 hE 2
  rw [wellDensity_eq', matNorm_sq_entries']
  rw [matNorm_sq_entries'] at hnR
  have e00 : (1 + E) 0 0 = 1 + E 0 0 := by simp
  have e01 : (1 + E) 0 1 = E 0 1 := by simp
  have e10 : (1 + E) 1 0 = E 1 0 := by simp
  have e11 : (1 + E) 1 1 = 1 + E 1 1 := by simp
  rw [e00, e01, e10, e11]
  set x := E 0 0
  set y := E 0 1
  set z := E 1 0
  set u := E 1 1
  set n := x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 with hn
  have hn0' : 0 ≤ n := by positivity
  set D := (y + z) ^ 2 + (1 + u - (1 + x)) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hD1 : D ≤ 2 * n := by nlinarith [sq_nonneg (y - z), sq_nonneg (u + x)]
  have hD2 : D ^ 2 ≤ 4 * n ^ 2 := by nlinarith
  have htr : (x + u) ^ 2 ≤ 2 * n := by nlinarith [sq_nonneg (x - u), sq_nonneg y, sq_nonneg z]
  have hdet1 : -(n / 2) ≤ x * u - y * z := by nlinarith [sq_nonneg (x + u), sq_nonneg (y - z)]
  have hdet2 : x * u - y * z ≤ n / 2 := by nlinarith [sq_nonneg (x - u), sq_nonneg (y + z)]
  have hdet : (x * u - y * z) ^ 2 ≤ (n / 2) ^ 2 := sq_le_sq' hdet1 hdet2
  have hrw : (1 + x) * (1 + u) - y * z - 1 = (x + u) + (x * u - y * z) := by ring
  have hsum : ((x + u) + (x * u - y * z)) ^ 2 ≤ 2 * (x + u) ^ 2 + 2 * (x * u - y * z) ^ 2 := by
    nlinarith [sq_nonneg ((x + u) - (x * u - y * z))]
  have hn2 : n ^ 2 ≤ R₀ ^ 2 * n := by
    rw [sq n]; exact mul_le_mul_of_nonneg_right hnR hn0'
  rw [hrw]
  have hexp : (6 + 5 * R₀ ^ 2) * n = 6 * n + 5 * (R₀ ^ 2 * n) := by ring
  rw [hexp]
  have hRn : 0 ≤ R₀ ^ 2 * n := by positivity
  nlinarith

/-- $P_-(w) P_-^{-1} = P_+(w) P_+^{-1}$ for every complex number $w$. -/
theorem protoP_one_mul_inv (w : ℂ) :
    protoP w 1 * (twoPhaseP 1)⁻¹ = protoP w 0 * (twoPhaseP 0)⁻¹ := by
  set S : Mat 2 2 := !![0, 1; 1, 0] with hS
  have h1 : protoP w 1 = protoP w 0 * S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [protoP, hS, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : twoPhaseP 1 = twoPhaseP 0 * S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoPhaseP, hS, Matrix.mul_apply, Fin.sum_univ_two]
  have hSdet : IsUnit (Matrix.det S) := by
    rw [Matrix.det_fin_two, hS]
    simp
  rw [h1, h2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc S,
    Matrix.mul_nonsing_inv S hSdet, Matrix.one_mul]

/-- $|P_+(w) P_+^{-1} - I| \le C |w - z|$ for unit $w$. -/
theorem exists_matNorm_protoP_mul_inv_sub_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, ‖w‖ = 1 →
      matNorm (protoP w 0 * (twoPhaseP 0)⁻¹ - 1) ≤ C * ‖w - zC‖ := by
  set M := matNorm (twoPhaseP 0)⁻¹ with hM
  have hM0 : 0 ≤ M := matNorm_nonneg _
  refine ⟨4 * M + 1, by positivity, fun w hw => ?_⟩
  have hfac : protoP w 0 * (twoPhaseP 0)⁻¹ - 1 =
      (protoP w 0 - protoP zC 0) * (twoPhaseP 0)⁻¹ := by
    rw [Matrix.sub_mul, ← twoPhaseP_eq_protoP, twoPhaseP_mul_inv]
  rw [hfac]
  have key : matNorm (protoP w 0 - protoP zC 0) ^ 2 =
      Complex.normSq (w - zC) * (1 + Complex.normSq (w + zC - 1)) := by
    rw [matNorm_sq_entries']
    simp [protoP, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have h3 : ‖w + zC - 1‖ ≤ 3 := by
    calc ‖w + zC - 1‖ ≤ ‖w + zC‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + ‖zC‖ + ‖(1 : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = 3 := by rw [hw, zC_norm, norm_one]; norm_num
  have h9 : Complex.normSq (w + zC - 1) ≤ 9 := by
    rw [Complex.normSq_eq_norm_sq]
    have := norm_nonneg (w + zC - 1)
    nlinarith
  have hsq : matNorm (protoP w 0 - protoP zC 0) ^ 2 ≤ (4 * ‖w - zC‖) ^ 2 := by
    rw [key, Complex.normSq_eq_norm_sq]
    have := sq_nonneg ‖w - zC‖
    nlinarith
  have hle : matNorm (protoP w 0 - protoP zC 0) ≤ 4 * ‖w - zC‖ :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hwz := norm_nonneg (w - zC)
  calc matNorm ((protoP w 0 - protoP zC 0) * (twoPhaseP 0)⁻¹)
      ≤ matNorm (protoP w 0 - protoP zC 0) * M := matNorm_mul_le _ _
    _ ≤ 4 * ‖w - zC‖ * M := mul_le_mul_of_nonneg_right hle hM0
    _ ≤ (4 * M + 1) * ‖w - zC‖ := by nlinarith

/-- The energy density of the approximate prototypes: $W_s(R P_s(w)) \le C |w - z|^2$ for
unit $w$ and every rotation $R$, for both phases. -/
theorem exists_twoPhaseW_protoP_le :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, ‖w‖ = 1 → ∀ (s : Fin 2) (R : Mat 2 2), IsSO2 R →
      twoPhaseW s (R * protoP w s) ≤ C * ‖w - zC‖ ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_matNorm_protoP_mul_inv_sub_one_le
  obtain ⟨C₂, hC₂, h₂⟩ := exists_wellDensity_one_add_le (C₁ * 2)
  refine ⟨C₂ * C₁ ^ 2, by positivity, fun w hw s R hR => ?_⟩
  rw [twoPhaseW_rot_mul s hR]
  have hs : twoPhaseW s (protoP w s) = wellDensity (protoP w 0 * (twoPhaseP 0)⁻¹) := by
    fin_cases s
    · rfl
    · show wellDensity (protoP w 1 * (twoPhaseP 1)⁻¹) = _
      rw [protoP_one_mul_inv]
  rw [hs]
  set E := protoP w 0 * (twoPhaseP 0)⁻¹ - 1 with hE
  have hE1 : protoP w 0 * (twoPhaseP 0)⁻¹ = 1 + E := by rw [hE]; abel
  have hwz : ‖w - zC‖ ≤ 2 := by
    calc ‖w - zC‖ ≤ ‖w‖ + ‖zC‖ := norm_sub_le _ _
      _ = 2 := by rw [hw, zC_norm]; norm_num
  have hEle : matNorm E ≤ C₁ * ‖w - zC‖ := h₁ w hw
  have hE2 : matNorm E ≤ C₁ * 2 :=
    hEle.trans (mul_le_mul_of_nonneg_left hwz hC₁.le)
  rw [hE1]
  have hsq : matNorm E ^ 2 ≤ (C₁ * ‖w - zC‖) ^ 2 := pow_le_pow_left₀ (matNorm_nonneg E) hEle 2
  calc wellDensity (1 + E) ≤ C₂ * matNorm E ^ 2 := h₂ E hE2
    _ ≤ C₂ * (C₁ * ‖w - zC‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hC₂.le
    _ = C₂ * C₁ ^ 2 * ‖w - zC‖ ^ 2 := by ring

end GClosure.Example
