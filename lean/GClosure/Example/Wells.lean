module

public import GClosure.Example.Arithmetic

@[expose] public section

/-!
# Section 8: algebra of the two wells (rotations, prototypes, growth, polyconvexity)

No analysis: everything is about `2 × 2` real matrices.

Notation: `B = (B₁ | B₂)` (columns), `𝕁 = JMat`, `D(B) = B₂ - 𝕁 B₁ = wellResidual B`
`= (B 0 1 + B 1 0, B 1 1 - B 0 0)`, `g(B) = |D(B)|² + |D(B)|⁴ + (det B - 1)² = wellDensity B`,
`W_s(A) = g(A P_s⁻¹) = twoPhaseW s A`, `P_+ = twoPhaseP 0 = (d | zd)`,
`P_- = twoPhaseP 1 = (zd | d)`.

## Proof routes

* **Rotations.** `IsSO2 R` forces `R = rotC w` with `‖w‖ = 1` (`R 1 1 = R 0 0`,
  `R 0 1 = - R 1 0`, `(R 0 0)² + (R 1 0)² = 1`). Rotations commute with `JMat`, hence
  `D(RB) = R D(B)`; they preserve `vecNorm` and `det`.
* **A3.** `det(d | zd) = Im(conj d * z d) = |d|² Im z = |d|² sin θ₀`. It is nonzero because
  `z ≠ 1` and `z² ≠ 1` (`zC_pow_ne_one` with `L = 1, 2`).
* **A4.** `det B = |B₁|² + det(B₁, D(B))` gives `|B₁|² ≤ 2|det B| + |D|²`, then
  `|B|² ≤ 6|det B| + 5|D|²` and `|B|⁴ ≤ 108 (1 + g(B))`. With `A = (A P⁻¹) P`:
  `|A| ≤ |A P⁻¹| |P|`. Upper bound: `g(B) ≤ C (1 + |B|⁴)` and `|A P⁻¹| ≤ |A| |P⁻¹|`.
  The exponent in `InGrowthClass 4 …` is `(4 : ℝ≥0∞).toReal = 4` (a real power:
  `ENNReal.toReal_ofNat`, `Real.rpow_ofNat` or `Real.rpow_natCast`).
* **A5.** `W_s(A) = |ℓ A|² + |ℓ A|⁴ + (det A / det P_s - 1)²` with `ℓ A = D(A P_s⁻¹)` linear
  in `A`; `Φ(A, δ) := |ℓ A|² + |ℓ A|⁴ + (δ / det P_s - 1)²` is convex
  (`sq_convex_comb_le`, `pow_four_convex_comb_le` in `Foundations/MatrixBasics.lean`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

/-! ## 1. Norm inequalities for `2 × 2` matrices -/


private lemma matNorm_sq_entries (A : Mat 2 2) :
    matNorm A ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  rw [matNorm_sq]
  simp only [Fin.sum_univ_two]
  ring

/-- Cauchy-Schwarz for the Frobenius inner product. -/
private lemma frob_inner_le (A B : Mat 2 2) :
    A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 ≤
      matNorm A * matNorm B := by
  have hA := matNorm_sq_entries A
  have hB := matNorm_sq_entries B
  have hA0 := matNorm_nonneg A
  have hB0 := matNorm_nonneg B
  set S := A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 with hS
  have hsq : S ^ 2 ≤ (matNorm A * matNorm B) ^ 2 := by
    rw [mul_pow, hA, hB, hS]
    nlinarith [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0), sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0),
      sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0), sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1),
      sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1), sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]
  have hP : 0 ≤ matNorm A * matNorm B := mul_nonneg hA0 hB0
  nlinarith [abs_le_of_sq_le_sq' hsq hP]

theorem matNorm_add_le (A B : Mat 2 2) : matNorm (A + B) ≤ matNorm A + matNorm B := by
  have hAB := matNorm_sq_entries (A + B)
  have hA := matNorm_sq_entries A
  have hB := matNorm_sq_entries B
  have hC := frob_inner_le A B
  have h0 := matNorm_nonneg (A + B)
  have hA0 := matNorm_nonneg A
  have hB0 := matNorm_nonneg B
  simp only [Matrix.add_apply] at hAB
  have hsq : matNorm (A + B) ^ 2 ≤ (matNorm A + matNorm B) ^ 2 := by
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg hA0 hB0)).2

theorem matNorm_sub_le (A B C : Mat 2 2) :
    matNorm (A - C) ≤ matNorm (A - B) + matNorm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact matNorm_add_le _ _

theorem matNorm_mul_le (A B : Mat 2 2) : matNorm (A * B) ≤ matNorm A * matNorm B := by
  have hAB := matNorm_sq_entries (A * B)
  have hA := matNorm_sq_entries A
  have hB := matNorm_sq_entries B
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hAB
  have hsq : matNorm (A * B) ^ 2 ≤ (matNorm A * matNorm B) ^ 2 := by
    rw [mul_pow, hAB, hA, hB]
    nlinarith [sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0), sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
      sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0), sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1),
      sq_nonneg (A 0 0 * B 0 0 + A 0 1 * B 1 0), sq_nonneg (A 1 1),
      mul_nonneg (sq_nonneg (A 0 0)) (sq_nonneg (B 0 0))]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (matNorm_nonneg A) (matNorm_nonneg B))).2

/-! ## 2. Rotations (A1) -/

private lemma re_sq_add_im_sq_of_norm {w : ℂ} (hw : ‖w‖ = 1) : w.re ^ 2 + w.im ^ 2 = 1 := by
  have h := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h
  nlinarith

/-- `SO(2)` consists of the matrices of multiplication by unit complex numbers. -/
theorem isSO2_iff_exists_rotC (R : Mat 2 2) : IsSO2 R ↔ ∃ w : ℂ, ‖w‖ = 1 ∧ R = rotC w := by
  constructor
  · rintro ⟨hT, hdet⟩
    have h00 := congrFun (congrFun hT 0) 0
    have h01 := congrFun (congrFun hT 0) 1
    have h11 := congrFun (congrFun hT 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
    rw [Matrix.det_fin_two] at hdet
    have hsum : (R 0 0 - R 1 1) ^ 2 + (R 0 1 + R 1 0) ^ 2 = 0 := by nlinarith
    have ha : R 1 1 = R 0 0 := by nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
    have hb : R 0 1 = - R 1 0 := by nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
    refine ⟨⟨R 0 0, R 1 0⟩, ?_, ?_⟩
    · have h := Complex.sq_norm (⟨R 0 0, R 1 0⟩ : ℂ)
      rw [Complex.normSq_apply] at h
      simp only at h
      have h' : ‖(⟨R 0 0, R 1 0⟩ : ℂ)‖ ^ 2 = 1 := by rw [h]; nlinarith
      have hn := norm_nonneg (⟨R 0 0, R 1 0⟩ : ℂ)
      nlinarith
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotC, ha, hb]
  · rintro ⟨w, hw, rfl⟩
    have h := re_sq_add_im_sq_of_norm hw
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotC, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
    · rw [Matrix.det_fin_two]
      simp [rotC]
      nlinarith

theorem isSO2_rotC {w : ℂ} (hw : ‖w‖ = 1) : IsSO2 (rotC w) :=
  (isSO2_iff_exists_rotC _).2 ⟨w, hw, rfl⟩

theorem rotC_mul (w v : ℂ) : rotC w * rotC v = rotC (w * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotC, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem rotC_one : rotC 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotC]

/-- `rotC w` acts on columns as multiplication by `w`. -/
theorem matVecMul_rotC_vecC (w v : ℂ) : matVecMul (rotC w) (vecC v) = vecC (w * v) := by
  funext i
  fin_cases i <;>
    simp [matVecMul, rotC, vecC, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem matNorm_rotC_mul {w : ℂ} (hw : ‖w‖ = 1) (A : Mat 2 2) :
    matNorm (rotC w * A) = matNorm A := by
  have h := re_sq_add_im_sq_of_norm hw
  have hsq : matNorm (rotC w * A) ^ 2 = matNorm A ^ 2 := by
    rw [matNorm_sq_entries, matNorm_sq_entries]
    simp [rotC, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * h
  have h1 := matNorm_nonneg (rotC w * A)
  have h2 := matNorm_nonneg A
  nlinarith [sq_nonneg (matNorm (rotC w * A) - matNorm A), sq_nonneg (matNorm (rotC w * A) + matNorm A)]

private lemma vecNorm_matVecMul_rotC {w : ℂ} (hw : ‖w‖ = 1) (v : Vec 2) :
    vecNorm (matVecMul (rotC w) v) = vecNorm v := by
  have h := re_sq_add_im_sq_of_norm hw
  have hsq : vecNorm (matVecMul (rotC w) v) ^ 2 = vecNorm v ^ 2 := by
    rw [vecNorm_sq_two, vecNorm_sq_two]
    simp [rotC, matVecMul, Fin.sum_univ_two]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * h
  have h1 := vecNorm_nonneg (matVecMul (rotC w) v)
  have h2 := vecNorm_nonneg v
  nlinarith [sq_nonneg (vecNorm (matVecMul (rotC w) v) - vecNorm v),
    sq_nonneg (vecNorm (matVecMul (rotC w) v) + vecNorm v)]

private lemma wellResidual_apply_zero (B : Mat 2 2) : wellResidual B 0 = B 0 1 + B 1 0 := by
  simp [wellResidual, matCol, matVecMul, Fin.sum_univ_two]

private lemma wellResidual_apply_one (B : Mat 2 2) : wellResidual B 1 = B 1 1 - B 0 0 := by
  simp [wellResidual, matCol, matVecMul, Fin.sum_univ_two]

theorem wellResidual_rot_mul {R : Mat 2 2} (hR : IsSO2 R) (B : Mat 2 2) :
    wellResidual (R * B) = matVecMul R (wellResidual B) := by
  obtain ⟨w, -, rfl⟩ := (isSO2_iff_exists_rotC R).1 hR
  funext i
  fin_cases i
  · show wellResidual (rotC w * B) 0 = matVecMul (rotC w) (wellResidual B) 0
    rw [wellResidual_apply_zero]
    simp only [matVecMul, Fin.sum_univ_two, wellResidual_apply_zero, wellResidual_apply_one,
      Matrix.mul_apply]
    simp [rotC]
    ring
  · show wellResidual (rotC w * B) 1 = matVecMul (rotC w) (wellResidual B) 1
    rw [wellResidual_apply_one]
    simp only [matVecMul, Fin.sum_univ_two, wellResidual_apply_zero, wellResidual_apply_one,
      Matrix.mul_apply]
    simp [rotC]
    ring

theorem wellDensity_rot_mul {R : Mat 2 2} (hR : IsSO2 R) (B : Mat 2 2) :
    wellDensity (R * B) = wellDensity B := by
  have hdet := hR.2
  obtain ⟨w, hw, rfl⟩ := (isSO2_iff_exists_rotC R).1 hR
  unfold wellDensity
  rw [wellResidual_rot_mul hR, vecNorm_matVecMul_rotC hw, Matrix.det_mul, hdet, one_mul]

/-- Frame indifference of the constituents. -/
theorem twoPhaseW_rot_mul (s : Fin 2) {R : Mat 2 2} (hR : IsSO2 R) (A : Mat 2 2) :
    twoPhaseW s (R * A) = twoPhaseW s A := by
  unfold twoPhaseW
  rw [Matrix.mul_assoc, wellDensity_rot_mul hR]

/-! ## 3. The prototypes (A3) -/

theorem twoPhaseP_eq_protoP (s : Fin 2) : twoPhaseP s = protoP zC s := by
  unfold twoPhaseP protoP dC
  rfl

private lemma zC_re : zC.re = Real.cos (2 * Real.pi * Real.sqrt 2) := by
  unfold zC
  exact Complex.exp_ofReal_mul_I_re _

private lemma zC_im : zC.im = Real.sin (2 * Real.pi * Real.sqrt 2) := by
  unfold zC
  exact Complex.exp_ofReal_mul_I_im _

/-- $\det P_+ = |d|^2 \sin\theta_0$. -/
theorem det_twoPhaseP_zero :
    Matrix.det (twoPhaseP 0) = ‖dC‖ ^ 2 * Real.sin (2 * Real.pi * Real.sqrt 2) := by
  rw [Matrix.det_fin_two, Complex.sq_norm, Complex.normSq_apply, ← zC_im]
  simp [twoPhaseP, Complex.mul_re, Complex.mul_im]
  ring

/-- $\det P_- = -\det P_+$. -/
theorem det_twoPhaseP_one : Matrix.det (twoPhaseP 1) = -Matrix.det (twoPhaseP 0) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [twoPhaseP]

private lemma det_twoPhaseP_zero_ne_zero : Matrix.det (twoPhaseP 0) ≠ 0 := by
  rw [det_twoPhaseP_zero]
  have hz1 : zC ≠ 1 := by
    have := zC_pow_ne_one (L := 1) le_rfl
    simpa using this
  have hz2 : zC ^ 2 ≠ 1 := zC_pow_ne_one (L := 2) (by norm_num)
  have hd : dC ≠ 0 := by
    unfold dC
    exact sub_ne_zero.2 hz1
  refine mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hd)) ?_
  intro hsin
  have hn := re_sq_add_im_sq_of_norm zC_norm
  rw [zC_im, hsin] at hn
  have hre : zC.re = 1 ∨ zC.re = -1 := by
    have : (zC.re - 1) * (zC.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have him : zC.im = 0 := by rw [zC_im, hsin]
  rcases hre with h | h
  · exact hz1 (Complex.ext (by simp [h]) (by simp [him]))
  · have : zC = -1 := Complex.ext (by simp [h]) (by simp [him])
    exact hz2 (by rw [this]; norm_num)

theorem det_twoPhaseP_ne_zero (s : Fin 2) : Matrix.det (twoPhaseP s) ≠ 0 := by
  fin_cases s
  · exact det_twoPhaseP_zero_ne_zero
  · show Matrix.det (twoPhaseP 1) ≠ 0
    rw [det_twoPhaseP_one, neg_ne_zero]
    exact det_twoPhaseP_zero_ne_zero

theorem twoPhaseP_mul_inv (s : Fin 2) : twoPhaseP s * (twoPhaseP s)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_twoPhaseP_ne_zero s))

theorem twoPhaseP_inv_mul (s : Fin 2) : (twoPhaseP s)⁻¹ * twoPhaseP s = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_twoPhaseP_ne_zero s))

private lemma wellDensity_one : wellDensity 1 = 0 := by
  have h : wellResidual (1 : Mat 2 2) = 0 := by
    funext i
    fin_cases i <;> simp [wellResidual, matCol, matVecMul, Fin.sum_univ_two]
  unfold wellDensity
  rw [h, (vecNorm_eq_zero_iff _).2 rfl, Matrix.det_one]
  norm_num

/-- The wells: $W_s(R P_s) = 0$ for every rotation $R$. -/
theorem twoPhaseW_rot_mul_twoPhaseP (s : Fin 2) {R : Mat 2 2} (hR : IsSO2 R) :
    twoPhaseW s (R * twoPhaseP s) = 0 := by
  unfold twoPhaseW
  rw [Matrix.mul_assoc, twoPhaseP_mul_inv, ← wellDensity_one]
  exact wellDensity_rot_mul hR 1

/-! ## 4. Growth, continuity, polyconvexity (A4, A5) -/

private lemma vecNorm_wellResidual_sq (B : Mat 2 2) :
    vecNorm (wellResidual B) ^ 2 = (B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2 := by
  rw [vecNorm_sq_two]
  simp [wellResidual, matCol, matVecMul, Fin.sum_univ_two]

private lemma wellDensity_eq (B : Mat 2 2) :
    wellDensity B = ((B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2) +
      ((B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2) ^ 2 +
      (B 0 0 * B 1 1 - B 0 1 * B 1 0 - 1) ^ 2 := by
  unfold wellDensity
  rw [Matrix.det_fin_two, show vecNorm (wellResidual B) ^ 4 =
    (vecNorm (wellResidual B) ^ 2) ^ 2 by ring, vecNorm_wellResidual_sq]

theorem wellDensity_nonneg (B : Mat 2 2) : 0 ≤ wellDensity B := by
  unfold wellDensity
  positivity

theorem continuous_wellDensity : Continuous wellDensity := by
  have hc : ∀ i j : Fin 2, Continuous fun B : Mat 2 2 => B i j :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  have h : wellDensity = fun B : Mat 2 2 => ((B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2) +
      ((B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2) ^ 2 +
      (B 0 0 * B 1 1 - B 0 1 * B 1 0 - 1) ^ 2 := funext wellDensity_eq
  rw [h]
  have h00 := hc 0 0
  have h01 := hc 0 1
  have h10 := hc 1 0
  have h11 := hc 1 1
  fun_prop

theorem continuous_twoPhaseW (s : Fin 2) : Continuous (twoPhaseW s) := by
  unfold twoPhaseW
  exact continuous_wellDensity.comp (continuous_id.matrix_mul continuous_const)

/-- $|B|^4 \le 108\,(1 + g(B))$. -/
theorem matNorm_pow_four_le_wellDensity (B : Mat 2 2) :
    matNorm B ^ 4 ≤ 108 * (1 + wellDensity B) := by
  rw [wellDensity_eq, show matNorm B ^ 4 = (matNorm B ^ 2) ^ 2 by ring, matNorm_sq_entries]
  set E := (B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2 with hE
  set δ := B 0 0 * B 1 1 - B 0 1 * B 1 0 with hδ
  have hN : B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2 = 2 * δ + E := by
    rw [hE, hδ]; ring
  rw [hN]
  have hE0 : 0 ≤ E := by positivity
  nlinarith [sq_nonneg (δ - E), sq_nonneg (δ - 2), sq_nonneg E, sq_nonneg (δ - 1)]

/-- $g(B) \le 8\,(1 + |B|^4)$. -/
theorem wellDensity_le_matNorm_pow_four (B : Mat 2 2) :
    wellDensity B ≤ 8 * (1 + matNorm B ^ 4) := by
  rw [wellDensity_eq, show matNorm B ^ 4 = (matNorm B ^ 2) ^ 2 by ring, matNorm_sq_entries]
  set N := B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2 with hN
  set E := (B 0 1 + B 1 0) ^ 2 + (B 1 1 - B 0 0) ^ 2 with hE
  set δ := B 0 0 * B 1 1 - B 0 1 * B 1 0 with hδ
  have hNE : N = 2 * δ + E := by rw [hN, hE, hδ]; ring
  have hE0 : 0 ≤ E := by positivity
  have h1 : 0 ≤ N + 2 * δ := by
    have : N + 2 * δ = (B 0 0 + B 1 1) ^ 2 + (B 0 1 - B 1 0) ^ 2 := by rw [hN, hδ]; ring
    rw [this]; positivity
  have h2 : 0 ≤ N - 2 * δ := by linarith
  have hE2 : E ≤ 2 * N := by linarith
  have hEsq : E ^ 2 ≤ 4 * N ^ 2 := by nlinarith
  have hδsq : 4 * δ ^ 2 ≤ N ^ 2 := by nlinarith [mul_nonneg h1 h2]
  nlinarith [sq_nonneg (N - 1), sq_nonneg (δ + 1)]

private lemma pow_four_le_of_le_mul {x y z : ℝ} (hx : 0 ≤ x)
    (h : x ≤ y * z) : x ^ 4 ≤ y ^ 4 * z ^ 4 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ hx h 4

/-- The two constituents belong to one class $\mathcal{F}(\alpha, 4)$. -/
theorem exists_inGrowthClass_twoPhaseW :
    ∃ α₁ α₂ α₃ : ℝ, ∀ s : Fin 2, InGrowthClass 4 α₁ α₂ α₃ (twoPhaseW s) := by
  set K : ℝ := matNorm (twoPhaseP 0) ^ 4 + matNorm (twoPhaseP 1) ^ 4 + 1 with hK
  set M : ℝ := matNorm (twoPhaseP 0)⁻¹ ^ 4 + matNorm (twoPhaseP 1)⁻¹ ^ 4 with hM
  have hK0 : 0 < K := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hPK : ∀ s : Fin 2, matNorm (twoPhaseP s) ^ 4 ≤ K := by
    intro s
    have a := pow_nonneg (matNorm_nonneg (twoPhaseP 0)) 4
    have b := pow_nonneg (matNorm_nonneg (twoPhaseP 1)) 4
    fin_cases s
    · show matNorm (twoPhaseP 0) ^ 4 ≤ K
      linarith
    · show matNorm (twoPhaseP 1) ^ 4 ≤ K
      linarith
  have hPM : ∀ s : Fin 2, matNorm (twoPhaseP s)⁻¹ ^ 4 ≤ M := by
    intro s
    have a := pow_nonneg (matNorm_nonneg (twoPhaseP 0)⁻¹) 4
    have b := pow_nonneg (matNorm_nonneg (twoPhaseP 1)⁻¹) 4
    fin_cases s
    · show matNorm (twoPhaseP 0)⁻¹ ^ 4 ≤ M
      linarith
    · show matNorm (twoPhaseP 1)⁻¹ ^ 4 ≤ M
      linarith
  refine ⟨1 / (108 * K), 1, 8 * (1 + M), fun s => ?_⟩
  refine ⟨by positivity, one_pos, by positivity, continuous_twoPhaseW s, fun A => ?_⟩
  have h4 : matNorm A ^ (4 : ℝ≥0∞).toReal = matNorm A ^ 4 := by
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [h4]
  have hW0 : 0 ≤ twoPhaseW s A := wellDensity_nonneg _
  refine ⟨hW0, ?_, ?_⟩
  · -- lower bound
    have hA : matNorm A ≤ matNorm (A * (twoPhaseP s)⁻¹) * matNorm (twoPhaseP s) := by
      have := matNorm_mul_le (A * (twoPhaseP s)⁻¹) (twoPhaseP s)
      rwa [Matrix.mul_assoc, twoPhaseP_inv_mul, Matrix.mul_one] at this
    have h1 := pow_four_le_of_le_mul (matNorm_nonneg _) hA
    have h2 := matNorm_pow_four_le_wellDensity (A * (twoPhaseP s)⁻¹)
    have h3 := hPK s
    have hP4 := pow_nonneg (matNorm_nonneg (twoPhaseP s)) 4
    have hB4 := pow_nonneg (matNorm_nonneg (A * (twoPhaseP s)⁻¹)) 4
    have hW : twoPhaseW s A = wellDensity (A * (twoPhaseP s)⁻¹) := rfl
    have key : matNorm A ^ 4 ≤ 108 * K * (1 + twoPhaseW s A) := by
      rw [hW]
      calc matNorm A ^ 4 ≤ matNorm (A * (twoPhaseP s)⁻¹) ^ 4 * matNorm (twoPhaseP s) ^ 4 := h1
        _ ≤ (108 * (1 + wellDensity (A * (twoPhaseP s)⁻¹))) * K :=
          mul_le_mul h2 h3 hP4 (by positivity)
        _ = 108 * K * (1 + wellDensity (A * (twoPhaseP s)⁻¹)) := by ring
    have hpos : 0 < 108 * K := by positivity
    have : 1 / (108 * K) * matNorm A ^ 4 ≤ 1 + twoPhaseW s A := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
      linarith
    linarith
  · -- upper bound
    have hB : matNorm (A * (twoPhaseP s)⁻¹) ≤ matNorm A * matNorm (twoPhaseP s)⁻¹ :=
      matNorm_mul_le _ _
    have h1 := pow_four_le_of_le_mul (matNorm_nonneg _) hB
    have h2 := wellDensity_le_matNorm_pow_four (A * (twoPhaseP s)⁻¹)
    have h3 := hPM s
    have hA4 := pow_nonneg (matNorm_nonneg A) 4
    have hW : twoPhaseW s A = wellDensity (A * (twoPhaseP s)⁻¹) := rfl
    rw [hW]
    have h5 : matNorm A ^ 4 * matNorm (twoPhaseP s)⁻¹ ^ 4 ≤ matNorm A ^ 4 * M :=
      mul_le_mul_of_nonneg_left h3 hA4
    nlinarith

private lemma wellResidual_comb (θ μ : ℝ) (X Y : Mat 2 2) :
    wellResidual (θ • X + μ • Y) = θ • wellResidual X + μ • wellResidual Y := by
  funext i
  fin_cases i <;> simp [wellResidual, matCol, matVecMul, Fin.sum_univ_two] <;> ring

private lemma vecNorm_sq_convex (v w : Vec 2) {θ μ : ℝ} (hθ : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hsum : θ + μ = 1) :
    vecNorm (θ • v + μ • w) ^ 2 ≤ θ * vecNorm v ^ 2 + μ * vecNorm w ^ 2 := by
  rw [vecNorm_sq_two, vecNorm_sq_two, vecNorm_sq_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [sq_convex_comb_le (A := v 0) (B := w 0) hθ hμ hsum,
    sq_convex_comb_le (A := v 1) (B := w 1) hθ hμ hsum]

private lemma vecNorm_four_convex (v w : Vec 2) {θ μ : ℝ} (hθ : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hsum : θ + μ = 1) :
    vecNorm (θ • v + μ • w) ^ 4 ≤ θ * vecNorm v ^ 4 + μ * vecNorm w ^ 4 := by
  have h1 := vecNorm_sq_convex v w hθ hμ hsum
  have h2 : (vecNorm (θ • v + μ • w) ^ 2) ^ 2 ≤ (θ * vecNorm v ^ 2 + μ * vecNorm w ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 := sq_convex_comb_le (A := vecNorm v ^ 2) (B := vecNorm w ^ 2) hθ hμ hsum
  calc vecNorm (θ • v + μ • w) ^ 4 = (vecNorm (θ • v + μ • w) ^ 2) ^ 2 := by ring
    _ ≤ θ * (vecNorm v ^ 2) ^ 2 + μ * (vecNorm w ^ 2) ^ 2 := h2.trans h3
    _ = θ * vecNorm v ^ 4 + μ * vecNorm w ^ 4 := by ring

/-- The constituents are polyconvex. -/
theorem isPolyconvex2D_twoPhaseW (s : Fin 2) : IsPolyconvex2D (twoPhaseW s) := by
  set Q := (twoPhaseP s)⁻¹ with hQ
  set c := Matrix.det Q with hc
  refine ⟨fun p => vecNorm (wellResidual (p.1 * Q)) ^ 2 + vecNorm (wellResidual (p.1 * Q)) ^ 4 +
    (p.2 * c - 1) ^ 2, ?_, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, wellResidual_comb]
    have e1 := vecNorm_sq_convex (wellResidual (x.1 * Q)) (wellResidual (y.1 * Q)) ha hb hab
    have e2 := vecNorm_four_convex (wellResidual (x.1 * Q)) (wellResidual (y.1 * Q)) ha hb hab
    have e3 := sq_convex_comb_le (A := x.2 * c - 1) (B := y.2 * c - 1) ha hb hab
    have e4 : (a * x.2 + b * y.2) * c - 1 = a * (x.2 * c - 1) + b * (y.2 * c - 1) := by
      have : a * (x.2 * c - 1) + b * (y.2 * c - 1) = (a * x.2 + b * y.2) * c - (a + b) := by ring
      rw [this, hab]
    rw [e4]
    nlinarith
  · intro A
    show wellDensity (A * Q) = _
    unfold wellDensity
    rw [Matrix.det_mul]

end GClosure.Example
