module

public import GClosure.Example.ExactRigidity

@[expose] public section

/-!
# Planar rotation estimates in complex coordinates

The squared Frobenius norm is the sum of the squared norms of the complex columns.
This relates matrix distance to the rotations to the Cauchy–Riemann defect
and to the difference between the norm of the first column and one.
-/

open MeasureTheory Filter
open scoped Matrix

namespace GClosure.Example

open GClosure.Foundations
open Complex (I)

private theorem columnC_re (A : Mat 2 2) (j : Fin 2) : (columnC A j).re = A 0 j := by
  simp [columnC, Complex.mul_re]

private theorem columnC_im (A : Mat 2 2) (j : Fin 2) : (columnC A j).im = A 1 j := by
  simp [columnC, Complex.mul_im]

private theorem columnC_sub (A B : Mat 2 2) (j : Fin 2) :
    columnC (A - B) j = columnC A j - columnC B j := by
  apply Complex.ext <;> simp [columnC_re, columnC_im]

private theorem columnC_rotC_zero (c : ℂ) : columnC (rotC c) 0 = c := by
  apply Complex.ext <;> simp [columnC_re, columnC_im, rotC]

private theorem columnC_rotC_one (c : ℂ) : columnC (rotC c) 1 = I * c := by
  apply Complex.ext <;> simp [columnC_re, columnC_im, rotC, Complex.mul_re, Complex.mul_im]

private theorem matNorm_sq_eq_columnC (A : Mat 2 2) :
    matNorm A ^ 2 = ‖columnC A 0‖ ^ 2 + ‖columnC A 1‖ ^ 2 := by
  rw [matNorm_sq_two, vecNorm_sq_two, vecNorm_sq_two, Complex.sq_norm, Complex.sq_norm]
  simp [matCol, Complex.normSq_apply, columnC_re, columnC_im, pow_two]

private theorem norm_columnC_le_matNorm (A : Mat 2 2) (j : Fin 2) :
    ‖columnC A j‖ ≤ matNorm A := by
  apply (sq_le_sq₀ (norm_nonneg _) (matNorm_nonneg _)).mp
  rw [matNorm_sq_eq_columnC]
  fin_cases j
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- The Cauchy–Riemann defect of a matrix is at most twice its distance to the rotations. -/
theorem norm_cr_le_distSO2 (A : Mat 2 2) :
    ‖columnC A 0 + I * columnC A 1‖ ≤ 2 * distSO2 A := by
  obtain ⟨R, hR, hdist⟩ := exists_isSO2_distSO2_eq A
  have hzero := (isSO2_columnC hR).1
  have heq : columnC A 0 + I * columnC A 1 = columnC (A - R) 0 + I * columnC (A - R) 1 := by
    simp only [columnC_sub]
    linear_combination hzero
  rw [heq, hdist]
  calc
    ‖columnC (A - R) 0 + I * columnC (A - R) 1‖
        ≤ ‖columnC (A - R) 0‖ + ‖I * columnC (A - R) 1‖ := norm_add_le _ _
    _ ≤ matNorm (A - R) + matNorm (A - R) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact add_le_add (norm_columnC_le_matNorm _ 0) (norm_columnC_le_matNorm _ 1)
    _ = 2 * matNorm (A - R) := by ring

/-- The first column's norm differs from one by at most the distance to the rotations. -/
theorem abs_norm_sub_one_le_distSO2 (A : Mat 2 2) :
    |‖columnC A 0‖ - 1| ≤ distSO2 A := by
  obtain ⟨R, hR, hdist⟩ := exists_isSO2_distSO2_eq A
  rw [hdist, ← (isSO2_columnC hR).2.1]
  calc
    |‖columnC A 0‖ - ‖columnC R 0‖| ≤ ‖columnC A 0 - columnC R 0‖ := by
      simpa only [dist_eq_norm, sub_zero] using abs_dist_sub_le (columnC A 0) (columnC R 0) 0
    _ = ‖columnC (A - R) 0‖ := by rw [columnC_sub]
    _ ≤ matNorm (A - R) := norm_columnC_le_matNorm _ _

/-- The squared matrix error is controlled by the first-column error and the Cauchy–Riemann
defect. -/
theorem matNorm_sub_rotC_sq_le (A : Mat 2 2) (c : ℂ) :
    matNorm (A - rotC c) ^ 2 ≤ 3 * ‖columnC A 0 - c‖ ^ 2 +
      2 * ‖columnC A 0 + I * columnC A 1‖ ^ 2 := by
  let e := columnC A 0 - c
  let d := columnC A 0 + I * columnC A 1
  have heq : I * (columnC A 1 - I * c) = d - e := by
    rw [mul_sub, ← mul_assoc, Complex.I_mul_I]
    dsimp [e, d]
    ring
  have hy : ‖columnC A 1 - I * c‖ = ‖d - e‖ := by
    rw [← heq, norm_mul, Complex.norm_I, one_mul]
  rw [matNorm_sq_eq_columnC]
  simp only [columnC_sub, columnC_rotC_zero, columnC_rotC_one, hy]
  change ‖e‖ ^ 2 + ‖d - e‖ ^ 2 ≤ 3 * ‖e‖ ^ 2 + 2 * ‖d‖ ^ 2
  have hsq := pow_le_pow_left₀ (norm_nonneg (d - e)) (norm_sub_le d e) 2
  nlinarith [sq_nonneg (‖d‖ - ‖e‖)]

/-- On a finite-measure domain, square-integrable columns give square-integrable distance to
the rotations. -/
theorem integrable_sq_distSO2 {V : Set ℂ} [IsFiniteMeasure (volume.restrict V)]
    {A : ℂ → Mat 2 2} (hx : MemLp (fun z ↦ columnC (A z) 0) 2 (volume.restrict V))
    (hy : MemLp (fun z ↦ columnC (A z) 1) 2 (volume.restrict V)) :
    IntegrableOn (fun z ↦ distSO2 (A z) ^ 2) V := by
  have hcol (j : Fin 2) : AEMeasurable (fun z ↦ columnC (A z) j) (volume.restrict V) := by
    fin_cases j
    · exact hx.aemeasurable
    · exact hy.aemeasurable
  have hentry (j : Fin 2) :
      ∀ i : Fin 2, AEMeasurable (fun z ↦ A z i j) (volume.restrict V) := by
    have hre : AEMeasurable (fun z ↦ (columnC (A z) j).re) (volume.restrict V) :=
      Complex.continuous_re.measurable.comp_aemeasurable (hcol j)
    have him : AEMeasurable (fun z ↦ (columnC (A z) j).im) (volume.restrict V) :=
      Complex.continuous_im.measurable.comp_aemeasurable (hcol j)
    rw [Fin.forall_fin_two]
    constructor
    · simpa only [columnC_re] using hre
    · simpa only [columnC_im] using him
  have hA : AEMeasurable (fun z i j ↦ A z i j) (volume.restrict V) :=
    .of_eval fun i ↦ .of_eval fun j ↦ hentry j i
  have hcont : Continuous (fun B : Fin 2 → Fin 2 → ℝ ↦ distSO2 (Matrix.of B) ^ 2) :=
    (continuous_distSO2.comp continuous_id.matrixOf).pow 2
  have hx' := ((hx.sub (memLp_const (1 : ℂ))).norm).integrable_sq
  have hy' := ((hy.sub (memLp_const I)).norm).integrable_sq
  refine (hx'.add hy').mono_nonneg (hcont.measurable.comp_aemeasurable hA).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun z ↦ ?_)
  calc
    distSO2 (A z) ^ 2 ≤ matNorm (A z - rotC 1) ^ 2 :=
      pow_le_pow_left₀ (distSO2_nonneg _) (distSO2_le (isSO2_rotC (w := 1) (by simp)) _) 2
    _ = _ := by
      simp only [matNorm_sq_eq_columnC, columnC_sub, columnC_rotC_zero, columnC_rotC_one,
        mul_one, Pi.add_apply, Pi.sub_apply]

end GClosure.Example
