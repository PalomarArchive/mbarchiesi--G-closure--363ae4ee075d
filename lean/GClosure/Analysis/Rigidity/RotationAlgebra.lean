module

public import GClosure.Foundations.Quasiconvexity
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open GClosure.Foundations Complex
namespace GClosure.Analysis.Rigidity

/-- A genuine planar rotation satisfies Cauchy–Riemann entry identities. -/
theorem IsSO2.cauchyRiemann {A : Mat 2 2} (hA : IsSO2 A) :
    A 0 0 = A 1 1 ∧ A 1 0 = -A 0 1 := by
  have h00 := congrFun (congrFun hA.1 0) 0
  have h11 := congrFun (congrFun hA.1 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.one_apply_eq] at h00 h11
  have hdet := hA.2
  rw [Matrix.det_fin_two] at hdet
  have hs : (A 0 0 - A 1 1) ^ 2 + (A 1 0 + A 0 1) ^ 2 = 0 := by
    nlinarith
  constructor
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 1 0 + A 0 1)]
  · have hh : (A 1 0 + A 0 1) ^ 2 = 0 := by
      linarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 1 0 + A 0 1)]
    have hz := sq_eq_zero_iff.mp hh
    linarith

/-- The complex number represented by a rotation's first column has unit norm. -/
theorem IsSO2.norm_firstColumn {A : Mat 2 2} (hA : IsSO2 A) :
    ‖(A 0 0 : ℂ) + I * (A 1 0 : ℂ)‖ = 1 := by
  have h00 := congrFun (congrFun hA.1 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.one_apply_eq] at h00
  have hs : ‖(A 0 0 : ℂ) + I * (A 1 0 : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq, h00]
  nlinarith [norm_nonneg ((A 0 0 : ℂ) + I * (A 1 0 : ℂ))]

end GClosure.Analysis.Rigidity
