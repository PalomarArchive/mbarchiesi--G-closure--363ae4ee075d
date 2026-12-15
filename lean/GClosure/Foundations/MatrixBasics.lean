module

public import GClosure.Foundations.TorusSlicing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Vectors, matrices and their Euclidean norms

Basic objects used throughout the formalisation: the matrix space `Mat m n`,
the Euclidean norm `vecNorm` on `Vec m`, the Frobenius norm `matNorm`, the
matrix-vector product `matVecMul`, columns `matCol`, periodicity of functions
on the supercell lattice, planar polyconvexity `IsPolyconvex2D`, the quarter
turn `JMat`, the determinant of two columns `detCols`, and elementary convexity
inequalities for squares and fourth powers.

This file contains no object of any particular example.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Foundations

/-! ## 1. Matrix Space, Norms, and Periodicity -/

/-- Matrix space $\mathbb{R}^{m\times n}$, represented as `Matrix (Fin m) (Fin n) ℝ`. -/
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- Euclidean norm $|v| = \bigl(\sum_{i=1}^m |v_i|^2\bigr)^{1/2}$ on $\mathbb{R}^m$. -/
noncomputable def vecNorm {m : ℕ} (v : Vec m) : ℝ :=
  Real.sqrt (∑ i : Fin m, (v i) ^ 2)

/-- Euclidean (Frobenius) norm $|\xi| = \bigl(\sum_{i,j} |\xi_{ij}|^2\bigr)^{1/2}$ on $\mathbb{R}^{m\times n}$. -/
noncomputable def matNorm {m n : ℕ} (ξ : Mat m n) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (ξ i j) ^ 2)

/-- Action of a matrix $\xi \in \mathbb{R}^{m\times n}$ on a vector $x \in \mathbb{R}^n$. -/
def matVecMul {m n : ℕ} (ξ : Mat m n) (x : Vec n) : Vec m :=
  fun i => ∑ j : Fin n, ξ i j * x j

/-- The $j$-th column of a matrix $A \in \mathbb{R}^{m\times n}$ as a vector in $\mathbb{R}^m$. -/
def matCol {m n : ℕ} (A : Mat m n) (j : Fin n) : Vec m :=
  fun i => A i j

/-- Periodicity of $g : \mathbb{R}^n \to \alpha$ with integer period $j$ in every coordinate direction. -/
def IsPeriodicOnSupercell {n : ℕ} {α : Type*} (j : ℕ) (g : Vec n → α) : Prop :=
  ∀ (x : Vec n) (i : Fin n), g (x + Pi.single i (j : ℝ)) = g x

/-- Unit periodicity ($Q$-periodicity) of $g : \mathbb{R}^n \to \alpha$. -/
def IsUnitPeriodic {n : ℕ} {α : Type*} (g : Vec n → α) : Prop :=
  IsPeriodicOnSupercell 1 g

/-- A $2\times 2$ matrix density $g : \mathbb{R}^{2\times 2} \to \mathbb{R}$ is polyconvex if there
exists a convex function $\Phi : \mathbb{R}^{2\times 2} \times \mathbb{R} \to \mathbb{R}$ such that
$g(A) = \Phi(A, \det A)$ for all $A \in \mathbb{R}^{2\times 2}$. -/
def IsPolyconvex2D (g : Mat 2 2 → ℝ) : Prop :=
  ∃ Φ : (Mat 2 2 × ℝ) → ℝ, ConvexOn ℝ Set.univ Φ ∧ ∀ A : Mat 2 2, g A = Φ (A, Matrix.det A)

/-! ## 2. Basic Properties of `vecNorm` and `matNorm` -/

lemma vecNorm_nonneg {m : ℕ} (v : Vec m) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_sq {m : ℕ} (v : Vec m) :
    (vecNorm v) ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  unfold vecNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))

lemma vecNorm_sq_two (v : Vec 2) :
    (vecNorm v) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [vecNorm_sq, Fin.sum_univ_two]

lemma vecNorm_pow_four_two (v : Vec 2) :
    (vecNorm v) ^ 4 = ((v 0) ^ 2 + (v 1) ^ 2) ^ 2 := by
  calc
    (vecNorm v) ^ 4 = ((vecNorm v) ^ 2) ^ 2 := by ring
    _ = ((v 0) ^ 2 + (v 1) ^ 2) ^ 2 := by rw [vecNorm_sq_two]

lemma vecNorm_eq_zero_iff {m : ℕ} (v : Vec m) :
    vecNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin m, (v i) ^ 2 = 0 := by
      rw [← vecNorm_sq, h, sq_eq_zero_iff]
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin m)), (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp hsq
    ext i
    exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  · rintro rfl
    simp [vecNorm]

lemma vecNorm_smul {m : ℕ} (c : ℝ) (v : Vec m) :
    vecNorm (c • v) = |c| * vecNorm v := by
  unfold vecNorm
  have hsum : (∑ i : Fin m, (c * v i) ^ 2) = c ^ 2 * ∑ i : Fin m, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  change Real.sqrt (∑ i : Fin m, (c * v i) ^ 2) = |c| * Real.sqrt (∑ i : Fin m, (v i) ^ 2)
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma matNorm_nonneg {m n : ℕ} (ξ : Mat m n) : 0 ≤ matNorm ξ :=
  Real.sqrt_nonneg _

lemma matNorm_sq {m n : ℕ} (ξ : Mat m n) :
    (matNorm ξ) ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (ξ i j) ^ 2 := by
  unfold matNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (ξ i j))

lemma matNorm_sq_two (A : Mat 2 2) :
    (matNorm A) ^ 2 = (vecNorm (matCol A 0)) ^ 2 + (vecNorm (matCol A 1)) ^ 2 := by
  rw [matNorm_sq, vecNorm_sq_two, vecNorm_sq_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [matCol]
  ring

/-! ## 3. The quarter turn -/

/-- The quarter-turn rotation matrix $\mathbb{J} = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def JMat : Mat 2 2 :=
  !![0, -1; 1, 0]

/-! ## 4. Elementary identities for the quarter turn -/

@[simp] lemma JMat_apply_00 : JMat 0 0 = 0 := rfl
@[simp] lemma JMat_apply_01 : JMat 0 1 = -1 := rfl
@[simp] lemma JMat_apply_10 : JMat 1 0 = 1 := rfl
@[simp] lemma JMat_apply_11 : JMat 1 1 = 0 := rfl

lemma matVecMul_JMat_apply_0 (v : Vec 2) :
    matVecMul JMat v 0 = - v 1 := by
  simp [matVecMul, Fin.sum_univ_two]

lemma matVecMul_JMat_apply_1 (v : Vec 2) :
    matVecMul JMat v 1 = v 0 := by
  simp [matVecMul, Fin.sum_univ_two]

lemma vecNorm_sq_JMat_mul (v : Vec 2) :
    (vecNorm (matVecMul JMat v)) ^ 2 = (vecNorm v) ^ 2 := by
  rw [vecNorm_sq_two, vecNorm_sq_two, matVecMul_JMat_apply_0, matVecMul_JMat_apply_1]
  ring

lemma vecNorm_JMat_mul (v : Vec 2) :
    vecNorm (matVecMul JMat v) = vecNorm v := by
  have h := congrArg Real.sqrt (vecNorm_sq_JMat_mul v)
  rwa [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_sq (vecNorm_nonneg _)] at h


/-! ## 5. Determinant of two columns -/

/-- Determinant of a $2\times 2$ matrix expressed in terms of its two columns $u, v \in \mathbb{R}^2$. -/
def detCols (u v : Vec 2) : ℝ :=
  u 0 * v 1 - v 0 * u 1

lemma det_eq_detCols (A : Mat 2 2) :
    Matrix.det A = detCols (matCol A 0) (matCol A 1) := by
  rw [Matrix.det_fin_two]
  simp [detCols, matCol]

lemma detCols_JMat_self (v : Vec 2) :
    detCols (matVecMul JMat v) v = - (vecNorm v) ^ 2 := by
  rw [detCols, matVecMul_JMat_apply_0, matVecMul_JMat_apply_1, vecNorm_sq_two]
  ring

lemma abs_detCols_le (u v : Vec 2) :
    |detCols u v| ≤ vecNorm u * vecNorm v := by
  have h_nonneg : 0 ≤ vecNorm u * vecNorm v := mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq h_nonneg]
  apply Real.sqrt_le_sqrt
  rw [sq_abs, mul_pow, vecNorm_sq_two, vecNorm_sq_two, detCols]
  have hlagrange :
      ((u 0) ^ 2 + (u 1) ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) - (u 0 * v 1 - v 0 * u 1) ^ 2 =
        (u 0 * v 0 + u 1 * v 1) ^ 2 := by ring
  linarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]

/-! ## 6. Convexity inequalities -/

lemma vecNorm_add_le_two (u v : Vec 2) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have h_rhs : 0 ≤ vecNorm u + vecNorm v := add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
  rw [← Real.sqrt_sq (vecNorm_nonneg (u + v)), ← Real.sqrt_sq h_rhs]
  apply Real.sqrt_le_sqrt
  have h_cs : u 0 * v 0 + u 1 * v 1 ≤ vecNorm u * vecNorm v := by
    by_cases hneg : u 0 * v 0 + u 1 * v 1 ≤ 0
    · exact le_trans hneg (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))
    · have hpos : 0 < u 0 * v 0 + u 1 * v 1 := not_le.mp hneg
      rw [← Real.sqrt_sq (le_of_lt hpos),
        ← Real.sqrt_sq (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, vecNorm_sq_two, vecNorm_sq_two]
      have hlag : ((u 0) ^ 2 + (u 1) ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) -
          (u 0 * v 0 + u 1 * v 1) ^ 2 = (u 0 * v 1 - u 1 * v 0) ^ 2 := by ring
      linarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  have h_expand :
      (vecNorm u + vecNorm v) ^ 2 - (vecNorm (u + v)) ^ 2 =
        2 * (vecNorm u * vecNorm v - (u 0 * v 0 + u 1 * v 1)) := by
    calc
      (vecNorm u + vecNorm v) ^ 2 - (vecNorm (u + v)) ^ 2
        = (vecNorm u) ^ 2 + (vecNorm v) ^ 2 + 2 * (vecNorm u * vecNorm v) - (vecNorm (u + v)) ^ 2 := by ring
      _ = ((u 0) ^ 2 + (u 1) ^ 2) + ((v 0) ^ 2 + (v 1) ^ 2) +
            2 * (vecNorm u * vecNorm v) - ((u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2) := by
          rw [vecNorm_sq_two u, vecNorm_sq_two v, vecNorm_sq_two (u + v)]
          rfl
      _ = 2 * (vecNorm u * vecNorm v - (u 0 * v 0 + u 1 * v 1)) := by ring
  linarith

lemma sq_convex_comb_le {A B θ μ : ℝ} (hθ : 0 ≤ θ) (hμ : 0 ≤ μ) (hsum : θ + μ = 1) :
    (θ * A + μ * B) ^ 2 ≤ θ * A ^ 2 + μ * B ^ 2 := by
  have hdiff : θ * A ^ 2 + μ * B ^ 2 - (θ * A + μ * B) ^ 2 =
      θ * μ * (A - B) ^ 2 := by
    calc
      θ * A ^ 2 + μ * B ^ 2 - (θ * A + μ * B) ^ 2
        = (θ + μ) * (θ * A ^ 2 + μ * B ^ 2) - (θ * A + μ * B) ^ 2 := by rw [hsum, one_mul]
      _ = θ * μ * (A - B) ^ 2 := by ring
  have hnonneg : 0 ≤ θ * μ * (A - B) ^ 2 :=
    mul_nonneg (mul_nonneg hθ hμ) (sq_nonneg (A - B))
  linarith

lemma pow_four_convex_comb_le {A B θ μ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hμ : 0 ≤ μ) (hsum : θ + μ = 1) :
    (θ * A + μ * B) ^ 4 ≤ θ * A ^ 4 + μ * B ^ 4 := by
  have h1 : 0 ≤ θ * A + μ * B := add_nonneg (mul_nonneg hθ hA) (mul_nonneg hμ hB)
  have h2 : (θ * A + μ * B) ^ 2 ≤ θ * A ^ 2 + μ * B ^ 2 :=
    sq_convex_comb_le hθ hμ hsum
  have h3 : ((θ * A + μ * B) ^ 2) ^ 2 ≤ (θ * A ^ 2 + μ * B ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h2 2
  have h4 : (θ * A ^ 2 + μ * B ^ 2) ^ 2 ≤ θ * (A ^ 2) ^ 2 + μ * (B ^ 2) ^ 2 :=
    sq_convex_comb_le hθ hμ hsum
  calc
    (θ * A + μ * B) ^ 4 = ((θ * A + μ * B) ^ 2) ^ 2 := by ring
    _ ≤ θ * (A ^ 2) ^ 2 + μ * (B ^ 2) ^ 2 := le_trans h3 h4
    _ = θ * A ^ 4 + μ * B ^ 4 := by ring

end GClosure.Foundations
