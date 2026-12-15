module

public import GClosure.Foundations.MatrixBasics
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# Supercell volume, planar rotations and quasiconvexity

Volume of the open supercell, irrationality of `√2 · L` for a positive integer
`L`, the predicate `IsSO2`, linearity of `matVecMul`, the gradient matrix of a
map, Lipschitz test maps vanishing outside the unit cube, quasiconvexity, the
quasiconvex envelope and its elementary lower bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Foundations

/-! ## 1. Volume of the Open Supercell `supercellOpen n L` -/

/-- The open supercell `supercellOpen n L` equals `Set.pi Set.univ (fun _ => Set.Ioo 0 L)`. -/
lemma supercellOpen_eq_univ_pi (n : ℕ) (L : ℝ) :
    supercellOpen n L = Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) L) := by
  ext x
  simp [supercellOpen]

/-- Volume of the open supercell $(0, L)^n$ for $0 \le L$:
$\operatorname{vol}((0, L)^n) = \operatorname{ofReal}(L)^n$. -/
lemma volume_supercellOpen (n : ℕ) {L : ℝ} (_hL : 0 ≤ L) :
    volume (supercellOpen n L) = (ENNReal.ofReal L) ^ n := by
  rw [supercellOpen_eq_univ_pi]
  change Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
    (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) L)) = (ENNReal.ofReal L) ^ n
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo, sub_zero]

/-- Real volume of the open supercell $(0, L)^n$ for $0 \le L$:
$(\operatorname{vol}((0, L)^n)).\mathrm{toReal} = L^n$. -/
lemma volume_toReal_supercellOpen (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (volume (supercellOpen n L)).toReal = L ^ n := by
  rw [volume_supercellOpen n hL, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL]

/-- Real volume of the open unit cube $Q = (0, 1)^n$ is $1$. -/
lemma volume_toReal_unitCube (n : ℕ) :
    (volume (supercellOpen n 1)).toReal = 1 := by
  rw [volume_toReal_supercellOpen n (by norm_num), one_pow]


/-! ## 2. Irrationality of $\sqrt{2}\,L$ -/

/-- For every integer $L \ge 1$ and every $k \in \mathbb{Z}$, $\sqrt{2}\,L \ne k$. -/
theorem sqrt_two_mul_nat_ne_int {L : ℕ} (hL : 1 ≤ L) (k : ℤ) :
    Real.sqrt 2 * (L : ℝ) ≠ (k : ℝ) := by
  intro h
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast ( Nat.succ_le_iff.mp hL )
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have h_eq : Real.sqrt 2 = ((k : ℚ) / (L : ℚ) : ℚ) := by
    push_cast
    exact (eq_div_iff hL_ne).mpr h
  exact irrational_sqrt_two ⟨(k : ℚ) / (L : ℚ), h_eq.symm⟩

/-! ## 3. Planar rotations and linearity of `matVecMul` -/

/-- A $2\times 2$ matrix $R$ belongs to $\mathrm{SO}(2)$ if $R^{\mathsf{T}} R = I$ and $\det R = 1$. -/
def IsSO2 (R : Mat 2 2) : Prop :=
  R.transpose * R = 1 ∧ Matrix.det R = 1

/-- If $\det R \ne 0$, then $R v = 0 \iff v = 0$ for $v \in \mathbb{R}^2$. -/
lemma matVecMul_eq_zero_iff_of_det_ne_zero {R : Mat 2 2} (hR : Matrix.det R ≠ 0) (v : Vec 2) :
    matVecMul R v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have h0 : R 0 0 * v 0 + R 0 1 * v 1 = 0 := by
      simpa [matVecMul, Fin.sum_univ_two] using congrFun hv 0
    have h1 : R 1 0 * v 0 + R 1 1 * v 1 = 0 := by
      simpa [matVecMul, Fin.sum_univ_two] using congrFun hv 1
    have hdet : R 0 0 * R 1 1 - R 0 1 * R 1 0 ≠ 0 := by
      rwa [Matrix.det_fin_two] at hR
    have hv0_mul : (R 0 0 * R 1 1 - R 0 1 * R 1 0) * v 0 = 0 := by
      linear_combination R 1 1 * h0 - R 0 1 * h1
    have hv1_mul : (R 0 0 * R 1 1 - R 0 1 * R 1 0) * v 1 = 0 := by
      linear_combination - R 1 0 * h0 + R 0 0 * h1
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hv0_mul).resolve_left hdet
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hv1_mul).resolve_left hdet
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  · rintro rfl
    ext i
    simp [matVecMul]

lemma matVecMul_sub {m n : ℕ} (R : Mat m n) (u v : Vec n) :
    matVecMul R (u - v) = matVecMul R u - matVecMul R v := by
  ext i
  simp [matVecMul, Finset.sum_sub_distrib, mul_sub]

lemma matVecMul_smul {m n : ℕ} (R : Mat m n) (c : ℝ) (v : Vec n) :
    matVecMul R (c • v) = c • matVecMul R v := by
  ext i
  simp [matVecMul, Finset.mul_sum, mul_left_comm]

/-! ## 4. Quasiconvexity and the quasiconvex envelope -/

/-- Classical Fréchet gradient matrix $\nabla u(x) \in \mathbb{R}^{m\times n}$ of a map
$u : \mathbb{R}^n \to \mathbb{R}^m$ at $x \in \mathbb{R}^n$. -/
noncomputable def gradMatrix {m n : ℕ} (u : Vec n → Vec m) (x : Vec n) : Mat m n :=
  fun a b => (fderiv ℝ (fun y => u y a) x) (Pi.single b 1)

/-- Compactly supported Lipschitz test maps $\varphi : \mathbb{R}^n \to \mathbb{R}^m$ vanishing
outside $Q = (0,1)^n$ ($W^{1,\infty}_0(Q;\mathbb{R}^m)$). -/
def ZeroBoundaryLipschitz (m n : ℕ) : Type :=
  {φ : Vec n → Vec m //
    (∃ K : ℝ≥0, LipschitzWith K φ) ∧ (∀ x ∉ supercellOpen n 1, φ x = 0)}

/-- A function $g : \mathbb{R}^{m\times n} \to \mathbb{R}$ is quasiconvex if for every matrix
$\xi \in \mathbb{R}^{m\times n}$ and every test map $\varphi \in W^{1,\infty}_0(Q;\mathbb{R}^m)$,
$g(\xi) \le \int_Q g(\xi + \nabla\varphi(x))\,dx$. -/
def IsQuasiconvex {m n : ℕ} (g : Mat m n → ℝ) : Prop :=
  ∀ (ξ : Mat m n) (φ : ZeroBoundaryLipschitz m n),
    IntegrableOn (fun x => g (ξ + gradMatrix φ.val x)) (supercellOpen n 1) volume →
    g ξ ≤ ∫ x in supercellOpen n 1, g (ξ + gradMatrix φ.val x)

/-- The quasiconvex envelope $\mathcal{Q}h(\xi)$ of $h : \mathbb{R}^{m\times n} \to \mathbb{R}$,
defined as the supremum of all quasiconvex minorants $g \le h$. -/
noncomputable def quasiconvexEnvelope {m n : ℕ} (h : Mat m n → ℝ) (ξ : Mat m n) : ℝ :=
  sSup {val : ℝ | ∃ g : Mat m n → ℝ, IsQuasiconvex g ∧ (∀ A, g A ≤ h A) ∧ val = g ξ}

/-- Every constant function $A \mapsto c$ on $\mathbb{R}^{m\times n}$ is quasiconvex. -/
theorem isQuasiconvex_const {m n : ℕ} (c : ℝ) :
    IsQuasiconvex (fun _ : Mat m n => c) := by
  intro ξ φ _hint
  rw [MeasureTheory.setIntegral_const, Measure.real_def, volume_toReal_unitCube n, one_smul]

/-- The set of values at $\xi$ of quasiconvex minorants of $h$ is bounded above by $h(\xi)$. -/
lemma bddAbove_quasiconvexMinorants {m n : ℕ} (h : Mat m n → ℝ) (ξ : Mat m n) :
    BddAbove {val : ℝ | ∃ g : Mat m n → ℝ, IsQuasiconvex g ∧ (∀ A, g A ≤ h A) ∧ val = g ξ} := by
  refine ⟨h ξ, ?_⟩
  rintro val ⟨g, _hg_qc, hg_le, rfl⟩
  exact hg_le ξ

/-- If a constant $c \in \mathbb{R}$ satisfies $c \le h(A)$ for all $A \in \mathbb{R}^{m\times n}$,
then $c \le \mathcal{Q}h(\xi)$ for every $\xi \in \mathbb{R}^{m\times n}$. -/
theorem le_quasiconvexEnvelope_of_forall_le {m n : ℕ}
    {h : Mat m n → ℝ} {c : ℝ} (hc : ∀ A : Mat m n, c ≤ h A) (ξ : Mat m n) :
    c ≤ quasiconvexEnvelope h ξ := by
  unfold quasiconvexEnvelope
  apply le_csSup (bddAbove_quasiconvexMinorants h ξ)
  exact ⟨fun _ => c, isQuasiconvex_const c, hc, rfl⟩

end GClosure.Foundations
