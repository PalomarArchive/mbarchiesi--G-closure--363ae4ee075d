module

public import GClosure.Example.Wells
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Bornology.Basic

@[expose] public section

/-!
# Section 8: the reference triangle

`refTriangle = Δ₀ = {a d + b zd : 0 < b < a < 1}` (with `d = dC`, `z = zC`, complex numbers
written as real columns by `vecC`). Since `P_+ = twoPhaseP 0 = (d | zd)` and
`P_- = twoPhaseP 1 = (zd | d)`:

* `P_+ x = x 0 • d + x 1 • zd`, so `P_+ (T_+) = Δ₀` with `(a, b) = (x 0, x 1)`,
  `T_+ = {0 < x 1 < x 0 < 1}`;
* `P_- x = x 0 • zd + x 1 • d`, so `P_- (T_-) = Δ₀` with `(a, b) = (x 1, x 0)`,
  `T_- = {0 < x 0 < x 1 < 1}`.

`triangle k h 0 = (k,h) + T_+`, `triangle k h 1 = (k,h) + T_-`. The prototypes are invertible
(`det_twoPhaseP_ne_zero`, `twoPhaseP_mul_inv`, `twoPhaseP_inv_mul` in `Wells.lean`; use
these statements as they are).

## Proof routes

* `y ∈ Δ₀ ↔ P_s⁻¹ y + (k,h) ∈ (k,h) + T_s`: write `x = P_s⁻¹ y`, so `y = P_s x`
  (`matVecMul` of a product is the composition; `P_s * P_s⁻¹ = 1`), and read off the
  coefficients; conversely from `y = a d + b zd` compute `P_s⁻¹ y` using `P_s⁻¹ * P_s = 1`.
* `Δ₀` is open as the preimage of an open triangle under the continuous map
  `y ↦ P_+⁻¹ y`; convex as the preimage of a convex set under a linear map (or directly
  from the definition); bounded because `|a|, |b| < 1`; it contains `(2/3) d + (1/3) zd`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

theorem matVecMul_twoPhaseP_zero (x : Vec 2) :
    matVecMul (twoPhaseP 0) x = x 0 • vecC dC + x 1 • vecC (zC * dC) := by
  funext i
  fin_cases i <;> simp [matVecMul, twoPhaseP, vecC, Fin.sum_univ_two] <;> ring

theorem matVecMul_twoPhaseP_one (x : Vec 2) :
    matVecMul (twoPhaseP 1) x = x 0 • vecC (zC * dC) + x 1 • vecC dC := by
  funext i
  fin_cases i <;> simp [matVecMul, twoPhaseP, vecC, Fin.sum_univ_two] <;> ring

theorem matVecMul_mul (A B : Mat 2 2) (x : Vec 2) :
    matVecMul (A * B) x = matVecMul A (matVecMul B x) := by
  funext i
  simp only [matVecMul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma matVecMul_one_two (y : Vec 2) : matVecMul (1 : Mat 2 2) y = y := by
  funext i
  fin_cases i <;> simp [matVecMul, Matrix.one_apply]

private lemma twoPhaseP_inv_apply_self (s : Fin 2) (x : Vec 2) :
    matVecMul (twoPhaseP s)⁻¹ (matVecMul (twoPhaseP s) x) = x := by
  rw [← matVecMul_mul, twoPhaseP_inv_mul, matVecMul_one_two]

private lemma twoPhaseP_apply_inv_self (s : Fin 2) (y : Vec 2) :
    matVecMul (twoPhaseP s) (matVecMul (twoPhaseP s)⁻¹ y) = y := by
  rw [← matVecMul_mul, twoPhaseP_mul_inv, matVecMul_one_two]

/-- `Δ₀` is the image of every triangle `(k,h) + T_s` under `x ↦ P_s (x - (k,h))`. -/
theorem mem_refTriangle_iff (s : Fin 2) (k h : ℤ) (y : Vec 2) :
    y ∈ refTriangle ↔
      matVecMul (twoPhaseP s)⁻¹ y + ![(k : ℝ), (h : ℝ)] ∈ triangle k h s := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · constructor
    · rintro ⟨a, b, hb, hab, ha, rfl⟩
      have e : a • vecC dC + b • vecC (zC * dC) = matVecMul (twoPhaseP 0) ![a, b] := by
        rw [matVecMul_twoPhaseP_zero]; simp
      rw [e, twoPhaseP_inv_apply_self]
      simp [triangle]
      exact ⟨hb, hab, ha⟩
    · intro hmem
      have hy : y = matVecMul (twoPhaseP 0) (matVecMul (twoPhaseP 0)⁻¹ y) :=
        (twoPhaseP_apply_inv_self 0 y).symm
      generalize matVecMul (twoPhaseP 0)⁻¹ y = x at hmem hy
      subst hy
      simp [triangle] at hmem
      obtain ⟨h1, h2, h3⟩ := hmem
      exact ⟨x 0, x 1, h1, h2, h3, matVecMul_twoPhaseP_zero x⟩
  · constructor
    · rintro ⟨a, b, hb, hab, ha, rfl⟩
      have e : a • vecC dC + b • vecC (zC * dC) = matVecMul (twoPhaseP 1) ![b, a] := by
        rw [matVecMul_twoPhaseP_one]; simp [add_comm]
      rw [e, twoPhaseP_inv_apply_self]
      simp [triangle]
      exact ⟨hb, hab, ha⟩
    · intro hmem
      have hy : y = matVecMul (twoPhaseP 1) (matVecMul (twoPhaseP 1)⁻¹ y) :=
        (twoPhaseP_apply_inv_self 1 y).symm
      generalize matVecMul (twoPhaseP 1)⁻¹ y = x at hmem hy
      subst hy
      simp [triangle] at hmem
      obtain ⟨h1, h2, h3⟩ := hmem
      exact ⟨x 1, x 0, h1, h2, h3, by rw [matVecMul_twoPhaseP_one, add_comm]⟩

theorem preimage_triangle_eq_refTriangle (s : Fin 2) (k h : ℤ) :
    {y : Vec 2 | matVecMul (twoPhaseP s)⁻¹ y + ![(k : ℝ), (h : ℝ)] ∈ triangle k h s} =
      refTriangle :=
  Set.ext fun y => (mem_refTriangle_iff s k h y).symm

private lemma continuous_matVecMul_two (A : Mat 2 2) :
    Continuous fun y : Vec 2 => matVecMul A y :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_apply j)

theorem isOpen_refTriangle : IsOpen refTriangle := by
  rw [← preimage_triangle_eq_refTriangle 0 0 0]
  exact (isOpen_triangle 0 0 0).preimage
    ((continuous_matVecMul_two _).add continuous_const)

theorem measurableSet_refTriangle : MeasurableSet refTriangle :=
  isOpen_refTriangle.measurableSet

theorem convex_refTriangle : Convex ℝ refTriangle := by
  rintro _ ⟨a, b, hb, hab, ha, rfl⟩ _ ⟨a', b', hb', hab', ha', rfl⟩ μ ν hμ hν hμν
  have e : μ • (a • vecC dC + b • vecC (zC * dC)) + ν • (a' • vecC dC + b' • vecC (zC * dC)) =
      (μ * a + ν * a') • vecC dC + (μ * b + ν * b') • vecC (zC * dC) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  rcases hμ.lt_or_eq with hμ0 | hμ0
  · exact ⟨_, _, by nlinarith [mul_pos hμ0 hb, mul_nonneg hν hb'.le],
      by nlinarith [mul_pos hμ0 (sub_pos.2 hab), mul_nonneg hν (sub_pos.2 hab').le],
      by nlinarith [mul_pos hμ0 (sub_pos.2 ha), mul_nonneg hν (sub_pos.2 ha').le], rfl⟩
  · subst hμ0
    have hν1 : ν = 1 := by linarith
    subst hν1
    exact ⟨_, _, by linarith, by linarith, by linarith, rfl⟩

theorem isBounded_refTriangle : Bornology.IsBounded refTriangle := by
  refine isBounded_iff_forall_norm_le.2 ⟨‖vecC dC‖ + ‖vecC (zC * dC)‖, ?_⟩
  rintro _ ⟨a, b, hb, hab, ha, rfl⟩
  have haa : |a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hbb : |b| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc ‖a • vecC dC + b • vecC (zC * dC)‖ ≤ ‖a • vecC dC‖ + ‖b • vecC (zC * dC)‖ :=
        norm_add_le _ _
    _ = |a| * ‖vecC dC‖ + |b| * ‖vecC (zC * dC)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖vecC dC‖ + 1 * ‖vecC (zC * dC)‖ := by
        gcongr
    _ = ‖vecC dC‖ + ‖vecC (zC * dC)‖ := by ring

theorem refTriangle_nonempty : refTriangle.Nonempty :=
  ⟨(2 / 3 : ℝ) • vecC dC + (1 / 3 : ℝ) • vecC (zC * dC), 2 / 3, 1 / 3,
    by norm_num, by norm_num, by norm_num, rfl⟩

end GClosure.Example
