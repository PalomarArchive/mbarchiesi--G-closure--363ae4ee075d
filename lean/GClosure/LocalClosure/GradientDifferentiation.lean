module

public import GClosure.LocalClosure.GradientShift
public import GClosure.LocalClosure.StabilityEnergy
import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-!
# Differentiation of the gradient in the growth power

Differentiate the cost of shifting to each slope in a countable dense set. The
triangle inequality bounds the oscillation of the gradient by these costs, and
the bound vanishes when the fixed slope approaches the gradient at the base point.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

private lemma rpow_add_le_grad {a b P : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 1 ≤ P) :
    (a + b) ^ P ≤ (2 : ℝ) ^ (P - 1) * (a ^ P + b ^ P) := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hP

private lemma matNorm_sub_rpow_le_grad {m n : ℕ} (A S B : Mat m n) {P : ℝ} (hP : 1 ≤ P) :
    matNorm (A - B) ^ P ≤ (2 : ℝ) ^ (P - 1) * (matNorm (A - S) ^ P + matNorm (S - B) ^ P) := by
  have h := matNorm_add_le (A - S) (S - B)
  rw [show A - S + (S - B) = A - B by abel] at h
  exact (Real.rpow_le_rpow (matNorm_nonneg _) h (zero_le_one.trans hP)).trans
    (rpow_add_le_grad (matNorm_nonneg _) (matNorm_nonneg _) hP)

/-- At almost every base point the rescaled gradient tends in `L^p` to its value there. -/
theorem ae_gradient_differentiation {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) {U : Set (Vec n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (u : SobolevPair m n U p) :
    ∀ᵐ x ∂volume.restrict U, ∀ ρ : ℕ → ℝ, (∀ ℓ, 0 < ρ ℓ) → Tendsto ρ atTop (𝓝 0) →
      (∀ ℓ, affMap (ρ ℓ) x '' supercellOpen n 1 ⊆ U) →
      Tendsto (fun ℓ => ∫⁻ y in supercellOpen n 1, ENNReal.ofReal
        (matNorm (u.val.2 x - u.val.2 (affMap (ρ ℓ) x y)) ^ p.toReal)) atTop (𝓝 0) := by
  have : TopologicalSpace.SeparableSpace (Mat m n) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Fin m → Fin n → ℝ))
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Mat m n)
  have hDense : ∀ᵐ x ∂volume.restrict U, ∀ ξ ∈ D,
      ∀ ρ : ℕ → ℝ, (∀ ℓ, 0 < ρ ℓ) → Tendsto ρ atTop (𝓝 0) →
        (∀ ℓ, affMap (ρ ℓ) x '' supercellOpen n 1 ⊆ U) →
        Tendsto (fun ℓ => ∫⁻ y in supercellOpen n 1, ENNReal.ofReal
          |matNorm (ξ - u.val.2 (affMap (ρ ℓ) x y)) ^ p.toReal -
           matNorm (ξ - u.val.2 x) ^ p.toReal|) atTop (𝓝 0) :=
    (ae_ball_iff hDc).2 fun ξ _ => ae_shift_cost hpt hU hUb u ξ
  filter_upwards [hDense] with x hx ρ hρ hρlim hsub
  let Q := supercellOpen n 1
  let A := u.val.2 x
  let P := p.toReal
  have hP : 1 ≤ P := by
    simpa only [P, ENNReal.toReal_one] using ENNReal.toReal_mono hpt (Fact.out : 1 ≤ p)
  let c : ℝ := (2 : ℝ) ^ (P - 1)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  let T (ℓ : ℕ) := ∫⁻ y in Q, ENNReal.ofReal (matNorm (A - u.val.2 (affMap (ρ ℓ) x y)) ^ P)
  let B (ξ : Mat m n) := matNorm (A - ξ) ^ P + matNorm (ξ - A) ^ P
  have hB (ξ : Mat m n) : 0 ≤ B ξ :=
    add_nonneg (Real.rpow_nonneg (matNorm_nonneg _) _) (Real.rpow_nonneg (matNorm_nonneg _) _)
  let e (ξ : Mat m n) (ℓ : ℕ) (y : Vec n) :=
    |matNorm (ξ - u.val.2 (affMap (ρ ℓ) x y)) ^ P - matNorm (ξ - A) ^ P|
  have hbound (ξ : Mat m n) (ℓ : ℕ) :
      T ℓ ≤ ENNReal.ofReal c * (ENNReal.ofReal (B ξ) + ∫⁻ y in Q, ENNReal.ofReal (e ξ ℓ y)) := by
    calc
      T ℓ ≤ ∫⁻ y in Q, ENNReal.ofReal c * (ENNReal.ofReal (B ξ) + ENNReal.ofReal (e ξ ℓ y)) := by
        apply lintegral_mono
        intro y
        change ENNReal.ofReal (matNorm (A - u.val.2 (affMap (ρ ℓ) x y)) ^ P) ≤
          ENNReal.ofReal c * (ENNReal.ofReal (B ξ) + ENNReal.ofReal (e ξ ℓ y))
        have he0 : 0 ≤ e ξ ℓ y := abs_nonneg _
        rw [← ENNReal.ofReal_add (hB ξ) he0, ← ENNReal.ofReal_mul hc]
        apply ENNReal.ofReal_le_ofReal
        refine (matNorm_sub_rpow_le_grad A ξ _ hP).trans (mul_le_mul_of_nonneg_left ?_ hc)
        dsimp only [B, e]
        linarith only [le_abs_self (matNorm (ξ - u.val.2 (affMap (ρ ℓ) x y)) ^ P - matNorm (ξ - A) ^ P)]
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          setLIntegral_const, show volume Q = 1 from volume_supercellOpen_one n, mul_one]
  have hBcont : Continuous B := by
    have hnorm : Continuous fun M : Mat m n => matNorm M ^ P :=
      (Real.continuous_rpow_const (zero_le_one.trans hP)).comp continuous_matNorm_entries
    exact (hnorm.comp (continuous_const.sub continuous_id)).add
      (hnorm.comp (continuous_id.sub continuous_const))
  let S : Set (Mat m n) := {ξ | limsup T atTop ≤ ENNReal.ofReal c * ENNReal.ofReal (B ξ)}
  have hS : IsClosed S := isClosed_le continuous_const
    (continuous_const.ennreal_mul (ENNReal.continuous_ofReal.comp hBcont)
      (fun _ => Or.inr ENNReal.ofReal_ne_top) (fun _ => Or.inr ENNReal.ofReal_ne_top))
  have hDS : D ⊆ S := by
    intro ξ hξ
    have he : Tendsto (fun ℓ => ∫⁻ y in Q, ENNReal.ofReal (e ξ ℓ y)) atTop (𝓝 0) :=
      hx ξ hξ ρ hρ hρlim hsub
    have hb : Tendsto
        (fun ℓ => ENNReal.ofReal c * (ENNReal.ofReal (B ξ) + ∫⁻ y in Q, ENNReal.ofReal (e ξ ℓ y)))
        atTop (𝓝 (ENNReal.ofReal c * ENNReal.ofReal (B ξ))) := by
      simpa only [add_zero] using ENNReal.Tendsto.const_mul
        ((tendsto_const_nhds (x := ENNReal.ofReal (B ξ))).add he) (Or.inr ENNReal.ofReal_ne_top)
    exact (limsup_le_limsup (Eventually.of_forall (hbound ξ))).trans_eq hb.limsup_eq
  have hA : A ∈ S := closure_minimal hDS hS (hDd A)
  have hzero : (0 : ℝ) ^ P = 0 := Real.zero_rpow (zero_lt_one.trans_le hP).ne'
  have htop : limsup T atTop ≤ 0 := by
    simpa only [S, Set.mem_ofPred_eq, B, sub_self, matNorm_zero_matrix, hzero, add_zero,
      ENNReal.ofReal_zero, mul_zero] using hA
  exact tendsto_of_le_liminf_of_limsup_le zero_le htop

end GClosure.Registry
