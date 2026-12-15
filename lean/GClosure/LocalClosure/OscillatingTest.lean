module

public import GClosure.Homogenization.HomogeneousCorollary
public import GClosure.LocalClosure.Definitions

@[expose] public section

/-!
# Oscillatory tests with a common bound on the gradients

A bounded-gradient periodic corrector gives a sequence converging weakly to the affine
map. Its energy for any fixed homogeneous density is independent of the frequency.
Both the affine and the oscillating gradients stay in one integer-sized matrix box.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization.Variational hiding Mat Vec

variable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem weaklyConverges_rescaled (hp : 1 < p) (hpt : p ≠ ⊤)
    (ξ : Mat m n) (Ψ : PeriodicCorrector m n p 1) (R : ℕ)
    (hR : ∀ x a i, |(ξ + Ψ.gradient x) a i| ≤ (R : ℝ)) :
    WeaklyConverges (rescaledCompetitor ξ Ψ) (affineSobolevMap p ξ) := by
  refine weaklyConverges_of_tendsto_value_of_bounded_grad hp hpt
    (fun a => ?_) (C := (R : ℝ) ^ p.toReal) (fun k a i => ?_)
  · simp only [affineSobolevMap_toFun]
    exact tendsto_integral_rescaledCompetitor_sub hpt ξ Ψ a
  · have : IsFiniteMeasure (volume.restrict (cube n 1)) :=
      isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
    calc
      _ ≤ ∫ _x in cube n 1, (R : ℝ) ^ p.toReal := by
        refine integral_mono_of_nonneg
          (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          (integrable_const _) (ae_of_all _ fun x => ?_)
        apply Real.rpow_le_rpow (abs_nonneg _) _ ENNReal.toReal_nonneg
        change |(rescaledCompetitor ξ Ψ k).gradient x a i| ≤ _
        rw [rescaledCompetitor_gradient]
        exact hR _ a i
      _ = _ := by rw [setIntegral_const, Measure.real_def, volume_unitCube_eq_one,
        ENNReal.toReal_one, one_smul]

/-- Oscillations preserving the frozen energy, with an entry bound uniform in frequency. -/
theorem exists_oscillating_test (hp : 1 < p) (hpt : p ≠ ⊤)
    (ξ : Mat m n) (Ψ : PeriodicCorrector m n p 1)
    {M : ℝ} (hM : ∀ x a i, |Ψ.gradient x a i| ≤ M) :
    ∃ (R : ℕ) (u : SobolevPair m n (supercellOpen n 1) p)
      (v : ℕ → SobolevPair m n (supercellOpen n 1) p),
      SobolevWeaklyConverges v u ∧
      (∀ x a i, |u.val.2 x a i| ≤ (R : ℝ)) ∧
      (∀ k x a i, |(v k).val.2 x a i| ≤ (R : ℝ)) ∧
      (∀ W : Mat m n → ℝ, integralFunctional (fun _ => W) (supercellOpen n 1) u.val.2 =
        ENNReal.ofReal (W ξ)) ∧
      ∀ (W : Mat m n → ℝ) (k : ℕ),
        integralFunctional (fun _ => W) (supercellOpen n 1) (v k).val.2 =
          ∫⁻ y in supercellOpen n 1, ENNReal.ofReal (W (ξ + Ψ.gradient y)) := by
  obtain ⟨R, hR⟩ := exists_nat_gt (frobeniusNorm ξ + |M|)
  have hξ (a : Fin m) (i : Fin n) : |ξ a i| ≤ (R : ℝ) :=
    (abs_entry_le_frobeniusNorm ξ a i).trans
      ((le_add_of_nonneg_right (abs_nonneg M)).trans hR.le)
  have hG (x : Vec n) (a : Fin m) (i : Fin n) : |(ξ + Ψ.gradient x) a i| ≤ (R : ℝ) :=
    (abs_add_le _ _).trans ((add_le_add (abs_entry_le_frobeniusNorm ξ a i)
      ((hM x a i).trans (le_abs_self M))).trans hR.le)
  refine ⟨R, SobolevPair.ofSobolevMap (affineSobolevMap p ξ),
    fun k => SobolevPair.ofSobolevMap (rescaledCompetitor ξ Ψ k),
    weaklyConverges_rescaled hp hpt ξ Ψ R hG, fun _ => hξ, ?_, ?_, ?_⟩
  · intro k x a i
    change |(rescaledCompetitor ξ Ψ k).gradient x a i| ≤ _
    rw [rescaledCompetitor_gradient]
    exact hG _ a i
  · intro W
    change (∫⁻ _x in cube n 1, ENNReal.ofReal (W ξ)) = _
    rw [setLIntegral_const, volume_unitCube_eq_one, mul_one]
  · intro W k
    change (∫⁻ x in cube n 1, ENNReal.ofReal (W ((rescaledCompetitor ξ Ψ k).gradient x))) = _
    simp_rw [rescaledCompetitor_gradient]
    exact lintegral_unitCube_comp_smul_of_periodic
      (G := fun y => ENNReal.ofReal (W (ξ + Ψ.gradient y))) (Nat.le_add_left 1 k)
      (fun y a => by simp only [periodic_latVec_of_unit Ψ.gradient_add_single_one y a])

end GClosure.Registry
