module

public import GClosure.LocalClosure.BoundedRecovery
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section

/-!
# Lower semicontinuity of the Γ-limit on a box

The box recovery bound gives a common Sobolev norm bound for all rows of recovery sequences
with bounded energy and bounded weak limits. A diagonal sequence converges against the dense
family of dual tests, so the Γ-liminf inequality applies at the weak limit.
-/

open Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization.Variational (tendsto_toWeakSpace_iff)

/-- A sublevel of the Γ-limit on a box is closed under weak Sobolev convergence. -/
theorem integralFunctional_le_of_gamma_limit {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α₁ α₂ α₃ : ℝ} (hp : 1 < p) (hpt : p ≠ ⊤) {U : Set (Vec n)} (hU : IsOpenBox U)
    {fSeq : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hf : ∀ k, InGrowthClassOn p α₁ α₂ α₃ U (fSeq k)) (hΓ : GammaConvergesOn p U fSeq f)
    {v : ℕ → SobolevPair m n U p} {u : SobolevPair m n U p} (hv : SobolevWeaklyConverges v u)
    {E : ℝ≥0∞} (he : ∀ k, integralFunctional f U (v k).val.2 ≤ E) :
    integralFunctional f U u.val.2 ≤ E := by
  by_contra hle
  obtain ⟨C, hEC, hCu⟩ := exists_between (lt_of_not_ge hle)
  obtain ⟨B, hB⟩ := hv.exists_bound
  obtain ⟨R, hR⟩ := exists_box_recovery_bound (m := m)
    (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) hp hpt hU B C (ne_top_of_lt hCu)
  choose w hw hlim using fun k => hΓ.2 (v k)
  have := separableSpace_strongDual_sobolevLpData (m := m) hp hpt hU.isBounded
  let D := TopologicalSpace.denseSeq (StrongDual ℝ (SobolevLpData m n U p))
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  let : MetricSpace (ℕ → ℝ) := TopologicalSpace.metrizableSpaceMetric _
  let T (a : SobolevPair m n U p) := fun i => D i a.lpData
  have tests {x : ℕ → SobolevPair m n U p} {a : SobolevPair m n U p}
      (hx : SobolevWeaklyConverges x a) : Tendsto (fun j => T (x j)) atTop (𝓝 (T a)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_toWeakSpace_iff.mp hx (D i)
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hrow (k : ℕ) : ∀ᶠ j in atTop, ‖(w k j).lpData‖ ≤ R ∧
      dist (T (v k)) (T (w k j)) ≤ ε k ∧ integralFunctional (fSeq j) U (w k j).val.2 ≤ C := by
    have henergy : ∀ᶠ j in atTop, integralFunctional (fSeq j) U (w k j).val.2 ≤ C :=
      (eventually_lt_of_limsup_lt ((hlim k).trans_lt ((he k).trans_lt hEC))).mono
        fun _ hj => hj.le
    have hclose := Metric.tendsto_nhds.mp (tests (hw k)) (ε k) (by dsimp [ε]; positivity)
    filter_upwards [hR fSeq (w k) (v k) hf (hw k) (hB k) henergy, hclose, henergy]
      with j hj hdist hcost
    exact ⟨hj, by rw [dist_comm]; exact hdist.le, hcost⟩
  obtain ⟨σ, hσ, hdiag⟩ := extraction_forall_of_eventually hrow
  let z (k : ℕ) := w k (σ k)
  have hdist : Tendsto (fun k => dist (T (v k)) (T (z k))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ => dist_nonneg) (fun k => (hdiag k).2.1)
  have hz : SobolevWeaklyConverges z u :=
    tendsto_weakSpace_of_bounded_of_denseRange hD (fun k => (hdiag k).1)
      (tendsto_pi_nhds.mp ((tests hv).congr_dist hdist))
  exact hCu.not_ge ((hΓ.1 u z σ hσ hz).trans
    (liminf_le_of_frequently_le' (.of_forall fun k => (hdiag k).2.2)))

end GClosure.Registry
