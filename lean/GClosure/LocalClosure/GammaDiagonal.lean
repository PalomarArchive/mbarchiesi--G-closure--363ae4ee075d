module

public import GClosure.LocalClosure.BoundedRecovery
public import GClosure.LocalClosure.DiagonalSelection
public import GClosure.LocalClosure.SobolevWeakSelection
public import GClosure.LocalClosure.UrysohnClass
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-!
# The diagonal property of sequential weak Γ-convergence on a box

This proves the former hypothesis H4. Test each Sobolev pair against a
countable dense family in the dual of its product of Lᵖ spaces. The product
topology on the test values is metrizable and detects weak convergence on
bounded sequences. Weak compactness supplies the lower comparison and the
box estimate gives the uniform bound needed for the upper comparison.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization.Variational (tendsto_toWeakSpace_iff)

variable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec n)}

private theorem weak_limit_bound {x : ℕ → SobolevPair m n U p} {u : SobolevPair m n U p}
    (hx : SobolevWeaklyConverges x u) {r : ℝ} (hb : ∀ k, ‖(x k).lpData‖ ≤ r) :
    ‖u.lpData‖ ≤ r := by
  obtain ⟨f, hf, he⟩ := exists_dual_vector'' ℝ u.lpData
  change f u.lpData = ‖u.lpData‖ at he
  rw [← he]
  apply le_of_tendsto (tendsto_toWeakSpace_iff.mp hx f)
  refine .of_forall fun k => ?_
  exact (le_abs_self _).trans ((f.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hf).trans (hb k)))

/-- **Diagonal property on one box (H4).** The same thresholds work for every
choice of column indices eventually above them. -/
theorem gammaDiagonalProperty (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) :
    GammaDiagonalProperty m n p α₁ α₂ α₃ := by
  intro hp hpt U hU f g h hf hg hh hfg hgh
  have hvol : volume U ≠ ⊤ := hU.isBounded.measure_lt_top.ne
  have := separableSpace_strongDual_sobolevLpData (m := m) hp hpt.ne hU.isBounded
  let D := TopologicalSpace.denseSeq (StrongDual ℝ (SobolevLpData m n U p))
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  let : MetricSpace (ℕ → ℝ) := TopologicalSpace.metrizableSpaceMetric _
  let T (u : SobolevPair m n U p) := fun i => D i u.lpData
  have forward {x : ℕ → SobolevPair m n U p} {u : SobolevPair m n U p}
      (hx : SobolevWeaklyConverges x u) :
      Tendsto (fun k => T (x k)) atTop (𝓝 (T u)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_toWeakSpace_iff.mp hx (D i)
  have back {x : ℕ → SobolevPair m n U p} {u : SobolevPair m n U p}
      (hb : ∃ r, ∀ k, ‖(x k).lpData‖ ≤ r)
      (hx : Tendsto (fun k => T (x k)) atTop (𝓝 (T u))) : SobolevWeaklyConverges x u := by
    obtain ⟨r, hr⟩ := hb
    exact tendsto_weakSpace_of_bounded_of_denseRange hD hr (tendsto_pi_nhds.mp hx)
  let E (a : Vec n → Mat m n → ℝ) (u : SobolevPair m n U p) :=
    integralFunctional a U u.val.2
  obtain ⟨J, hJ⟩ := exists_gamma_diagonal_threshold T (fun x => ‖x.lpData‖)
    (fun l j => E (f l j)) (fun l => E (g l)) (E h)
    (fun x r hr => by
      obtain ⟨τ, u, hτ, hx⟩ := exists_sobolev_weak_selection hp hpt.ne hU x hr
      exact ⟨τ, u, hτ, weak_limit_bound hx (fun k => hr (τ k)), forward hx⟩)
    (fun l u => (integralFunctional_lt_top_of_inGrowthClassOn hpt.ne hvol (hg l) u).ne)
    (fun u => (integralFunctional_lt_top_of_inGrowthClassOn hpt.ne hvol hh u).ne)
    (fun l x u σ hσ hb ht => (hfg l).1 u x σ hσ (back hb ht))
    (fun r => by
      obtain ⟨R, hR⟩ := exists_box_recovery_bound (m := m)
        (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) hp hpt.ne hU r ((r : ℝ≥0∞) + 1) (by simp)
      refine ⟨R, fun l u hb he => ?_⟩
      obtain ⟨v, hv, hc⟩ := (hfg l).2 u
      have hlt : E (g l) u < (r : ℝ≥0∞) + 1 :=
        he.trans_lt (ENNReal.lt_add_right (by simp) one_ne_zero)
      exact ⟨v, hR (f l) v u (hf l) hv hb
        ((eventually_lt_of_limsup_lt (hc.trans_lt hlt)).mono fun _ hk => hk.le), forward hv, hc⟩)
    (fun x u σ hσ hb ht => hgh.1 u x σ hσ (back hb ht))
    (fun u => by
      obtain ⟨v, hv, hc⟩ := hgh.2 u
      exact ⟨v, hv.exists_bound, forward hv, hc⟩)
  refine ⟨J, fun j hj => ⟨fun u x σ hσ hx =>
    (hJ j hj).1 x u σ hσ hx.exists_bound (forward hx), fun u => ?_⟩⟩
  obtain ⟨v, hb, hv, hc⟩ := (hJ j hj).2 u
  exact ⟨v, back hb hv, hc⟩

end GClosure.Registry
