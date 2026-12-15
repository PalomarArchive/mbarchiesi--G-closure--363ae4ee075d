module

public import GClosure.LocalClosure.CellApproximation

@[expose] public section

/-!
# Almost-everywhere convergence along a common subsequence

A geometric bound on the integral errors for the first `j + 1` members at step `j`
gives an almost-everywhere summable error sequence for each member.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

/-- A countable family with vanishing integral errors admits one subsequence along which
every member converges almost everywhere to its prescribed constant. -/
theorem exists_subseq_ae_tendsto_of_countable_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : ℕ → ℕ → α → ℝ) (c : ℕ → ℝ)
    (hm : ∀ s k, AEMeasurable (g s k) μ)
    (hl : ∀ s, Tendsto (fun k => ∫⁻ y, ENNReal.ofReal |g s k y - c s| ∂μ) atTop (𝓝 0)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ᵐ y ∂μ, ∀ s,
      Tendsto (fun k => g s (τ k) y) atTop (𝓝 (c s)) := by
  have hsmall : ∀ j, ∀ᶠ k in atTop, ∀ s ∈ Finset.Iic j,
      ∫⁻ y, ENNReal.ofReal |g s k y - c s| ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j
    refine (eventually_all_finset (Finset.Iic j)).2 fun s _ => ?_
    exact (hl s).eventually
      (ge_mem_nhds (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) j))
  obtain ⟨τ, hτ, hτle⟩ := extraction_forall_of_eventually hsmall
  refine ⟨τ, hτ, ae_all_iff.2 fun s => ?_⟩
  let err (j : ℕ) (y : α) : ℝ≥0∞ :=
    if s ≤ j then ENNReal.ofReal |g s (τ j) y - c s| else 0
  have he : ∀ j, AEMeasurable (err j) μ := by
    intro j
    by_cases hs : s ≤ j
    · simpa only [err, ite_eq_left hs, Function.comp_def] using
        ENNReal.measurable_ofReal.comp_aemeasurable
          (continuous_abs.measurable.comp_aemeasurable ((hm s (τ j)).sub_const (c s)))
    · simp only [err, ite_eq_right hs]
      exact aemeasurable_const
  have hbound (j : ℕ) : ∫⁻ y, err j y ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    by_cases hs : s ≤ j
    · simpa only [err, ite_eq_left hs] using hτle j s (Finset.mem_Iic.mpr hs)
    · simp [err, hs]
  have hsum : ∫⁻ y, (∑' j, err j y) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum he]
    exact ne_top_of_le_ne_top (by rw [CellApprox.tsum_inv_two_pow]; exact ENNReal.ofNat_ne_top)
      (ENNReal.tsum_le_tsum hbound)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum he) hsum] with y hy
  have hy0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop s, hy0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))]
    with j hsj hj
  rw [Real.dist_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (by simpa only [err, ite_eq_left hsj] using hj)

end GClosure.Registry
