module

public import GClosure.LocalClosure.GammaUrysohn
public import Mathlib.Analysis.Normed.Module.WeakDual

@[expose] public section

/-!
# Weak subsequence selection in scalar `Lᵖ`

Sequential Banach–Alaoglu in the dual of the conjugate `Lᑫ` space and scalar `Lᵖ` duality give
weak subsequence compactness for norm-bounded sequences on bounded domains.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization.Variational (apply_toLp_eq_integral_rnDeriv
  memLp_rnDeriv_signedMeasureOfLpDual signedMeasureOfLpDual tendsto_toWeakSpace_iff)

/-- Every continuous linear functional on scalar `Lᵇ` is represented by pairing with an
element of the conjugate space `Lᵃ`. -/
private theorem surjective_realLp_pairing {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ≥0∞}
    [Fact (1 ≤ a)] [Fact (1 ≤ b)] [ENNReal.HolderConjugate a b]
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    Function.Surjective ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ a b) := by
  intro ℓ
  have hba : b.toReal.HolderConjugate a.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hb ha
  let w := (signedMeasureOfLpDual μ hb ℓ).rnDeriv μ
  have hw : MemLp w a μ := by
    simpa only [ENNReal.ofReal_toReal ha] using
      memLp_rnDeriv_signedMeasureOfLpDual μ hb hba ℓ
  refine ⟨hw.toLp w, ContinuousLinearMap.ext fun g => ?_⟩
  have hrep := apply_toLp_eq_integral_rnDeriv μ hb hba ℓ (Lp.memLp g)
  rw [Lp.toLp_coeFn] at hrep
  rw [ContinuousLinearMap.lpPairing_eq_integral, hrep]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with y hy
  simp [hy, w, mul_comm]

/-- Every norm-bounded sequence in scalar `Lᵖ(U)` with `1 < p < ∞` on a bounded set has a
weakly convergent subsequence. -/
theorem exists_weakLp_selection {n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpt : p ≠ ⊤) (hU : Bornology.IsBounded U)
    (x : ℕ → Lp ℝ p (volume.restrict U)) {R : ℝ} (hb : ∀ k, ‖x k‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (u : Lp ℝ p (volume.restrict U)), StrictMono φ ∧
      Tendsto (fun k => toWeakSpace ℝ _ (x (φ k))) atTop (𝓝 (toWeakSpace ℝ _ u)) := by
  let μ : Measure (Vec n) := volume.restrict U
  let q := ENNReal.conjExponent p
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  have : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.conjExponent hp.le
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hqt : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have : Fact (q ≠ ⊤) := ⟨hqt⟩
  have : SecondCountableTopology (Lp ℝ q μ) := Lp.SecondCountableTopology
  let B := ContinuousLinearMap.mul ℝ ℝ
  let T : Lp ℝ p μ →L[ℝ] StrongDual ℝ (Lp ℝ q μ) := B.lpPairing μ p q
  let S : Lp ℝ q μ →L[ℝ] StrongDual ℝ (Lp ℝ p μ) := B.lpPairing μ q p
  have hcomm (v : Lp ℝ p μ) (g : Lp ℝ q μ) : T v g = S g v := by
    simp only [T, S, B, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  let y (k : ℕ) : WeakDual ℝ (Lp ℝ q μ) := (T (x k)).toWeakDual
  have hy (k : ℕ) : y k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall
      (0 : StrongDual ℝ (Lp ℝ q μ)) (‖T‖ * R) := by
    apply mem_closedBall_zero_iff.mpr
    change ‖T (x k)‖ ≤ ‖T‖ * R
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb k) (norm_nonneg T))
  obtain ⟨L, -, φ, hφ, hφconv⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ q μ) 0 (‖T‖ * R)) hy
  obtain ⟨u, hu⟩ := surjective_realLp_pairing μ hpt hqt L.toStrongDual
  refine ⟨φ, u, hφ, ?_⟩
  rw [tendsto_toWeakSpace_iff]
  intro ℓ
  obtain ⟨g, hg⟩ := surjective_realLp_pairing μ hqt hpt ℓ
  change S g = ℓ at hg
  rw [← hg]
  have htest := ((WeakDual.eval_continuous g).tendsto L).comp hφconv
  change Tendsto (fun k => T (x (φ k)) g) atTop (𝓝 (L g)) at htest
  have hu' : T u g = L g := DFunLike.congr_fun hu g
  rw [← hu'] at htest
  simpa only [hcomm] using htest

end GClosure.Registry
