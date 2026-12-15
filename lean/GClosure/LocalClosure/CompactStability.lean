module

public import GClosure.LocalClosure.QuasiconvexClosure
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-!
# Convergence in mean of the error on a compact matrix box

The common local Lipschitz estimate upgrades pointwise convergence to uniform
convergence on the box. The supremum norm of the error is measurable and dominated
by the common upper growth bound on that box.
-/

open GClosure.Foundations MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

private theorem equicontinuous_quasiconvex_restrictions {m n : ℕ} {p : ℝ≥0∞}
    {α₁ α₂ α₃ : ℝ} (hp : 1 < p) (hpt : p ≠ ⊤) {K : Set (Mat m n)}
    {U : ℕ → Mat m n → ℝ} (hU : ∀ k, InGrowthClass p α₁ α₂ α₃ (U k))
    (hq : ∀ k, IsQuasiconvex (U k)) : Equicontinuous (fun (k : ℕ) (A : K) => U k A) := by
  obtain ⟨L, _, hLip⟩ := quasiconvexLocallyLipschitz m n p hp hpt.lt_top α₃
  have hr : 0 ≤ p.toReal - 1 := by
    apply sub_nonneg.mpr
    simpa using ENNReal.toReal_mono hpt hp.le
  intro A
  let b (B : K) : ℝ := L * (1 + matNorm (A : Mat m n) ^ (p.toReal - 1) +
    matNorm (B : Mat m n) ^ (p.toReal - 1)) * matNorm ((A : Mat m n) - (B : Mat m n))
  have hb : Continuous b := by
    exact (continuous_const.mul (continuous_const.add ((Real.continuous_rpow_const hr).comp
      (continuous_matNorm_entries.comp continuous_subtype_val)))).mul
      (continuous_matNorm_entries.comp (continuous_const.sub continuous_subtype_val))
  refine Metric.equicontinuousAt_of_continuity_modulus b ?_ _ (Eventually.of_forall fun B k => ?_)
  · simpa only [b, sub_self, matNorm_zero_matrix, mul_zero] using hb.tendsto A
  · rw [Real.dist_eq]
    exact hLip (U k) (hU k).2.2.2.1 (hq k)
      (fun M => ⟨((hU k).2.2.2.2 M).1, ((hU k).2.2.2.2 M).2.2⟩) A B

/-- Pointwise almost everywhere convergence with a common growth bound and quasiconvexity
gives an error that dominates every matrix in a compact box and tends to zero in mean. -/
theorem exists_compact_stability_error {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α₁ α₂ α₃ : ℝ} (hp : 1 < p) (hpt : p ≠ ⊤)
    {V : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hV : ∀ k, InGrowthClassOn p α₁ α₂ α₃ (supercellOpen n 1) (V k))
    (hf : InGrowthClassOn p α₁ α₂ α₃ (supercellOpen n 1) f)
    (hq : ∀ k, ∀ᵐ y ∂volume.restrict (supercellOpen n 1), IsQuasiconvex (V k y))
    (hlim : ∀ᵐ y ∂volume.restrict (supercellOpen n 1),
      ∀ A, Tendsto (fun k => V k y A) atTop (𝓝 (f y A))) (R : ℕ) :
    ∃ e : ℕ → Vec n → ℝ≥0∞,
      (∀ k, AEMeasurable (e k) (volume.restrict (supercellOpen n 1))) ∧
      (∀ k, ∀ᵐ y ∂volume.restrict (supercellOpen n 1), ∀ A : Mat m n,
        (∀ a i, |A a i| ≤ (R : ℝ)) → ENNReal.ofReal |V k y A - f y A| ≤ e k y) ∧
      Tendsto (fun k => ∫⁻ y in supercellOpen n 1, e k y) atTop (𝓝 0) := by
  let Q := supercellOpen n 1
  let μ : Measure (Vec n) := volume.restrict Q
  let K : Set (Mat m n) := (Icc (-(R : ℝ)) (R : ℝ)).matrix
  have hK : IsCompact K := isCompact_Icc.matrix
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : SecondCountableTopology (Mat m n) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin n → ℝ))
  let F (g : Vec n → Mat m n → ℝ) (y : Vec n) : C(K, ℝ) :=
    ContinuousMap.mkD (K.domRestrict (g y)) 0
  have hFeq (g : Vec n → Mat m n → ℝ) (hg : InGrowthClassOn p α₁ α₂ α₃ Q g) :
      ∀ᵐ y ∂μ, ∀ A : K, F g y A = g y A := by
    filter_upwards [hg.2] with y hy A
    exact ContinuousMap.mkD_apply_of_continuous (hy.2.2.2.1.comp continuous_subtype_val)
  have hFm (g : Vec n → Mat m n → ℝ) (hg : InGrowthClassOn p α₁ α₂ α₃ Q g) :
      AEMeasurable (F g) μ := by
    refine NullMeasurable.aemeasurable ?_
    change Measurable (show NullMeasurableSpace (Vec n) μ → C(K, ℝ) from F g)
    refine ContinuousMap.measurable_iff_eval.2 fun A => ?_
    exact ((hg.1 A).congr ((hFeq g hg).mono fun _ hy => (hy A).symm)).nullMeasurable.measurable'
  let e (k : ℕ) (y : Vec n) : ℝ≥0∞ := ENNReal.ofReal ‖F (V k) y - F f y‖
  have he (k : ℕ) : AEMeasurable (e k) μ :=
    ((hFm (V k) (hV k)).sub (hFm f hf)).norm.ennreal_ofReal
  refine ⟨e, he, ?_, ?_⟩
  · intro k
    filter_upwards [hFeq (V k) (hV k), hFeq f hf] with y hVy hfy A hA
    let AK : K := ⟨A, fun a i => abs_le.mp (hA a i)⟩
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply, hVy AK, hfy AK] using
      (ContinuousMap.norm_coe_le_norm (F (V k) y - F f y) AK)
  · have hElim : ∀ᵐ y ∂μ, Tendsto (fun k => e k y) atTop (𝓝 0) := by
      have hys : ∀ᵐ y ∂μ, ∀ k, InGrowthClass p α₁ α₂ α₃ (V k y) :=
        ae_all_iff.2 fun k => (hV k).2
      have hyq : ∀ᵐ y ∂μ, ∀ k, IsQuasiconvex (V k y) := ae_all_iff.2 hq
      have hyEq : ∀ᵐ y ∂μ, ∀ k, ∀ A : K, F (V k) y A = V k y A :=
        ae_all_iff.2 fun k => hFeq (V k) (hV k)
      filter_upwards [hys, hyq, hyEq, hFeq f hf, hlim] with y hyV hyQ hyVEq hyfEq hyLim
      have hequi := equicontinuous_quasiconvex_restrictions (K := K) hp hpt hyV hyQ
      have hpoint : Tendsto (fun k (A : K) => V k y A) atTop (𝓝 (fun A : K => f y A)) :=
        tendsto_pi_nhds.mpr fun A => hyLim A
      have hu := UniformFun.tendsto_iff_tendstoUniformly.mp
        ((hequi.tendsto_uniformFun_iff_pi atTop (fun A : K => f y A)).mpr hpoint)
      have hUnif : TendstoUniformly (fun k (A : K) => V k y A) (fun A : K => f y A) atTop := by
        simpa only [Function.comp_def, UniformFun.toFun_ofFun] using hu
      have hC : Tendsto (fun k => F (V k) y) atTop (𝓝 (F f y)) := by
        apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
        have hfun : (⇑(F f y)) = (fun A : K => f y A) := funext hyfEq
        simpa only [hyVEq, hfun] using hUnif
      simpa only [e, sub_self, norm_zero, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (hC.sub_const (F f y)).norm
    let G (A : Mat m n) : ℝ := α₃ * (1 + matNorm A ^ p.toReal)
    have hG : Continuous G := continuous_const.mul (continuous_const.add
      ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp continuous_matNorm_entries))
    obtain ⟨M, hM⟩ := hK.bddAbove_image hG.continuousOn
    have hnorm (g : Vec n → Mat m n → ℝ) (hg : InGrowthClassOn p α₁ α₂ α₃ Q g) :
        ∀ᵐ y ∂μ, ‖F g y‖ ≤ max M 0 := by
      filter_upwards [hg.2, hFeq g hg] with y hy hye
      refine (ContinuousMap.norm_le _ (le_max_right M 0)).2 fun A => ?_
      rw [hye A, Real.norm_eq_abs, abs_of_nonneg (hy.2.2.2.2 A).1]
      exact (hy.2.2.2.2 A).2.2.trans ((hM (mem_image_of_mem G A.2)).trans (le_max_left M 0))
    have hbound (k : ℕ) : e k ≤ᵐ[μ] fun _ => ENNReal.ofReal (2 * max M 0) := by
      filter_upwards [hnorm (V k) (hV k), hnorm f hf] with y hyV hyf
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith only [hyV, hyf]))
    have hfin : (∫⁻ y in Q, ENNReal.ofReal (2 * max M 0)) ≠ ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_supercellOpen_one_ne_top n)
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence'
      (f := fun _ => 0) (fun _ => ENNReal.ofReal (2 * max M 0)) he hbound hfin hElim

end GClosure.Registry
