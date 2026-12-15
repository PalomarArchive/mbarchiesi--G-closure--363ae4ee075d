/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import GClosure.Analysis.Compactness.EllipticPdes.Analysis.Mollifier
public import GClosure.Analysis.Compactness.EllipticPdes.Embedding.Convolution
public import GClosure.Analysis.Compactness.EllipticPdes.Sobolev.Graph
public import GClosure.Analysis.Compactness.EllipticPdes.Sobolev.WeakDerivClassical


@[expose] public section
open MeasureTheory Metric Set Filter Topology TopologicalSpace
open ContinuousLinearMap (lsmul)
open scoped NNReal ENNReal Convolution RealInnerProductSpace
noncomputable section
namespace EllipticPdes
/-! ### Mollification in the graph space -/

namespace H1Graph

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Convergence in the graph space from convergence in `L²` of representatives. -/
lemma tendsto_mk_of_tendsto_eLpNorm {ι : Type*} {l : Filter ι} {Φ : ι → H1Graph μ Ω}
    {f : ι → E → ℝ} {g : ι → E → E} {v : E → ℝ} {w : E → E}
    (hv : MemLp v 2 (μ.restrict Ω)) (hw : MemLp w 2 (μ.restrict Ω))
    (hf : ∀ i, ⇑(fnL (Φ i)) =ᵐ[μ.restrict Ω] f i)
    (hg : ∀ i, ⇑(gradL (Φ i)) =ᵐ[μ.restrict Ω] g i)
    (h1 : Tendsto (fun i => eLpNorm (f i - v) 2 (μ.restrict Ω)) l (𝓝 0))
    (h2 : Tendsto (fun i => eLpNorm (g i - w) 2 (μ.restrict Ω)) l (𝓝 0)) :
    Tendsto Φ l (𝓝 (mk (hv.toLp v) (hw.toLp w))) := by
  rw [tendsto_iff, fnL_mk, gradL_mk]
  refine ⟨(Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hv).2 ?_,
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hw).2 ?_⟩
  · exact h1.congr fun i => eLpNorm_congr_ae ((hf i).symm.sub EventuallyEq.rfl)
  · exact h2.congr fun i => eLpNorm_congr_ae ((hg i).symm.sub EventuallyEq.rfl)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A square-integrable function of compact support is integrable. -/
lemma integrable_of_memLp_hasCompactSupport {w : E → ℝ} (hw : MemLp w 2 μ)
    (hwcs : HasCompactSupport w) : Integrable w μ := by
  have : IsFiniteMeasure (μ.restrict (tsupport w)) :=
    isFiniteMeasure_restrict.2 hwcs.measure_lt_top.ne
  have : IntegrableOn w (tsupport w) μ :=
    (hw.mono_measure Measure.restrict_le_self).integrable one_le_two
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport w)).mp this

/-- **Mollifications are test functions.** The mollification of an integrable function of compact
support by a bump whose outer radius thickens the support inside `Ω` is a test function of `Ω`. -/
lemma convolution_normed_mem_testFunctions {w : E → ℝ} (hwint : Integrable w μ)
    (hwcs : HasCompactSupport w) (ρ : ContDiffBump (0 : E))
    (hρ : cthickening ρ.rOut (tsupport w) ⊆ Ω) :
    (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] w) ∈ testFunctions Ω :=
  ⟨contDiff_normed_convolution ρ hwint.locallyIntegrable,
    hasCompactSupport_normed_convolution ρ hwcs,
    (tsupport_normed_convolution_subset ρ hwcs).trans hρ⟩

/-- **Compactly supported classes with `L²` weak gradient lie in `H₀¹`.** A class on the whole
space with an `L²` weak gradient whose support is a compact subset of the open set `Ω` is, with
its gradient, the `H¹` limit of its mollifications, which are test functions of `Ω`. -/
theorem mem_H01_of_hasCompactSupport (hΩ : IsOpen Ω) {w : E → ℝ} {g : E → E}
    (hwg : HasWeakFDerivOn ⊤ w (fun x => innerSL ℝ (g x)) μ)
    (hw : MemLp w 2 μ) (hg : MemLp g 2 μ) (hwcs : HasCompactSupport w)
    (hwΩ : tsupport w ⊆ Ω) :
    mk ((hw.mono_measure Measure.restrict_le_self).toLp w)
      ((hg.mono_measure Measure.restrict_le_self).toLp g) ∈ H01 μ Ω := by
  obtain ⟨δ, hδ, hK'⟩ := IsCompact.exists_cthickening_subset_open hwcs hΩ hwΩ
  have hwint := integrable_of_memLp_hasCompactSupport hw hwcs
  set ρ : ℕ → ContDiffBump (0 : E) := fun n => mollifier hδ n with hρ
  set G : E → E →L[ℝ] ℝ := fun x => innerSL ℝ (g x) with hG
  have hGm : MemLp G 2 μ := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' hg
  have hmem : ∀ n, (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] w ∈ testFunctions Ω :=
    fun n => convolution_normed_mem_testFunctions hwint hwcs _
      ((cthickening_mono (rOut_mollifier_le hδ n) _).trans hK')
  have hfd : ∀ n y, fderiv ℝ ((ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] w) y
      = ((ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] G) y := fun n y => by
    have := hasFDerivAt_convolution_of_forall_integral_eq (K := univ) (u := w) (G := G)
      (by simpa using hwint.locallyIntegrable) (by simpa using hGm.locallyIntegrable one_le_two)
      (fun v ψ hψ hψc hψs => (hwg v).integral_eq hψ hψc hψs) (ρ n)
      (y := y) (subset_univ _)
    simpa using this.fderiv
  refine isClosed_H01.mem_of_tendsto (b := atTop)
    (f := fun n => testGraphₗ μ Ω ⟨_, hmem n⟩) ?_
    (Eventually.of_forall fun n => testGraphₗ_mem_H01 _)
  refine tendsto_mk_of_tendsto_eLpNorm (f := fun n => (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] w)
    (g := fun n => gradient ((ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] w)) _ _
    (fun n => coeFn_fnL_testGraphₗ ⟨_, hmem n⟩) (fun n => coeFn_gradL_testGraphₗ ⟨_, hmem n⟩) ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Embedding.tendsto_eLpNorm_normed_convolution_sub (μ := μ) one_le_two ENNReal.ofNat_ne_top hw
        (φ := ρ) (l := atTop) (tendsto_rOut_mollifier hδ)) (fun _ => zero_le) fun n => ?_
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Embedding.tendsto_eLpNorm_normed_convolution_sub (μ := μ) one_le_two ENNReal.ofNat_ne_top hGm
        (φ := ρ) (l := atTop) (tendsto_rOut_mollifier hδ)) (fun _ => zero_le) fun n => ?_
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_mono_ae (((continuous_gradient_of_mem (hmem n)).aestronglyMeasurable).sub
        hg.aestronglyMeasurable) (Eventually.of_forall fun y => le_of_eq ?_))
    simp only [Pi.sub_apply, gradient, hfd]
    have hy : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ (g y)) = g y :=
      (InnerProductSpace.toDual ℝ E).symm_apply_apply (g y)
    conv_lhs => rw [← hy]
    rw [← map_sub, LinearIsometryEquiv.norm_map]


end H1Graph
end EllipticPdes
