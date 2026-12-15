module

/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import GClosure.Analysis.Compactness.EllipticPdes.Sobolev.Basic
public import GClosure.Foundations.MatrixBasics

@[expose] public section

/-!
# Weak sequential compactness in Hilbert spaces and weighted lower semicontinuity

The weak sequential compactness theorem `exists_weak_subseq_of_bounded` and Mazur's lemma
`mem_closure_convexHull_of_weak_limit` are ported from
`RiemannDynamics/Analysis/WeakLimits/WeakCompactness.lean` (commit `33290e5`, Apache 2.0).

Building on them, we prove:
* `le_liminf_integral_sq_mul_of_weak_limit`: weighted lower semicontinuity of $\int b(x)\,d_k(x)^2\,d\mu$
  under weak $L^2(\mu)$ convergence;
* `memLp_four_and_le_liminf_integral_pow_four_of_weak_limit`: $L^4(\mu)$ membership and weighted
  lower semicontinuity of $\int b(x)\,|r_k(x)|^4\,d\mu$ under weak $L^2(\mu)$ convergence.
-/

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

namespace GClosure.Compactness

/-- **Weak sequential compactness of bounded sequences in a separable Hilbert space.** -/
theorem exists_weak_subseq_of_bounded_of_separable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {x : ℕ → E} {C : ℝ} (hb : ∀ n, ‖x n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (xLim : E), StrictMono φ ∧
      ∀ y : E, Filter.Tendsto (fun k => inner 𝕜 (x (φ k)) y) Filter.atTop
        (nhds (inner 𝕜 xLim y)) := by
  classical
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hb 0)
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq E
  set F : ℕ → (ℕ → 𝕜) := fun n m => inner 𝕜 (x n) (e m) with hF
  set K : Set (ℕ → 𝕜) := Set.univ.pi (fun m => Metric.closedBall (0 : 𝕜) (C * ‖e m‖)) with hK
  have hKcompact : IsCompact K := by
    refine isCompact_univ_pi (fun m => ?_)
    exact isCompact_closedBall (0 : 𝕜) (C * ‖e m‖)
  have hFmem : ∀ n, F n ∈ K := by
    intro n
    rw [hK, Set.mem_univ_pi]
    intro m
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖F n m‖ = ‖inner 𝕜 (x n) (e m)‖ := rfl
      _ ≤ ‖x n‖ * ‖e m‖ := norm_inner_le_norm _ _
      _ ≤ C * ‖e m‖ := by
          gcongr
          exact hb n
  obtain ⟨g, _hgK, φ, hφ, hφtend⟩ := hKcompact.tendsto_subseq hFmem
  have hpt : ∀ m, Tendsto (fun k => inner 𝕜 (x (φ k)) (e m)) atTop (nhds (g m)) := by
    intro m
    have := (tendsto_pi_nhds.mp hφtend) m
    simpa [hF, Function.comp] using this
  have hbφ : ∀ k, ‖x (φ k)‖ ≤ C := fun k => hb (φ k)
  have hcv : ∀ y : E, ∃ L : 𝕜, Tendsto (fun k => inner 𝕜 (x (φ k)) y) atTop (nhds L) := by
    intro y
    have hcauchy : CauchySeq (fun k => inner 𝕜 (x (φ k)) y) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hposC : (0 : ℝ) < C + 1 := by linarith
      obtain ⟨m, hm⟩ : ∃ m, ‖y - e m‖ < ε / (4 * (C + 1)) :=
        (he.exists_dist_lt y (ε := ε / (4 * (C + 1))) (by positivity)).imp fun m hm => by
          rwa [dist_eq_norm] at hm
      have hmid := hpt m
      rw [Metric.tendsto_atTop] at hmid
      obtain ⟨N, hN⟩ := hmid (ε / 4) (by positivity)
      refine ⟨N, fun a ha b hb' => ?_⟩
      have hCstep : ∀ k, ‖inner 𝕜 (x (φ k)) y - inner 𝕜 (x (φ k)) (e m)‖
          ≤ C * ‖y - e m‖ := by
        intro k
        rw [← inner_sub_right]
        calc ‖inner 𝕜 (x (φ k)) (y - e m)‖ ≤ ‖x (φ k)‖ * ‖y - e m‖ := norm_inner_le_norm _ _
          _ ≤ C * ‖y - e m‖ := by gcongr; exact hbφ k
      have hbound : C * ‖y - e m‖ < ε / 4 := by
        have hh : C * ‖y - e m‖ ≤ (C + 1) * ‖y - e m‖ := by nlinarith [norm_nonneg (y - e m)]
        have hlt : (C + 1) * ‖y - e m‖ < (C + 1) * (ε / (4 * (C + 1))) :=
          mul_lt_mul_of_pos_left hm hposC
        have heq : (C + 1) * (ε / (4 * (C + 1))) = ε / 4 := by field_simp
        rw [heq] at hlt
        exact lt_of_le_of_lt hh hlt
      have hyma : dist (inner 𝕜 (x (φ a)) (e m)) (g m) < ε / 4 := hN a ha
      have hymb : dist (inner 𝕜 (x (φ b)) (e m)) (g m) < ε / 4 := hN b hb'
      rw [dist_eq_norm]
      have hsplit :
          inner 𝕜 (x (φ a)) y - inner 𝕜 (x (φ b)) y
            = (inner 𝕜 (x (φ a)) y - inner 𝕜 (x (φ a)) (e m))
              + (inner 𝕜 (x (φ a)) (e m) - g m)
              + (g m - inner 𝕜 (x (φ b)) (e m))
              + (inner 𝕜 (x (φ b)) (e m) - inner 𝕜 (x (φ b)) y) := by ring
      rw [hsplit]
      have h1 := hCstep a
      have h2 := hCstep b
      rw [dist_eq_norm] at hyma hymb
      have hymb' : ‖g m - inner 𝕜 (x (φ b)) (e m)‖ < ε / 4 := by
        rwa [norm_sub_rev] at hymb
      have h4 : ‖inner 𝕜 (x (φ b)) (e m) - inner 𝕜 (x (φ b)) y‖ ≤ C * ‖y - e m‖ := by
        rw [norm_sub_rev]; exact h2
      calc ‖(inner 𝕜 (x (φ a)) y - inner 𝕜 (x (φ a)) (e m))
              + (inner 𝕜 (x (φ a)) (e m) - g m)
              + (g m - inner 𝕜 (x (φ b)) (e m))
              + (inner 𝕜 (x (φ b)) (e m) - inner 𝕜 (x (φ b)) y)‖
            ≤ ‖(inner 𝕜 (x (φ a)) y - inner 𝕜 (x (φ a)) (e m))
                + (inner 𝕜 (x (φ a)) (e m) - g m)
                + (g m - inner 𝕜 (x (φ b)) (e m))‖
              + ‖inner 𝕜 (x (φ b)) (e m) - inner 𝕜 (x (φ b)) y‖ := norm_add_le _ _
        _ ≤ (‖(inner 𝕜 (x (φ a)) y - inner 𝕜 (x (φ a)) (e m))
                + (inner 𝕜 (x (φ a)) (e m) - g m)‖
              + ‖g m - inner 𝕜 (x (φ b)) (e m)‖)
              + ‖inner 𝕜 (x (φ b)) (e m) - inner 𝕜 (x (φ b)) y‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((‖inner 𝕜 (x (φ a)) y - inner 𝕜 (x (φ a)) (e m)‖
              + ‖inner 𝕜 (x (φ a)) (e m) - g m‖)
              + ‖g m - inner 𝕜 (x (φ b)) (e m)‖)
              + ‖inner 𝕜 (x (φ b)) (e m) - inner 𝕜 (x (φ b)) y‖ := by
            gcongr; exact norm_add_le _ _
        _ < ε := by
            nlinarith [h1, h4, hyma, hymb', hbound]
    exact cauchySeq_tendsto_of_complete hcauchy
  set Lfun : E → 𝕜 := fun y => (hcv y).choose with hLfun
  have hLtend : ∀ y, Tendsto (fun k => inner 𝕜 (x (φ k)) y) atTop (nhds (Lfun y)) :=
    fun y => (hcv y).choose_spec
  have hLadd : ∀ y z, Lfun (y + z) = Lfun y + Lfun z := by
    intro y z
    have h1 := hLtend y
    have h2 := hLtend z
    have hsum : Tendsto (fun k => inner 𝕜 (x (φ k)) (y + z)) atTop (nhds (Lfun y + Lfun z)) := by
      have := h1.add h2
      refine this.congr (fun k => ?_)
      rw [inner_add_right]
    exact tendsto_nhds_unique (hLtend (y + z)) hsum
  have hLsmul : ∀ (c : 𝕜) (y), Lfun (c • y) = c • Lfun y := by
    intro c y
    have h1 := hLtend y
    have hsmul : Tendsto (fun k => inner 𝕜 (x (φ k)) (c • y)) atTop (nhds (c • Lfun y)) := by
      have := h1.const_smul c
      refine this.congr (fun k => ?_)
      rw [inner_smul_right]; rfl
    exact tendsto_nhds_unique (hLtend (c • y)) hsmul
  have hLbound : ∀ y, ‖Lfun y‖ ≤ C * ‖y‖ := by
    intro y
    refine le_of_tendsto' ((hLtend y).norm) (fun k => ?_)
    calc ‖inner 𝕜 (x (φ k)) y‖ ≤ ‖x (φ k)‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ C * ‖y‖ := by gcongr; exact hbφ k
  let Llin : E →ₗ[𝕜] 𝕜 :=
    { toFun := Lfun
      map_add' := hLadd
      map_smul' := fun c y => hLsmul c y }
  let Lclm : E →L[𝕜] 𝕜 := Llin.mkContinuous C hLbound
  refine ⟨φ, (InnerProductSpace.toDual 𝕜 E).symm Lclm, hφ, fun y => ?_⟩
  have hrep : inner 𝕜 ((InnerProductSpace.toDual 𝕜 E).symm Lclm) y = Lfun y := by
    rw [InnerProductSpace.toDual_symm_apply]
    change Lclm y = Lfun y
    rfl
  rw [hrep]
  exact hLtend y

/-- **Weak sequential compactness of bounded sequences in any Hilbert space.**
By restricting to the separable closed linear span of `{x n}` and using orthogonal projection,
no global separability hypothesis on `E` is needed. -/
theorem exists_weak_subseq_of_bounded {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {x : ℕ → E} {C : ℝ} (hb : ∀ n, ‖x n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (xLim : E), StrictMono φ ∧
      ∀ y : E, Filter.Tendsto (fun k => inner 𝕜 (x (φ k)) y) Filter.atTop
        (nhds (inner 𝕜 xLim y)) := by
  let U : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have hU_closed : IsClosed (U : Set E) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace U := hU_closed.completeSpace_coe
  have hU_sep : TopologicalSpace.IsSeparable (U : Set E) := by
    rw [Submodule.topologicalClosure_coe]
    exact ((Set.countable_range x).isSeparable.span (R := 𝕜)).closure
  have : TopologicalSpace.SeparableSpace U := hU_sep.separableSpace
  have hxU : ∀ n, x n ∈ U :=
    fun n => Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))
  let x' : ℕ → U := fun n => ⟨x n, hxU n⟩
  have hb' : ∀ n, ‖x' n‖ ≤ C := fun n => hb n
  obtain ⟨φ, uLim, hφ, hweak⟩ := exists_weak_subseq_of_bounded_of_separable (𝕜 := 𝕜) hb'
  refine ⟨φ, (uLim : E), hφ, fun y => ?_⟩
  have ht := hweak (U.orthogonalProjectionOnto y)
  simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using ht

/-- Weak $L^2(\mu)$ convergence of real-valued functions, phrased directly via integral pairings
against $L^2(\mu)$ test functions. -/
def TendstoWeaklyL2On {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ) (fLim : α → ℝ) : Prop :=
  ∀ ψ : α → ℝ, MemLp ψ 2 μ →
    Tendsto (fun k => ∫ x, f k x * ψ x ∂μ) atTop (nhds (∫ x, fLim x * ψ x ∂μ))

theorem TendstoWeaklyL2On.comp_strictMono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {fLim : α → ℝ} (hw : TendstoWeaklyL2On μ f fLim)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoWeaklyL2On μ (fun k => f (φ k)) fLim :=
  fun ψ hψ => (hw ψ hψ).comp hφ.tendsto_atTop

theorem TendstoWeaklyL2On.add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ} {fLim gLim : α → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (hg : ∀ k, MemLp (g k) 2 μ)
    (hfLim : MemLp fLim 2 μ) (hgLim : MemLp gLim 2 μ)
    (hwf : TendstoWeaklyL2On μ f fLim) (hwg : TendstoWeaklyL2On μ g gLim) :
    TendstoWeaklyL2On μ (fun k x => f k x + g k x) (fun x => fLim x + gLim x) := by
  intro ψ hψ
  have h1 := hwf ψ hψ
  have h2 := hwg ψ hψ
  have hsum := h1.add h2
  have hlhs : ∀ k, (∫ x, (f k x + g k x) * ψ x ∂μ) =
      (∫ x, f k x * ψ x ∂μ) + ∫ x, g k x * ψ x ∂μ := by
    intro k
    have hfk : Integrable (fun x => f k x * ψ x) μ := (hf k).integrable_mul hψ
    have hgk : Integrable (fun x => g k x * ψ x) μ := (hg k).integrable_mul hψ
    rw [← integral_add hfk hgk]
    exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)
  have hrhs : (∫ x, (fLim x + gLim x) * ψ x ∂μ) =
      (∫ x, fLim x * ψ x ∂μ) + ∫ x, gLim x * ψ x ∂μ := by
    have hfL : Integrable (fun x => fLim x * ψ x) μ := hfLim.integrable_mul hψ
    have hgL : Integrable (fun x => gLim x * ψ x) μ := hgLim.integrable_mul hψ
    rw [← integral_add hfL hgL]
    exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)
  rw [hrhs]
  exact hsum.congr fun k => (hlhs k).symm

theorem TendstoWeaklyL2On.sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ} {fLim gLim : α → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (hg : ∀ k, MemLp (g k) 2 μ)
    (hfLim : MemLp fLim 2 μ) (hgLim : MemLp gLim 2 μ)
    (hwf : TendstoWeaklyL2On μ f fLim) (hwg : TendstoWeaklyL2On μ g gLim) :
    TendstoWeaklyL2On μ (fun k x => f k x - g k x) (fun x => fLim x - gLim x) := by
  intro ψ hψ
  have h1 := hwf ψ hψ
  have h2 := hwg ψ hψ
  have hsub := h1.sub h2
  have hlhs : ∀ k, (∫ x, (f k x - g k x) * ψ x ∂μ) =
      (∫ x, f k x * ψ x ∂μ) - ∫ x, g k x * ψ x ∂μ := by
    intro k
    have hfk : Integrable (fun x => f k x * ψ x) μ := (hf k).integrable_mul hψ
    have hgk : Integrable (fun x => g k x * ψ x) μ := (hg k).integrable_mul hψ
    rw [← integral_sub hfk hgk]
    exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
  have hrhs : (∫ x, (fLim x - gLim x) * ψ x ∂μ) =
      (∫ x, fLim x * ψ x ∂μ) - ∫ x, gLim x * ψ x ∂μ := by
    have hfL : Integrable (fun x => fLim x * ψ x) μ := hfLim.integrable_mul hψ
    have hgL : Integrable (fun x => gLim x * ψ x) μ := hgLim.integrable_mul hψ
    rw [← integral_sub hfL hgL]
    exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
  rw [hrhs]
  exact hsub.congr fun k => (hlhs k).symm

theorem TendstoWeaklyL2On.mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {fLim : α → ℝ} (hwf : TendstoWeaklyL2On μ f fLim)
    {w : α → ℝ} (hw_meas : AEStronglyMeasurable w μ) {C : ℝ} (hw_bdd : ∀ x, ‖w x‖ ≤ C) :
    TendstoWeaklyL2On μ (fun k x => w x * f k x) (fun x => w x * fLim x) := by
  intro ψ hψ
  have hwψ : MemLp (fun x => w x * ψ x) 2 μ := by
    refine (hψ.norm.const_mul C).mono' (hw_meas.mul hψ.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hw_bdd x) (norm_nonneg (ψ x))
  have h := hwf (fun x => w x * ψ x) hwψ
  have hrhs : (∫ x, fLim x * (w x * ψ x) ∂μ) = ∫ x, (w x * fLim x) * ψ x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hrhs] at h
  exact h.congr fun k => integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem tendstoWeaklyL2On_const {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : α → ℝ) : TendstoWeaklyL2On μ (fun _ => c) c :=
  fun _ _ => tendsto_const_nhds

/-- Extraction of a weakly convergent subsequence in $L^2(\mu)$ from a sequence with bounded
$L^2(\mu)$ integrals. -/
theorem exists_weakL2_subseq_of_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : ℕ → α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) {M : ℝ} (hM0 : 0 ≤ M)
    (hb : ∀ n, ∫ x, (f n x) ^ 2 ∂μ ≤ M) :
    ∃ (φ : ℕ → ℕ) (fLim : α → ℝ), StrictMono φ ∧ MemLp fLim 2 μ ∧
      (∫ x, (fLim x) ^ 2 ∂μ ≤ M) ∧
      TendstoWeaklyL2On μ (fun k => f (φ k)) fLim := by
  let x : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n)
  have hnorm_sq : ∀ n, ‖x n‖ ^ 2 = ∫ a, (f n a) ^ 2 ∂μ := by
    intro n
    rw [L2.norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [(hf n).coeFn_toLp] with a ha
    rw [ha]
  have hnorm_le : ∀ n, ‖x n‖ ≤ Real.sqrt M := by
    intro n
    rw [← Real.sqrt_sq (norm_nonneg (x n)), hnorm_sq n]
    exact Real.sqrt_le_sqrt (hb n)
  obtain ⟨φ, xLim, hφ, hweak⟩ := exists_weak_subseq_of_bounded (𝕜 := ℝ) hnorm_le
  have hxLim_norm : ‖xLim‖ ≤ Real.sqrt M := by
    by_cases h0 : ‖xLim‖ = 0
    · rw [h0]; exact Real.sqrt_nonneg M
    · have hpos : 0 < ‖xLim‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have ht := hweak xLim
      rw [real_inner_self_eq_norm_sq] at ht
      have hle : ‖xLim‖ ^ 2 ≤ Real.sqrt M * ‖xLim‖ := by
        refine le_of_tendsto' ht (fun k => ?_)
        calc ⟪x (φ k), xLim⟫ ≤ ‖x (φ k)‖ * ‖xLim‖ := real_inner_le_norm _ _
          _ ≤ Real.sqrt M * ‖xLim‖ := by gcongr; exact hnorm_le (φ k)
      nlinarith
  have hxLim_sq : ∫ a, (xLim : α → ℝ) a ^ 2 ∂μ ≤ M := by
    rw [← L2.norm_sq_eq_integral_sq]
    calc ‖xLim‖ ^ 2 ≤ (Real.sqrt M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxLim_norm 2
      _ = M := Real.sq_sqrt hM0
  refine ⟨φ, xLim, hφ, Lp.memLp xLim, hxLim_sq, ?_⟩
  intro ψ hψ
  have ht := hweak (hψ.toLp ψ)
  have hlhs : ∀ k, ⟪x (φ k), hψ.toLp ψ⟫ = ∫ a, f (φ k) a * ψ a ∂μ := by
    intro k
    rw [L2.real_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hf (φ k)).coeFn_toLp, hψ.coeFn_toLp] with a ha hb
    rw [ha, hb]
  have hrhs : ⟪xLim, hψ.toLp ψ⟫ = ∫ a, (xLim : α → ℝ) a * ψ a ∂μ := by
    rw [L2.real_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp] with a hb
    rw [hb]
  rw [hrhs] at ht
  exact ht.congr fun k => hlhs k

/-- **Weighted quadratic lower semicontinuity under weak $L^2(\mu)$ convergence.**
Proved directly via the elementary inequality $2 A B - B^2 \le A^2$ tested against truncated
multipliers, avoiding Banach-Steinhaus or Mazur's lemma. -/
theorem le_liminf_integral_sq_mul_of_weak_limit {α : Type*} [MeasurableSpace α] [Nonempty α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {d : ℕ → α → ℝ} {dLim : α → ℝ}
    (hd : ∀ k, MemLp (d k) 2 μ) (hdLim : MemLp dLim 2 μ)
    (hw : TendstoWeaklyL2On μ d dLim)
    {b : α → ℝ} (hb_meas : Measurable b) {C : ℝ}
    (hb_nn : ∀ x, 0 ≤ b x) (hb_le : ∀ x, b x ≤ C)
    {M : ℝ} (hM : ∀ k, ∫ x, b x * (d k x) ^ 2 ∂μ ≤ M) :
    ∫ x, b x * (dLim x) ^ 2 ∂μ ≤
      Filter.liminf (fun k => ∫ x, b x * (d k x) ^ 2 ∂μ) atTop := by
  have hC0 : 0 ≤ C := le_trans (hb_nn (Classical.arbitrary α)) (hb_le (Classical.arbitrary α))
  set ψ : α → ℝ := fun x => b x * dLim x
  have hψ_lp : MemLp ψ 2 μ := by
    refine (hdLim.norm.const_mul C).mono' (hb_meas.aestronglyMeasurable.mul hdLim.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [ψ]
    rw [abs_mul, abs_of_nonneg (hb_nn x)]
    exact mul_le_mul_of_nonneg_right (hb_le x) (abs_nonneg (dLim x))
  have hpair := hw ψ hψ_lp
  have hdLim_int : Integrable (fun x => b x * (dLim x) ^ 2) μ := by
    have h1 : Integrable (fun x => dLim x * ψ x) μ := hdLim.integrable_mul hψ_lp
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp [ψ]; ring
  have hdk_int : ∀ k, Integrable (fun x => b x * (d k x) ^ 2) μ := by
    intro k
    have hsq : Integrable (fun x => (d k x) ^ 2) μ := (hd k).integrable_sq
    refine (hsq.const_mul C).mono' (hb_meas.aestronglyMeasurable.mul hsq.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (b x), abs_of_nonneg (hb_nn x),
      Real.norm_eq_abs ((d k x) ^ 2), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hb_le x) (sq_nonneg _)
  have hpair_rhs : (∫ x, dLim x * ψ x ∂μ) = ∫ x, b x * (dLim x) ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp [ψ]; ring)
  rw [hpair_rhs] at hpair
  set g : ℕ → ℝ := fun k => 2 * (∫ x, d k x * ψ x ∂μ) - ∫ x, b x * (dLim x) ^ 2 ∂μ
  have hg_tendsto : Tendsto g atTop (nhds (∫ x, b x * (dLim x) ^ 2 ∂μ)) := by
    have h := (hpair.const_mul 2).sub_const (∫ x, b x * (dLim x) ^ 2 ∂μ)
    simpa [g, two_mul] using h
  have hg_le : ∀ k, g k ≤ ∫ x, b x * (d k x) ^ 2 ∂μ := by
    intro k
    have h1 : Integrable (fun x => d k x * ψ x) μ := (hd k).integrable_mul hψ_lp
    have h2 : g k = ∫ x, (2 * (d k x * ψ x) - b x * (dLim x) ^ 2) ∂μ := by
      dsimp [g]
      rw [← integral_const_mul, ← integral_sub (h1.const_mul 2) hdLim_int]
    rw [h2]
    refine integral_mono (h1.const_mul 2 |>.sub hdLim_int) (hdk_int k) (fun x => ?_)
    dsimp [ψ]
    have hbx : 0 ≤ b x := hb_nn x
    have hsq : 0 ≤ b x * (d k x - dLim x) ^ 2 := mul_nonneg hbx (sq_nonneg _)
    nlinarith
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k => ∫ x, b x * (d k x) ^ 2 ∂μ) :=
    isCoboundedUnder_ge_of_le atTop (x := M) hM
  calc ∫ x, b x * (dLim x) ^ 2 ∂μ
      = Filter.liminf g atTop := hg_tendsto.liminf_eq.symm
    _ ≤ Filter.liminf (fun k => ∫ x, b x * (d k x) ^ 2 ∂μ) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hg_le)
          hg_tendsto.isBoundedUnder_ge hcobdd

/-- Elementary Young inequality for fourth powers of 2-vectors:
$4 (u_0 v_0 + u_1 v_1) (v_0^2 + v_1^2) \le (u_0^2 + u_1^2)^2 + 3 (v_0^2 + v_1^2)^2$. -/
lemma young_pow_four_vec2 (u₀ u₁ v₀ v₁ : ℝ) :
    4 * ((u₀ * v₀ + u₁ * v₁) * (v₀ ^ 2 + v₁ ^ 2)) ≤
      (u₀ ^ 2 + u₁ ^ 2) ^ 2 + 3 * (v₀ ^ 2 + v₁ ^ 2) ^ 2 := by
  set A := u₀ ^ 2 + u₁ ^ 2
  set B := v₀ ^ 2 + v₁ ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hcs : 2 * (u₀ * v₀ + u₁ * v₁) ≤ A + B := by
    have h1 : A + B - 2 * (u₀ * v₀ + u₁ * v₁) = (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 := by
      dsimp [A, B]; ring
    linarith [sq_nonneg (u₀ - v₀), sq_nonneg (u₁ - v₁)]
  have hprod : 2 * ((u₀ * v₀ + u₁ * v₁) * B) ≤ (A + B) * B := by
    nlinarith
  have hquad : 2 * ((A + B) * B) ≤ A ^ 2 + 3 * B ^ 2 := by
    have h2 : A ^ 2 + 3 * B ^ 2 - 2 * ((A + B) * B) = (A - B) ^ 2 := by ring
    linarith [sq_nonneg (A - B)]
  linarith

/-- **Quartic $L^4(\mu)$ membership and weighted lower semicontinuity under weak $L^2(\mu)$
convergence.**
Given a sequence of 2-vector fields $r_k \rightharpoonup r_\infty$ weakly in $L^2(\mu)$ on a finite
measure space $\mu$ with $\int b(x)\,|r_k(x)|^4\,d\mu \le M$ where $1 \le b(x) \le C$, we test
against the truncated bounded functions $\mathbf{1}_{\{|r_\infty| \le N\}}\,b(x)\,|r_\infty(x)|^2\,r_\infty(x)$
and apply `young_pow_four_vec2` + Monotone Convergence (`lintegral_iSup`) to deduce both
`MemLp (fun x => rLim x i) 4 μ` and
$\int b(x)\,|r_\infty(x)|^4\,d\mu \le \liminf_{k \to \infty} \int b(x)\,|r_k(x)|^4\,d\mu$. -/
theorem memLp_four_and_le_liminf_integral_pow_four_of_weak_limit
    {α : Type*} [MeasurableSpace α] [Nonempty α] {μ : Measure α} [IsFiniteMeasure μ]
    {r : ℕ → α → GClosure.Foundations.Vec 2}
    {rLim : α → GClosure.Foundations.Vec 2}
    (hr_lp : ∀ k i, MemLp (fun x => r k x i) 4 μ)
    (hrLim_lp2 : ∀ i, MemLp (fun x => rLim x i) 2 μ)
    (hw : ∀ i, TendstoWeaklyL2On μ (fun k x => r k x i) (fun x => rLim x i))
    {b : α → ℝ} (hb_meas : Measurable b) {C : ℝ}
    (hb_one : ∀ x, 1 ≤ b x) (hb_le : ∀ x, b x ≤ C)
    {M : ℝ} (hM : ∀ k, ∫ x, b x * (GClosure.Foundations.vecNorm (r k x)) ^ 4 ∂μ ≤ M) :
    (∀ i, MemLp (fun x => rLim x i) 4 μ) ∧
      ∫ x, b x * (GClosure.Foundations.vecNorm (rLim x)) ^ 4 ∂μ ≤
        Filter.liminf (fun k => ∫ x, b x * (GClosure.Foundations.vecNorm (r k x)) ^ 4 ∂μ) atTop := by
  have hb_nn : ∀ x, 0 ≤ b x := fun x => le_trans zero_le_one (hb_one x)
  have hC1 : 1 ≤ C := le_trans (hb_one (Classical.arbitrary α)) (hb_le (Classical.arbitrary α))
  -- Step 1: Work with strongly measurable representatives of `rLim 0` and `rLim 1`
  set u₀ : α → ℝ := (hrLim_lp2 0).aestronglyMeasurable.mk (fun x => rLim x 0)
  set u₁ : α → ℝ := (hrLim_lp2 1).aestronglyMeasurable.mk (fun x => rLim x 1)
  have hu₀_meas : Measurable u₀ := (hrLim_lp2 0).aestronglyMeasurable.measurable_mk
  have hu₁_meas : Measurable u₁ := (hrLim_lp2 1).aestronglyMeasurable.measurable_mk
  have hu₀_ae : (fun x => rLim x 0) =ᵐ[μ] u₀ := (hrLim_lp2 0).aestronglyMeasurable.ae_eq_mk
  have hu₁_ae : (fun x => rLim x 1) =ᵐ[μ] u₁ := (hrLim_lp2 1).aestronglyMeasurable.ae_eq_mk
  set S : α → ℝ := fun x => u₀ x ^ 2 + u₁ x ^ 2
  have hS_meas : Measurable S := (hu₀_meas.pow_const 2).add (hu₁_meas.pow_const 2)
  have hS_nn : ∀ x, 0 ≤ S x := fun x => by dsimp [S]; positivity
  -- Truncation sets `E N = {x | S x ≤ N}`
  let E : ℕ → Set α := fun N => {x | S x ≤ (N : ℝ)}
  have hE_meas : ∀ N, MeasurableSet (E N) :=
    fun N => measurableSet_le hS_meas measurable_const
  -- Step 2: Integrability of each `b x * (vecNorm (r k x)) ^ 4`
  have hrk_int : ∀ k, Integrable (fun x => b x * (GClosure.Foundations.vecNorm (r k x)) ^ 4) μ := by
    intro k
    have h04 : Integrable (fun x => (r k x 0) ^ 4) μ := by
      have h := (hr_lp k 0).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
      simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h
    have h14 : Integrable (fun x => (r k x 1) ^ 4) μ := by
      have h := (hr_lp k 1).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
      simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h
    have hdom : Integrable (fun x => C * (2 * (r k x 0) ^ 4 + 2 * (r k x 1) ^ 4)) μ :=
      ((h04.const_mul 2).add (h14.const_mul 2)).const_mul C
    have hm0 := (hr_lp k 0).aestronglyMeasurable
    have hm1 := (hr_lp k 1).aestronglyMeasurable
    have hm_integrand : AEStronglyMeasurable
        (fun x => b x * (GClosure.Foundations.vecNorm (r k x)) ^ 4) μ := by
      have h_eq : (fun x => b x * (GClosure.Foundations.vecNorm (r k x)) ^ 4) =
          fun x => b x * ((r k x 0) ^ 2 + (r k x 1) ^ 2) ^ 2 := by
        funext x; rw [GClosure.Foundations.vecNorm_pow_four_two]
      rw [h_eq]
      exact hb_meas.aestronglyMeasurable.mul (((hm0.pow 2).add (hm1.pow 2)).pow 2)
    refine hdom.mono' hm_integrand (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb_nn x) (by positivity)),
      GClosure.Foundations.vecNorm_pow_four_two]
    have hsq : ((r k x 0) ^ 2 + (r k x 1) ^ 2) ^ 2 ≤ 2 * (r k x 0) ^ 4 + 2 * (r k x 1) ^ 4 := by
      nlinarith [sq_nonneg ((r k x 0) ^ 2 - (r k x 1) ^ 2)]
    exact (mul_le_mul_of_nonneg_right (hb_le x) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hsq (by linarith))
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun k => ∫ x, b x * (GClosure.Foundations.vecNorm (r k x)) ^ 4 ∂μ) :=
    isCoboundedUnder_ge_of_le atTop (x := M) hM
  -- Step 3: Truncated test bound for every `N : ℕ`
  have h_trunc_le : ∀ N : ℕ,
      ∫ x, (E N).indicator (fun x => b x * (S x) ^ 2) x ∂μ ≤
        Filter.liminf (fun k => ∫ x, b x * (GClosure.Foundations.vecNorm (r k x)) ^ 4 ∂μ) atTop := by
    intro N
    set ψ₀ : α → ℝ := (E N).indicator (fun x => b x * S x * u₀ x)
    set ψ₁ : α → ℝ := (E N).indicator (fun x => b x * S x * u₁ x)
    have hψ₀_meas : Measurable ψ₀ :=
      ((hb_meas.mul hS_meas).mul hu₀_meas).indicator (hE_meas N)
    have hψ₁_meas : Measurable ψ₁ :=
      ((hb_meas.mul hS_meas).mul hu₁_meas).indicator (hE_meas N)
    have hψ₀_bdd : ∀ x, ‖ψ₀ x‖ ≤ C * (N : ℝ) * ((N : ℝ) + 1) := by
      intro x
      by_cases hx : x ∈ E N
      · rw [Real.norm_eq_abs]
        dsimp [ψ₀]
        rw [indicator_of_mem hx, abs_mul, abs_mul,
          abs_of_nonneg (hb_nn x), abs_of_nonneg (hS_nn x)]
        have hSx : S x ≤ (N : ℝ) := hx
        have hu0 : |u₀ x| ≤ (N : ℝ) + 1 := by
          have h1 : (u₀ x) ^ 2 ≤ (N : ℝ) := by dsimp [S] at hSx; nlinarith [sq_nonneg (u₁ x)]
          have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have h2 : (u₀ x) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
          exact abs_le.mpr (abs_le_of_sq_le_sq' h2 (by positivity))
        exact mul_le_mul (mul_le_mul (hb_le x) hSx (hS_nn x) (by linarith)) hu0 (abs_nonneg _)
          (by positivity)
      · rw [Real.norm_eq_abs]
        dsimp [ψ₀]
        rw [indicator_of_notMem hx, abs_zero]
        positivity
    have hψ₁_bdd : ∀ x, ‖ψ₁ x‖ ≤ C * (N : ℝ) * ((N : ℝ) + 1) := by
      intro x
      by_cases hx : x ∈ E N
      · rw [Real.norm_eq_abs]
        dsimp [ψ₁]
        rw [indicator_of_mem hx, abs_mul, abs_mul,
          abs_of_nonneg (hb_nn x), abs_of_nonneg (hS_nn x)]
        have hSx : S x ≤ (N : ℝ) := hx
        have hu1 : |u₁ x| ≤ (N : ℝ) + 1 := by
          have h1 : (u₁ x) ^ 2 ≤ (N : ℝ) := by dsimp [S] at hSx; nlinarith [sq_nonneg (u₀ x)]
          have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have h2 : (u₁ x) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
          exact abs_le.mpr (abs_le_of_sq_le_sq' h2 (by positivity))
        exact mul_le_mul (mul_le_mul (hb_le x) hSx (hS_nn x) (by linarith)) hu1 (abs_nonneg _)
          (by positivity)
      · rw [Real.norm_eq_abs]
        dsimp [ψ₁]
        rw [indicator_of_notMem hx, abs_zero]
        positivity
    have hψ₀_lp : MemLp ψ₀ 2 μ :=
      MemLp.of_bound hψ₀_meas.aestronglyMeasurable (C * (N : ℝ) * ((N : ℝ) + 1))
        (Eventually.of_forall hψ₀_bdd)
    have hψ₁_lp : MemLp ψ₁ 2 μ :=
      MemLp.of_bound hψ₁_meas.aestronglyMeasurable (C * (N : ℝ) * ((N : ℝ) + 1))
        (Eventually.of_forall hψ₁_bdd)
    have h_ind_int : Integrable ((E N).indicator (fun x => b x * (S x) ^ 2)) μ := by
      refine Integrable.of_bound
        (((hb_meas.mul (hS_meas.pow_const 2)).indicator (hE_meas N)).aestronglyMeasurable)
        (C * (N : ℝ) ^ 2) (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ E N
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb_nn x) (sq_nonneg _))]
        have hSx : S x ≤ (N : ℝ) := hx
        exact mul_le_mul (hb_le x) (pow_le_pow_left₀ (hS_nn x) hSx 2) (sq_nonneg _) (by linarith)
      · rw [indicator_of_notMem hx, norm_zero]
        positivity
    set I_N : ℝ := ∫ x, (E N).indicator (fun x => b x * (S x) ^ 2) x ∂μ
    have hpair0 := hw 0 ψ₀ hψ₀_lp
    have hpair1 := hw 1 ψ₁ hψ₁_lp
    have hpair_sum : Tendsto
        (fun k => (∫ x, r k x 0 * ψ₀ x ∂μ) + (∫ x, r k x 1 * ψ₁ x ∂μ))
        atTop (nhds I_N) := by
      have h := hpair0.add hpair1
      have hrhs : (∫ x, rLim x 0 * ψ₀ x ∂μ) + (∫ x, rLim x 1 * ψ₁ x ∂μ) = I_N := by
        have hintL0 : Integrable (fun x => rLim x 0 * ψ₀ x) μ := (hrLim_lp2 0).integrable_mul hψ₀_lp
        have hintL1 : Integrable (fun x => rLim x 1 * ψ₁ x) μ := (hrLim_lp2 1).integrable_mul hψ₁_lp
        rw [← integral_add hintL0 hintL1]
        refine integral_congr_ae ?_
        filter_upwards [hu₀_ae, hu₁_ae] with x hx0 hx1
        rw [hx0, hx1]
        by_cases hx : x ∈ E N
        · simp only [ψ₀, ψ₁, indicator_of_mem hx, S]
          ring
        · simp [ψ₀, ψ₁, indicator_of_notMem hx]
      rwa [hrhs] at h
    set g : ℕ → ℝ := fun k =>
      4 * ((∫ x, r k x 0 * ψ₀ x ∂μ) + (∫ x, r k x 1 * ψ₁ x ∂μ)) - 3 * I_N
    have hg_tendsto : Tendsto g atTop (nhds I_N) := by
      have h := (hpair_sum.const_mul 4).sub_const (3 * I_N)
      have heq : 4 * I_N - 3 * I_N = I_N := by ring
      rwa [heq] at h
    have hg_le : ∀ k, g k ≤ ∫ x, b x * (GClosure.Foundations.vecNorm (r k x)) ^ 4 ∂μ := by
      intro k
      have hint0 : Integrable (fun x => r k x 0 * ψ₀ x) μ :=
        (hr_lp k 0).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4) |>.integrable_mul hψ₀_lp
      have hint1 : Integrable (fun x => r k x 1 * ψ₁ x) μ :=
        (hr_lp k 1).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4) |>.integrable_mul hψ₁_lp
      have hint01 : Integrable (fun x => 4 * (r k x 0 * ψ₀ x + r k x 1 * ψ₁ x)) μ :=
        (Integrable.add hint0 hint1).const_mul 4
      have hint_ind3 : Integrable (fun x => 3 * (E N).indicator (fun x => b x * (S x) ^ 2) x) μ :=
        h_ind_int.const_mul 3
      have hg_eq : g k = ∫ x, (4 * (r k x 0 * ψ₀ x + r k x 1 * ψ₁ x) -
          3 * (E N).indicator (fun x => b x * (S x) ^ 2) x) ∂μ := by
        dsimp [g, I_N]
        rw [← integral_add hint0 hint1, ← integral_const_mul, ← integral_const_mul,
          ← integral_sub hint01 hint_ind3]
      rw [hg_eq]
      refine integral_mono (hint01.sub hint_ind3)
        (hrk_int k) (fun x => ?_)
      rw [GClosure.Foundations.vecNorm_pow_four_two]
      by_cases hx : x ∈ E N
      · simp only [ψ₀, ψ₁, indicator_of_mem hx]
        have hy := young_pow_four_vec2 (r k x 0) (r k x 1) (u₀ x) (u₁ x)
        have hbx : 0 ≤ b x := hb_nn x
        dsimp [S]
        nlinarith
      · simp only [ψ₀, ψ₁, indicator_of_notMem hx, mul_zero, add_zero, sub_zero]
        exact mul_nonneg (hb_nn x) (by positivity)
    calc I_N = Filter.liminf g atTop := hg_tendsto.liminf_eq.symm
      _ ≤ Filter.liminf (fun k => ∫ x, b x * (GClosure.Foundations.vecNorm (r k x)) ^ 4 ∂μ) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hg_le)
            hg_tendsto.isBoundedUnder_ge hcobdd
  -- Step 4: Pass `N → ∞` via `lintegral_iSup` to obtain finite `L^4` norm and the liminf bound
  set L_inf := Filter.liminf (fun k => ∫ x, b x * (GClosure.Foundations.vecNorm (r k x)) ^ 4 ∂μ) atTop
  have hL_inf_nn : 0 ≤ L_inf := by
    refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := M) hM)
      (Eventually.of_forall fun k => integral_nonneg fun x => mul_nonneg (hb_nn x) (by positivity))
  have h_lintegral_N : ∀ N : ℕ,
      (∫⁻ x, ENNReal.ofReal ((E N).indicator (fun x => b x * (S x) ^ 2) x) ∂μ) ≤
        ENNReal.ofReal L_inf := by
    intro N
    have h_ind_int : Integrable ((E N).indicator (fun x => b x * (S x) ^ 2)) μ := by
      refine Integrable.of_bound
        (((hb_meas.mul (hS_meas.pow_const 2)).indicator (hE_meas N)).aestronglyMeasurable)
        (C * (N : ℝ) ^ 2) (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ E N
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb_nn x) (sq_nonneg _))]
        have hSx : S x ≤ (N : ℝ) := hx
        exact mul_le_mul (hb_le x) (pow_le_pow_left₀ (hS_nn x) hSx 2) (sq_nonneg _) (by linarith)
      · rw [indicator_of_notMem hx, norm_zero]
        positivity
    have h_nn : 0 ≤ᵐ[μ] (E N).indicator (fun x => b x * (S x) ^ 2) := by
      refine Eventually.of_forall fun x => ?_
      change 0 ≤ (E N).indicator (fun x => b x * (S x) ^ 2) x
      by_cases hx : x ∈ E N
      · rw [indicator_of_mem hx]; exact mul_nonneg (hb_nn x) (sq_nonneg _)
      · rw [indicator_of_notMem hx]
    rw [← ofReal_integral_eq_lintegral_ofReal h_ind_int h_nn]
    exact ENNReal.ofReal_le_ofReal (h_trunc_le N)
  have h_iSup_eq : ∀ x,
      (⨆ N : ℕ, ENNReal.ofReal ((E N).indicator (fun x => b x * (S x) ^ 2) x)) =
        ENNReal.ofReal (b x * (S x) ^ 2) := by
    intro x
    apply le_antisymm
    · refine iSup_le fun N => ENNReal.ofReal_le_ofReal ?_
      by_cases hx : x ∈ E N
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]; exact mul_nonneg (hb_nn x) (sq_nonneg _)
    · obtain ⟨N, hN⟩ := exists_nat_ge (S x)
      have hx : x ∈ E N := hN
      refine le_trans ?_ (le_iSup (fun N : ℕ =>
        ENNReal.ofReal ((E N).indicator (fun x => b x * (S x) ^ 2) x)) N)
      rw [indicator_of_mem hx]
  have h_mono : Monotone (fun N x => ENNReal.ofReal ((E N).indicator (fun x => b x * (S x) ^ 2) x)) := by
    intro N₁ N₂ h12 x
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx1 : x ∈ E N₁
    · have hSx1 : S x ≤ (N₁ : ℝ) := hx1
      have hx2 : x ∈ E N₂ := le_trans hSx1 (Nat.cast_le.mpr h12)
      rw [indicator_of_mem hx1, indicator_of_mem hx2]
    · rw [indicator_of_notMem hx1]
      by_cases hx2 : x ∈ E N₂
      · rw [indicator_of_mem hx2]; exact mul_nonneg (hb_nn x) (sq_nonneg _)
      · rw [indicator_of_notMem hx2]
  have h_lintegral_full :
      (∫⁻ x, ENNReal.ofReal (b x * (S x) ^ 2) ∂μ) ≤ ENNReal.ofReal L_inf := by
    calc (∫⁻ x, ENNReal.ofReal (b x * (S x) ^ 2) ∂μ)
        = ∫⁻ x, (⨆ N : ℕ, ENNReal.ofReal ((E N).indicator (fun x => b x * (S x) ^ 2) x)) ∂μ :=
          lintegral_congr fun x => (h_iSup_eq x).symm
      _ = ⨆ N : ℕ, ∫⁻ x, ENNReal.ofReal ((E N).indicator (fun x => b x * (S x) ^ 2) x) ∂μ :=
          lintegral_iSup (fun N =>
            ((hb_meas.mul (hS_meas.pow_const 2)).indicator (hE_meas N)).ennreal_ofReal) h_mono
      _ ≤ ENNReal.ofReal L_inf := iSup_le h_lintegral_N
  have hS2_int : Integrable (fun x => b x * (S x) ^ 2) μ := by
    have hm : AEStronglyMeasurable (fun x => b x * (S x) ^ 2) μ :=
      (hb_meas.mul (hS_meas.pow_const 2)).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => mul_nonneg (hb_nn x) (sq_nonneg _))]
    exact lt_of_le_of_lt h_lintegral_full ENNReal.ofReal_lt_top
  -- Deduce `MemLp (rLim · i) 4 μ` for `i = 0, 1`
  have h_memLp4 : ∀ i : Fin 2, MemLp (fun x => rLim x i) 4 μ := by
    intro i
    have hi_meas : AEStronglyMeasurable (fun x => rLim x i) μ :=
      (hrLim_lp2 i).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hi_meas (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)]
    simp_rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine hS2_int.mono' (hi_meas.norm.pow 4) ?_
    filter_upwards [hu₀_ae, hu₁_ae] with x hx0 hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Even.pow_abs (by decide : Even 4)]
    have h1 : 1 * (S x) ^ 2 ≤ b x * (S x) ^ 2 :=
      mul_le_mul_of_nonneg_right (hb_one x) (sq_nonneg _)
    have hpow4 : ∀ a : ℝ, a ^ 4 = (a ^ 2) ^ 2 := fun a => by ring
    fin_cases i
    · change (rLim x 0) ^ 4 ≤ b x * (S x) ^ 2
      rw [hx0, hpow4]
      dsimp [S] at h1
      nlinarith [sq_nonneg (u₀ x), sq_nonneg (u₁ x)]
    · change (rLim x 1) ^ 4 ≤ b x * (S x) ^ 2
      rw [hx1, hpow4]
      dsimp [S] at h1
      nlinarith [sq_nonneg (u₀ x), sq_nonneg (u₁ x)]
  refine ⟨h_memLp4, ?_⟩
  have h_ae_eq : (fun x => b x * (GClosure.Foundations.vecNorm (rLim x)) ^ 4) =ᵐ[μ]
      (fun x => b x * (S x) ^ 2) := by
    filter_upwards [hu₀_ae, hu₁_ae] with x hx0 hx1
    rw [GClosure.Foundations.vecNorm_pow_four_two, hx0, hx1]
  rw [integral_congr_ae h_ae_eq,
    ← ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (hb_nn x) (sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hS2_int
      (Eventually.of_forall fun x => mul_nonneg (hb_nn x) (sq_nonneg _))]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lintegral_full).trans_eq
    (ENNReal.toReal_ofReal hL_inf_nn)

/-- Product of two $L^4(\mu)$ real-valued functions belongs to $L^2(\mu)$. -/
theorem memLp_two_mul_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun x => f x * g x) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x => f x * g x) μ :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  simp_rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hf4 : Integrable (fun x => (f x) ^ 4) μ := by
    have h := hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h
  have hg4 : Integrable (fun x => (g x) ^ 4) μ := by
    have h := hg.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h
  refine (hf4.add hg4).mono' (hmeas.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Even.pow_abs (by decide : Even 2)]
  change (f x * g x) ^ 2 ≤ (f x) ^ 4 + (g x) ^ 4
  nlinarith [sq_nonneg ((f x) ^ 2 - (g x) ^ 2)]

end GClosure.Compactness
