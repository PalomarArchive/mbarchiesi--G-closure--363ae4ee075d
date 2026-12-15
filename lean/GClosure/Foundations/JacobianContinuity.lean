module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import GClosure.Foundations.PeriodicCorrector2D
public import GClosure.Analysis.Compactness.Rellich
public import GClosure.Analysis.Compactness.WeakGradientBridge

@[expose] public section

/-!
# Jacobian continuity and Rellich compactness for periodic correctors

Weak continuity of the 2x2 Jacobian determinant and Rellich compactness for periodic
correctors on (0,L)^2. The results do not depend on the energy density.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace GClosure.Foundations

/-! ## 1. Distributional Jacobian Identity and Weak Continuity of the $2 \times 2$ Determinant -/

/-- Smooth distributional Jacobian identity on $\mathbb{R}^2$: for $W_0, W_1 \in C^\infty(\mathbb{R}^2)$
and $\psi \in C^\infty_c(\mathbb{R}^2)$,
$\int_{\mathbb{R}^2} (\partial_0 W_0\,\partial_1 W_1 - \partial_1 W_0\,\partial_0 W_1)\,\psi =
  -\int_{\mathbb{R}^2} W_0\,(\partial_1 W_1\,\partial_0 \psi - \partial_0 W_1\,\partial_1 \psi)$. -/
theorem integral_jacobian_mul_eq_neg_integral_of_contDiff
    {W₀ W₁ ψ : Vec 2 → ℝ}
    (hW₀ : ContDiff ℝ (⊤ : ℕ∞) W₀) (hW₁ : ContDiff ℝ (⊤ : ℕ∞) W₁)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    (∫ x : Vec 2,
      ((fderiv ℝ W₀ x) (basisVec 0) * (fderiv ℝ W₁ x) (basisVec 1) -
        (fderiv ℝ W₀ x) (basisVec 1) * (fderiv ℝ W₁ x) (basisVec 0)) * ψ x) =
      -∫ x : Vec 2,
        W₀ x * ((fderiv ℝ W₁ x) (basisVec 1) * (fderiv ℝ ψ x) (basisVec 0) -
          (fderiv ℝ W₁ x) (basisVec 0) * (fderiv ℝ ψ x) (basisVec 1)) := by
  let e₀ : Vec 2 := basisVec 0
  let e₁ : Vec 2 := basisVec 1
  let d₀W₀ : Vec 2 → ℝ := fun x => (fderiv ℝ W₀ x) e₀
  let d₁W₀ : Vec 2 → ℝ := fun x => (fderiv ℝ W₀ x) e₁
  let d₀W₁ : Vec 2 → ℝ := fun x => (fderiv ℝ W₁ x) e₀
  let d₁W₁ : Vec 2 → ℝ := fun x => (fderiv ℝ W₁ x) e₁
  let d₀ψ : Vec 2 → ℝ := fun x => (fderiv ℝ ψ x) e₀
  let d₁ψ : Vec 2 → ℝ := fun x => (fderiv ℝ ψ x) e₁
  have hW₀_diff : Differentiable ℝ W₀ := hW₀.differentiable (by simp)
  have hW₁_diff : Differentiable ℝ W₁ := hW₁.differentiable (by simp)
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hd₀W₁_smooth : ContDiff ℝ (⊤ : ℕ∞) d₀W₁ :=
    (hW₁.fderiv_right (by simp)).clm_apply contDiff_const
  have hd₁W₁_smooth : ContDiff ℝ (⊤ : ℕ∞) d₁W₁ :=
    (hW₁.fderiv_right (by simp)).clm_apply contDiff_const
  have hd₀W₁_diff : Differentiable ℝ d₀W₁ := hd₀W₁_smooth.differentiable (by simp)
  have hd₁W₁_diff : Differentiable ℝ d₁W₁ := hd₁W₁_smooth.differentiable (by simp)
  have hd₀W₀_cont : Continuous d₀W₀ := (hW₀.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₁W₀_cont : Continuous d₁W₀ := (hW₀.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₀W₁_cont : Continuous d₀W₁ := hd₀W₁_smooth.continuous
  have hd₁W₁_cont : Continuous d₁W₁ := hd₁W₁_smooth.continuous
  have hd₀ψ_cont : Continuous d₀ψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₁ψ_cont : Continuous d₁ψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₀ψ_supp : HasCompactSupport d₀ψ := hψc.fderiv_apply (𝕜 := ℝ) e₀
  have hd₁ψ_supp : HasCompactSupport d₁ψ := hψc.fderiv_apply (𝕜 := ℝ) e₁
  let Φ₀ : Vec 2 → ℝ := fun x => d₁W₁ x * ψ x
  let Φ₁ : Vec 2 → ℝ := fun x => d₀W₁ x * ψ x
  have hΦ₀_diff : Differentiable ℝ Φ₀ := hd₁W₁_diff.mul hψ_diff
  have hΦ₁_diff : Differentiable ℝ Φ₁ := hd₀W₁_diff.mul hψ_diff
  have hΦ₀_cont : Continuous Φ₀ := hd₁W₁_cont.mul hψ.continuous
  have hΦ₁_cont : Continuous Φ₁ := hd₀W₁_cont.mul hψ.continuous
  have hΦ₀_supp : HasCompactSupport Φ₀ := hψc.mul_left
  have hΦ₁_supp : HasCompactSupport Φ₁ := hψc.mul_left
  have hd₀Φ₀_cont : Continuous (fun x => (fderiv ℝ Φ₀ x) e₀) :=
    ((hd₁W₁_smooth.mul hψ).continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₁Φ₁_cont : Continuous (fun x => (fderiv ℝ Φ₁ x) e₁) :=
    ((hd₀W₁_smooth.mul hψ).continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₀Φ₀_supp : HasCompactSupport (fun x => (fderiv ℝ Φ₀ x) e₀) :=
    hΦ₀_supp.fderiv_apply (𝕜 := ℝ) e₀
  have hd₁Φ₁_supp : HasCompactSupport (fun x => (fderiv ℝ Φ₁ x) e₁) :=
    hΦ₁_supp.fderiv_apply (𝕜 := ℝ) e₁
  have hint_lhs0 : Integrable (fun x => d₀W₀ x * Φ₀ x) volume :=
    (hd₀W₀_cont.mul hΦ₀_cont).integrable_of_hasCompactSupport hΦ₀_supp.mul_left
  have hint_lhs1 : Integrable (fun x => d₁W₀ x * Φ₁ x) volume :=
    (hd₁W₀_cont.mul hΦ₁_cont).integrable_of_hasCompactSupport hΦ₁_supp.mul_left
  have hint_rhs0 : Integrable (fun x => W₀ x * (fderiv ℝ Φ₀ x) e₀) volume :=
    (hW₀.continuous.mul hd₀Φ₀_cont).integrable_of_hasCompactSupport hd₀Φ₀_supp.mul_left
  have hint_rhs1 : Integrable (fun x => W₀ x * (fderiv ℝ Φ₁ x) e₁) volume :=
    (hW₀.continuous.mul hd₁Φ₁_cont).integrable_of_hasCompactSupport hd₁Φ₁_supp.mul_left
  have hint_prod0 : Integrable (fun x => W₀ x * Φ₀ x) volume :=
    (hW₀.continuous.mul hΦ₀_cont).integrable_of_hasCompactSupport hΦ₀_supp.mul_left
  have hint_prod1 : Integrable (fun x => W₀ x * Φ₁ x) volume :=
    (hW₀.continuous.mul hΦ₁_cont).integrable_of_hasCompactSupport hΦ₁_supp.mul_left
  have hibp0 : (∫ x, W₀ x * (fderiv ℝ Φ₀ x) e₀) = -∫ x, d₀W₀ x * Φ₀ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hint_lhs0 hint_rhs0 hint_prod0
      (fun x _ => hW₀_diff.differentiableAt) (fun x _ => hΦ₀_diff.differentiableAt)
  have hibp1 : (∫ x, W₀ x * (fderiv ℝ Φ₁ x) e₁) = -∫ x, d₁W₀ x * Φ₁ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hint_lhs1 hint_rhs1 hint_prod1
      (fun x _ => hW₀_diff.differentiableAt) (fun x _ => hΦ₁_diff.differentiableAt)
  -- Symmetry of second derivatives of `W₁`: `∂₀(∂₁ W₁) = ∂₁(∂₀ W₁)`
  have hsymm : ∀ x : Vec 2, (fderiv ℝ d₁W₁ x) e₀ = (fderiv ℝ d₀W₁ x) e₁ := by
    intro x
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ W₁) x :=
      ((hW₁.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero).differentiableAt
    have hd1 : HasFDerivAt d₁W₁
        ((ContinuousLinearMap.apply ℝ ℝ e₁).comp (fderiv ℝ (fderiv ℝ W₁) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp x hfd2.hasFDerivAt
    have hd0 : HasFDerivAt d₀W₁
        ((ContinuousLinearMap.apply ℝ ℝ e₀).comp (fderiv ℝ (fderiv ℝ W₁) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt.comp x hfd2.hasFDerivAt
    rw [hd1.fderiv, hd0.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (ContDiffAt.isSymmSndFDerivAt hW₁.contDiffAt (by simp)).eq e₀ e₁
  have hΦ_diff_eq : ∀ x : Vec 2,
      W₀ x * (fderiv ℝ Φ₀ x) e₀ - W₀ x * (fderiv ℝ Φ₁ x) e₁ =
        W₀ x * (d₁W₁ x * d₀ψ x - d₀W₁ x * d₁ψ x) := by
    intro x
    have h0 : (fderiv ℝ Φ₀ x) e₀ = (fderiv ℝ d₁W₁ x) e₀ * ψ x + d₁W₁ x * d₀ψ x := by
      change (fderiv ℝ (d₁W₁ * ψ) x) e₀ = _
      rw [fderiv_mul (hd₁W₁_diff x) (hψ_diff x)]
      simp only [add_apply, smul_apply, smul_eq_mul, d₀ψ]
      ring
    have h1 : (fderiv ℝ Φ₁ x) e₁ = (fderiv ℝ d₀W₁ x) e₁ * ψ x + d₀W₁ x * d₁ψ x := by
      change (fderiv ℝ (d₀W₁ * ψ) x) e₁ = _
      rw [fderiv_mul (hd₀W₁_diff x) (hψ_diff x)]
      simp only [add_apply, smul_apply, smul_eq_mul, d₁ψ]
      ring
    rw [h0, h1, hsymm x]
    ring
  have hlhs_split :
      (∫ x, (d₀W₀ x * d₁W₁ x - d₁W₀ x * d₀W₁ x) * ψ x) =
        (∫ x, d₀W₀ x * Φ₀ x) - ∫ x, d₁W₀ x * Φ₁ x := by
    rw [← integral_sub hint_lhs0 hint_lhs1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp [Φ₀, Φ₁]
    ring
  have hrhs_split :
      (∫ x, W₀ x * (d₁W₁ x * d₀ψ x - d₀W₁ x * d₁ψ x)) =
        (∫ x, W₀ x * (fderiv ℝ Φ₀ x) e₀) - ∫ x, W₀ x * (fderiv ℝ Φ₁ x) e₁ := by
    rw [← integral_sub hint_rhs0 hint_rhs1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hΦ_diff_eq x).symm)
  change (∫ x, (d₀W₀ x * d₁W₁ x - d₁W₀ x * d₀W₁ x) * ψ x) =
    -∫ x, W₀ x * (d₁W₁ x * d₀ψ x - d₀W₁ x * d₁ψ x)
  rw [hlhs_split, hrhs_split, hibp0, hibp1]
  ring

/-- Restricted form of `integral_jacobian_mul_eq_neg_integral_of_contDiff` on `supercellOpen 2 L`
for test functions $\psi \in C^\infty_c((0, L)^2)$. -/
theorem setIntegral_jacobian_mul_eq_neg_setIntegral_of_contDiff {L : ℕ}
    {W₀ W₁ ψ : Vec 2 → ℝ}
    (hW₀ : ContDiff ℝ (⊤ : ℕ∞) W₀) (hW₁ : ContDiff ℝ (⊤ : ℕ∞) W₁)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ supercellOpen 2 L) :
    (∫ x in supercellOpen 2 L,
      ((fderiv ℝ W₀ x) (basisVec 0) * (fderiv ℝ W₁ x) (basisVec 1) -
        (fderiv ℝ W₀ x) (basisVec 1) * (fderiv ℝ W₁ x) (basisVec 0)) * ψ x) =
      -∫ x in supercellOpen 2 L,
        W₀ x * ((fderiv ℝ W₁ x) (basisVec 1) * (fderiv ℝ ψ x) (basisVec 0) -
          (fderiv ℝ W₁ x) (basisVec 0) * (fderiv ℝ ψ x) (basisVec 1)) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_jacobian_mul_eq_neg_integral_of_contDiff hW₀ hW₁ hψ hψc
  · intro x hx
    have hx_not : x ∉ tsupport ψ := fun h => hx (hψs h)
    have h0 : ψ =ᶠ[𝓝 x] 0 :=
      (isClosed_tsupport (f := ψ)).isOpen_compl.eventually_mem hx_not |>.mono
        fun y hy => image_eq_zero_of_notMem_tsupport hy
    rw [h0.fderiv_eq]
    simp
  · intro x hx
    have hx_not : x ∉ tsupport ψ := fun h => hx (hψs h)
    simp [image_eq_zero_of_notMem_tsupport hx_not]

/-- If `eLpNorm f 4 μ → 0` on a finite measure space, then `∫ (f x) ^ 2 ∂μ → 0`. -/
lemma tendsto_integral_sq_zero_of_tendsto_eLpNorm_four_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → ℝ} (hf : ∀ n, MemLp (f n) 4 μ)
    (ht : Tendsto (fun n => eLpNorm (f n) 4 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (f n x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hf2 : ∀ n, MemLp (f n) 2 μ := fun n => (hf n).mono_exponent (by norm_num)
  let c : ℝ≥0∞ := μ Set.univ ^ (1 / ENNReal.toReal 2 - 1 / ENNReal.toReal 4)
  have hle : ∀ n, eLpNorm (f n) 2 μ ≤ eLpNorm (f n) 4 μ * c :=
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2 : ℝ≥0∞) ≤ 4)
      (hf n).aestronglyMeasurable
  have hc_ne_top : c ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  have ht2_mul : Tendsto (fun n => eLpNorm (f n) 4 μ * c) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ht (Or.inr hc_ne_top)
  have ht2 : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht2_mul
      (fun _ => by positivity) hle
  have ht_norm : Tendsto (fun n => ‖(hf2 n).toLp (f n)‖) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht2
    refine h.congr fun n => ?_
    simp [Lp.norm_toLp]
  have ht_sq : Tendsto (fun n => ‖(hf2 n).toLp (f n)‖ ^ 2) atTop (𝓝 0) := by
    simpa using ht_norm.pow 2
  refine ht_sq.congr fun n => ?_
  rw [L2.norm_sq_eq_integral_sq]
  exact integral_congr_ae (by filter_upwards [(hf2 n).coeFn_toLp] with x hx; rw [hx])

/-- Multiplying an $L^p(\mu)$ function on the right by a bounded measurable function preserves
$L^p(\mu)$. -/
lemma memLp_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f η : α → ℝ} (hf : MemLp f p μ) (hη_meas : AEStronglyMeasurable η μ)
    {C : ℝ} (hη_bdd : ∀ x, ‖η x‖ ≤ C) :
    MemLp (fun x => f x * η x) p μ := by
  refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul hη_meas)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hη_bdd x) (norm_nonneg (f x))

/-- Multiplying an $L^p(\mu)$ function on the left by a bounded measurable function preserves
$L^p(\mu)$. -/
lemma memLp_bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f η : α → ℝ} (hf : MemLp f p μ) (hη_meas : AEStronglyMeasurable η μ)
    {C : ℝ} (hη_bdd : ∀ x, ‖η x‖ ≤ C) :
    MemLp (fun x => η x * f x) p μ := by
  refine (hf.norm.const_mul C).mono' (hη_meas.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hη_bdd x) (norm_nonneg (f x))

/-- Multiplying an integrable function by a bounded measurable function preserves integrability. -/
lemma integrable_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f η : α → ℝ} (hf : Integrable f μ) (hη_meas : AEStronglyMeasurable η μ)
    {C : ℝ} (hη_bdd : ∀ x, ‖η x‖ ≤ C) :
    Integrable (fun x => f x * η x) μ := by
  refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul hη_meas)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hη_bdd x) (norm_nonneg (f x))

/-- Every continuous function on $\mathbb{R}^2$ belongs to $L^p((0, L)^2)$ for all $p$. -/
lemma memLp_supercellOpen_of_continuous (L : ℕ) (p : ℝ≥0∞)
    {g : Vec 2 → ℝ} (hg : Continuous g) :
    MemLp g p (volume.restrict (supercellOpen 2 L)) := by
  let : IsFiniteMeasure (volume.restrict (supercellOpen 2 L)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : Vec 2) (fun _ => (L : ℝ))) hg.continuousOn
  refine (memLp_const C).mono' hg.aestronglyMeasurable.restrict ?_
  filter_upwards [(ae_restrict_iff' (measurableSet_supercellOpen 2 L)).mpr
    (Eventually.of_forall fun x hx => hx)] with x hx
  have hx_Icc : x ∈ Set.Icc (0 : Vec 2) (fun _ => (L : ℝ)) :=
    ⟨fun i => le_of_lt (hx i).1, fun i => le_of_lt (hx i).2⟩
  exact hC x hx_Icc

/-- Cauchy-Schwarz inequality in $L^2(\mu)$ written directly in terms of integrals of squares. -/
lemma abs_integral_mul_le_sqrt_mul_sqrt
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hinner : (∫ x, f x * g x ∂μ) = ⟪hf.toLp f, hg.toLp g⟫ := by
    rw [L2.real_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx]
  have hnf : ‖hf.toLp f‖ = Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), L2.norm_sq_eq_integral_sq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hfx
    rw [hfx]
  have hng : ‖hg.toLp g‖ = Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg (hg.toLp g)), L2.norm_sq_eq_integral_sq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hgx
    rw [hgx]
  rw [hinner, ← hnf, ← hng]
  exact abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)

/-- Strong $L^2(\mu)$ convergence (in mean-square sense) implies weak $L^2(\mu)$ convergence
(`TendstoWeaklyL2On`). -/
lemma tendstoWeaklyL2On_of_tendsto_integral_sq_sub_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℕ → α → ℝ} {a₀ : α → ℝ}
    (ha : ∀ n, MemLp (a n) 2 μ) (ha₀ : MemLp a₀ 2 μ)
    (ha_conv : Tendsto (fun n => ∫ x, (a n x - a₀ x) ^ 2 ∂μ) atTop (𝓝 0)) :
    GClosure.Compactness.TendstoWeaklyL2On μ a a₀ := by
  intro ψ hψ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto
      (fun n => Real.sqrt (∫ x, (a n x - a₀ x) ^ 2 ∂μ) * Real.sqrt (∫ x, (ψ x) ^ 2 ∂μ))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n => Real.sqrt (∫ x, (a n x - a₀ x) ^ 2 ∂μ)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp ha_conv
      rwa [Real.sqrt_zero] at h
    simpa using hsqrt.mul_const (Real.sqrt (∫ x, (ψ x) ^ 2 ∂μ))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hzero
  have hint_n : Integrable (fun x => a n x * ψ x) μ := (ha n).integrable_mul hψ
  have hint_0 : Integrable (fun x => a₀ x * ψ x) μ := ha₀.integrable_mul hψ
  rw [Real.norm_eq_abs, ← integral_sub hint_n hint_0]
  have hsub_eq : (∫ x, (a n x * ψ x - a₀ x * ψ x) ∂μ) = ∫ x, (a n x - a₀ x) * ψ x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hsub_eq]
  exact abs_integral_mul_le_sqrt_mul_sqrt ((ha n).sub ha₀) hψ

/-- Pairing of a strongly $L^2(\mu)$-convergent sequence and a weakly $L^2(\mu)$-convergent
sequence with bounded $L^2(\mu)$ norm converges to the integral of their product. -/
lemma tendsto_integral_mul_of_strong_and_weak_L2
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : ℕ → α → ℝ} {a₀ b₀ : α → ℝ}
    (ha : ∀ n, MemLp (a n) 2 μ) (hb : ∀ n, MemLp (b n) 2 μ)
    (ha₀ : MemLp a₀ 2 μ) (_hb₀ : MemLp b₀ 2 μ)
    (ha_conv : Tendsto (fun n => ∫ x, (a n x - a₀ x) ^ 2 ∂μ) atTop (𝓝 0))
    (hb_weak : GClosure.Compactness.TendstoWeaklyL2On μ b b₀)
    {M : ℝ} (_hM : 0 ≤ M) (hb_bdd : ∀ n, ∫ x, (b n x) ^ 2 ∂μ ≤ M) :
    Tendsto (fun n => ∫ x, a n x * b n x ∂μ) atTop (𝓝 (∫ x, a₀ x * b₀ x ∂μ)) := by
  have hterm1 : Tendsto (fun n => ∫ x, (a n x - a₀ x) * b n x ∂μ) atTop (𝓝 0) := by
    have hzero : Tendsto
        (fun n => Real.sqrt (∫ x, (a n x - a₀ x) ^ 2 ∂μ) * Real.sqrt M) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun n => Real.sqrt (∫ x, (a n x - a₀ x) ^ 2 ∂μ)) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp ha_conv
        rwa [Real.sqrt_zero] at h
      simpa using hsqrt.mul_const (Real.sqrt M)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hzero
    rw [sub_zero, Real.norm_eq_abs]
    calc
      |∫ x, (a n x - a₀ x) * b n x ∂μ|
        ≤ Real.sqrt (∫ x, (a n x - a₀ x) ^ 2 ∂μ) * Real.sqrt (∫ x, (b n x) ^ 2 ∂μ) :=
          abs_integral_mul_le_sqrt_mul_sqrt ((ha n).sub ha₀) (hb n)
      _ ≤ Real.sqrt (∫ x, (a n x - a₀ x) ^ 2 ∂μ) * Real.sqrt M :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb_bdd n)) (Real.sqrt_nonneg _)
  have hterm2 : Tendsto (fun n => ∫ x, a₀ x * b n x ∂μ) atTop (𝓝 (∫ x, a₀ x * b₀ x ∂μ)) := by
    have h := hb_weak a₀ ha₀
    have hrhs : (∫ x, b₀ x * a₀ x ∂μ) = ∫ x, a₀ x * b₀ x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [hrhs] at h
    exact h.congr fun n => integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  have hint1 : Integrable (fun x => (a n x - a₀ x) * b n x) μ := ((ha n).sub ha₀).integrable_mul (hb n)
  have hint2 : Integrable (fun x => a₀ x * b n x) μ := ha₀.integrable_mul (hb n)
  rw [← integral_add hint1 hint2]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- Product of two $L^2(\mu)$-convergent sequences (in mean-square sense) converges in integral
when multiplied by a bounded measurable test function $\eta$. -/
lemma tendsto_integral_mul_mul_of_tendsto_integral_sq_sub_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : ℕ → α → ℝ} {a₀ b₀ η : α → ℝ}
    (ha : ∀ n, MemLp (a n) 2 μ) (hb : ∀ n, MemLp (b n) 2 μ)
    (ha₀ : MemLp a₀ 2 μ) (hb₀ : MemLp b₀ 2 μ)
    (hη_meas : Measurable η) {C : ℝ} (hη_bdd : ∀ x, ‖η x‖ ≤ C)
    (ha_conv : Tendsto (fun n => ∫ x, (a n x - a₀ x) ^ 2 ∂μ) atTop (𝓝 0))
    (hb_conv : Tendsto (fun n => ∫ x, (b n x - b₀ x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a n x * b n x * η x ∂μ) atTop (𝓝 (∫ x, a₀ x * b₀ x * η x ∂μ)) := by
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hη_bdd' : ∀ x, ‖η x‖ ≤ C' := fun x => le_trans (hη_bdd x) (le_max_left C 0)
  let bη : ℕ → α → ℝ := fun n x => b n x * η x
  let b₀η : α → ℝ := fun x => b₀ x * η x
  have hbη : ∀ n, MemLp (bη n) 2 μ :=
    fun n => memLp_mul_bdd (hb n) hη_meas.aestronglyMeasurable hη_bdd
  have hb₀η : MemLp b₀η 2 μ :=
    memLp_mul_bdd hb₀ hη_meas.aestronglyMeasurable hη_bdd
  have hbη_conv : Tendsto (fun n => ∫ x, (bη n x - b₀η x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n => C' ^ 2 * ∫ x, (b n x - b₀ x) ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa using hb_conv.const_mul (C' ^ 2)
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hzero
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      (((hb n).sub hb₀).integrable_sq.const_mul (C' ^ 2)) (Eventually.of_forall fun x => ?_)
    dsimp [bη, b₀η]
    have hfactor : (b n x * η x - b₀ x * η x) ^ 2 = (η x) ^ 2 * (b n x - b₀ x) ^ 2 := by ring
    rw [hfactor]
    have hη_sq : (η x) ^ 2 ≤ C' ^ 2 := by
      have h1 : |η x| ≤ C' := by simpa [Real.norm_eq_abs] using hη_bdd' x
      nlinarith [abs_nonneg (η x), sq_abs (η x)]
    exact mul_le_mul_of_nonneg_right hη_sq (sq_nonneg _)
  have hb_bdd_seq : ∃ M ≥ 0, ∀ n, ∫ x, (bη n x) ^ 2 ∂μ ≤ M := by
    have hle : ∀ n, ∫ x, (bη n x) ^ 2 ∂μ ≤
        2 * ∫ x, (bη n x - b₀η x) ^ 2 ∂μ + 2 * ∫ x, (b₀η x) ^ 2 ∂μ := by
      intro n
      have h1 : Integrable (fun x => (bη n x - b₀η x) ^ 2) μ := ((hbη n).sub hb₀η).integrable_sq
      have h2 : Integrable (fun x => (b₀η x) ^ 2) μ := hb₀η.integrable_sq
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((h1.const_mul 2).add (h2.const_mul 2)) (Eventually.of_forall fun x => ?_)
      dsimp
      nlinarith [sq_nonneg (bη n x - b₀η x - b₀η x)]
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hbη_conv).exists_norm_le
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB _ ⟨0, rfl⟩)
    have h0_nn : 0 ≤ ∫ x, (b₀η x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    refine ⟨2 * B + 2 * ∫ x, (b₀η x) ^ 2 ∂μ, by positivity, fun n => ?_⟩
    have hn : ∫ x, (bη n x - b₀η x) ^ 2 ∂μ ≤ B := by
      exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hB _ ⟨n, rfl⟩)
    linarith [hle n]
  rcases hb_bdd_seq with ⟨M, hM0, hb_bdd⟩
  have h := tendsto_integral_mul_of_strong_and_weak_L2 ha hbη ha₀ hb₀η ha_conv
    (tendstoWeaklyL2On_of_tendsto_integral_sq_sub_zero hbη hb₀η hbη_conv) hM0 hb_bdd
  have hrhs : (∫ x, a₀ x * b₀η x ∂μ) = ∫ x, a₀ x * b₀ x * η x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp [b₀η]; ring)
  rw [hrhs] at h
  exact h.congr fun n => integral_congr_ae (Eventually.of_forall fun x => by dsimp [bη]; ring)

/-- Derivative of an affine-plus-smooth function `x ↦ ξ a 0 * x 0 + ξ a 1 * x 1 + w x` along
`basisVec b`. -/
lemma fderiv_affine_add_apply_basisVec (ξ : Mat 2 2) (a b : Fin 2)
    {w : Vec 2 → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (x : Vec 2) :
    (fderiv ℝ (fun y : Vec 2 => ξ a 0 * y 0 + ξ a 1 * y 1 + w y) x) (basisVec b) =
      ξ a b + (fderiv ℝ w x) (basisVec b) := by
  let p₀ : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let p₁ : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  have h0 : HasFDerivAt (fun y : Vec 2 => ξ a 0 * y 0) (ξ a 0 • p₀) x := by
    simpa [p₀] using (p₀.hasFDerivAt (x := x)).const_mul (ξ a 0)
  have h1 : HasFDerivAt (fun y : Vec 2 => ξ a 1 * y 1) (ξ a 1 • p₁) x := by
    simpa [p₁] using (p₁.hasFDerivAt (x := x)).const_mul (ξ a 1)
  have hw' : HasFDerivAt w (fderiv ℝ w x) x :=
    (hw.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y : Vec 2 => ξ a 0 * y 0 + ξ a 1 * y 1 + w y)
      (ξ a 0 • p₀ + ξ a 1 • p₁ + fderiv ℝ w x) x := (h0.add h1).add hw'
  rw [hsum.fderiv]
  fin_cases b <;>
    simp [p₀, p₁, basisVec, ContinuousLinearMap.proj_apply]

/-- Distributional Jacobian identity for a periodic Sobolev corrector $\varphi \in
\mathrm{SobolevPeriodicCorrector2D}\,L$ and slope $\xi \in \mathrm{Mat}\,2\,2$: for every
$\psi \in C^\infty_c((0, L)^2)$,
$$
  \int_{(0, L)^2} \det(\xi + \nabla\varphi(x))\,\psi(x)\,dx
  = -\int_{(0, L)^2} (\xi_{0, 0} x_0 + \xi_{0, 1} x_1 + \varphi_0(x))
    \bigl((\xi_{1, 1} + \partial_1 \varphi_1(x))\,\partial_0 \psi(x)
      - (\xi_{1, 0} + \partial_0 \varphi_1(x))\,\partial_1 \psi(x)\bigr)\,dx.
$$ -/
theorem setIntegral_det_add_gradient_mul_eq_neg_setIntegral {L : ℕ} (hL : 1 ≤ L)
    (ξ : Mat 2 2) (φ : SobolevPeriodicCorrector2D L)
    {ψ : Vec 2 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ supercellOpen 2 L) :
    (∫ x in supercellOpen 2 L, (ξ + φ.gradient x).det * ψ x) =
      -∫ x in supercellOpen 2 L,
        (ξ 0 0 * x 0 + ξ 0 1 * x 1 + φ.toFun x 0) *
          ((ξ 1 1 + φ.gradient x 1 1) * (fderiv ℝ ψ x) (basisVec 0) -
            (ξ 1 0 + φ.gradient x 1 0) * (fderiv ℝ ψ x) (basisVec 1)) := by
  let Q : Set (Vec 2) := supercellOpen 2 L
  let μ : Measure (Vec 2) := volume.restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  obtain ⟨w₀, hw₀_smooth, hw₀_conv, hdw₀_conv⟩ := φ.exists_smooth_approx hL 0
  obtain ⟨w₁, hw₁_smooth, hw₁_conv, hdw₁_conv⟩ := φ.exists_smooth_approx hL 1
  let W₀ : ℕ → Vec 2 → ℝ := fun n x => ξ 0 0 * x 0 + ξ 0 1 * x 1 + w₀ n x
  let W₁ : ℕ → Vec 2 → ℝ := fun n x => ξ 1 0 * x 0 + ξ 1 1 * x 1 + w₁ n x
  let W₀_lim : Vec 2 → ℝ := fun x => ξ 0 0 * x 0 + ξ 0 1 * x 1 + φ.toFun x 0
  let D : Fin 2 → Fin 2 → ℕ → Vec 2 → ℝ :=
    fun a b n x => ξ a b + (fderiv ℝ (if a = 0 then w₀ n else w₁ n) x) (basisVec b)
  let D_lim : Fin 2 → Fin 2 → Vec 2 → ℝ := fun a b x => ξ a b + φ.gradient x a b
  let p₀ : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let p₁ : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  have haff_smooth : ∀ a : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec 2 => ξ a 0 * x 0 + ξ a 1 * x 1) := by
    intro a
    exact (contDiff_const.mul p₀.contDiff).add (contDiff_const.mul p₁.contDiff)
  have hW₀_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (W₀ n) :=
    fun n => (haff_smooth 0).add (hw₀_smooth n)
  have hW₁_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (W₁ n) :=
    fun n => (haff_smooth 1).add (hw₁_smooth n)
  have hW₀_lp : ∀ n, MemLp (W₀ n) 2 μ :=
    fun n => memLp_supercellOpen_of_continuous L 2 (hW₀_smooth n).continuous
  have hW₀_lim_lp : MemLp W₀_lim 2 μ :=
    (memLp_supercellOpen_of_continuous L 2 (haff_smooth 0).continuous).add
      ((φ.memLp 0).mono_exponent (by norm_num))
  have hD_lp : ∀ a b n, MemLp (D a b n) 2 μ := by
    intro a b n
    refine memLp_supercellOpen_of_continuous L 2 (continuous_const.add ?_)
    fin_cases a
    · exact ((hw₀_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
    · exact ((hw₁_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hD_lim_lp : ∀ a b, MemLp (D_lim a b) 2 μ :=
    fun a b => (memLp_const (ξ a b)).add ((φ.gradient_memLp a b).mono_exponent (by norm_num))
  -- Mean-square convergence on `Q`
  have hW₀_sq_conv : Tendsto (fun n => ∫ x, (W₀ n x - W₀_lim x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h4 : ∀ n, MemLp (fun x => w₀ n x - φ.toFun x 0) 4 μ :=
      fun n => (memLp_supercellOpen_of_continuous L 4 (hw₀_smooth n).continuous).sub (φ.memLp 0)
    have h := tendsto_integral_sq_zero_of_tendsto_eLpNorm_four_zero h4 hw₀_conv
    refine h.congr fun n => integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp [W₀, W₀_lim]
    ring
  have hD_sq_conv : ∀ a b, Tendsto (fun n => ∫ x, (D a b n x - D_lim a b x) ^ 2 ∂μ) atTop (𝓝 0) := by
    intro a b
    fin_cases a
    · have h4 : ∀ n, MemLp (fun x => (fderiv ℝ (w₀ n) x) (basisVec b) - φ.gradient x 0 b) 4 μ := by
        intro n
        have hcont : Continuous (fun x => (fderiv ℝ (w₀ n) x) (basisVec b)) :=
          ((hw₀_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
        exact (memLp_supercellOpen_of_continuous L 4 hcont).sub (φ.gradient_memLp 0 b)
      have h := tendsto_integral_sq_zero_of_tendsto_eLpNorm_four_zero h4 (hdw₀_conv b)
      refine h.congr fun n => integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp [D, D_lim]
      ring
    · have h4 : ∀ n, MemLp (fun x => (fderiv ℝ (w₁ n) x) (basisVec b) - φ.gradient x 1 b) 4 μ := by
        intro n
        have hcont : Continuous (fun x => (fderiv ℝ (w₁ n) x) (basisVec b)) :=
          ((hw₁_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
        exact (memLp_supercellOpen_of_continuous L 4 hcont).sub (φ.gradient_memLp 1 b)
      have h := tendsto_integral_sq_zero_of_tendsto_eLpNorm_four_zero h4 (hdw₁_conv b)
      refine h.congr fun n => integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp [D, D_lim]
      ring
  -- Boundedness of `ψ` and its partial derivatives
  obtain ⟨Cψ, hCψ⟩ := hψc.exists_bound_of_continuous hψ.continuous
  let d₀ψ : Vec 2 → ℝ := fun x => (fderiv ℝ ψ x) (basisVec 0)
  let d₁ψ : Vec 2 → ℝ := fun x => (fderiv ℝ ψ x) (basisVec 1)
  have hd₀ψ_cont : Continuous d₀ψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₁ψ_cont : Continuous d₁ψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨Cd₀ψ, hCd₀ψ⟩ := (hψc.fderiv_apply (𝕜 := ℝ) (basisVec 0)).exists_bound_of_continuous hd₀ψ_cont
  obtain ⟨Cd₁ψ, hCd₁ψ⟩ := (hψc.fderiv_apply (𝕜 := ℝ) (basisVec 1)).exists_bound_of_continuous hd₁ψ_cont
  -- Convergence of LHS and RHS
  have hlhs1 := tendsto_integral_mul_mul_of_tendsto_integral_sq_sub_zero
    (hD_lp 0 0) (hD_lp 1 1) (hD_lim_lp 0 0) (hD_lim_lp 1 1)
    hψ.continuous.measurable hCψ (hD_sq_conv 0 0) (hD_sq_conv 1 1)
  have hlhs2 := tendsto_integral_mul_mul_of_tendsto_integral_sq_sub_zero
    (hD_lp 0 1) (hD_lp 1 0) (hD_lim_lp 0 1) (hD_lim_lp 1 0)
    hψ.continuous.measurable hCψ (hD_sq_conv 0 1) (hD_sq_conv 1 0)
  have hrhs1 := tendsto_integral_mul_mul_of_tendsto_integral_sq_sub_zero
    hW₀_lp (hD_lp 1 1) hW₀_lim_lp (hD_lim_lp 1 1)
    hd₀ψ_cont.measurable hCd₀ψ hW₀_sq_conv (hD_sq_conv 1 1)
  have hrhs2 := tendsto_integral_mul_mul_of_tendsto_integral_sq_sub_zero
    hW₀_lp (hD_lp 1 0) hW₀_lim_lp (hD_lim_lp 1 0)
    hd₁ψ_cont.measurable hCd₁ψ hW₀_sq_conv (hD_sq_conv 1 0)
  have hlhs_conv : Tendsto
      (fun n => ∫ x, ((D 0 0 n x * D 1 1 n x - D 0 1 n x * D 1 0 n x) * ψ x) ∂μ)
      atTop (𝓝 (∫ x, (ξ + φ.gradient x).det * ψ x ∂μ)) := by
    have hsub := hlhs1.sub hlhs2
    have hlim_eq :
        (∫ x, D_lim 0 0 x * D_lim 1 1 x * ψ x ∂μ) - (∫ x, D_lim 0 1 x * D_lim 1 0 x * ψ x ∂μ) =
          ∫ x, (ξ + φ.gradient x).det * ψ x ∂μ := by
      have hint1 : Integrable (fun x => D_lim 0 0 x * D_lim 1 1 x * ψ x) μ :=
        integrable_mul_bdd ((hD_lim_lp 0 0).integrable_mul (hD_lim_lp 1 1))
          hψ.continuous.aestronglyMeasurable.restrict hCψ
      have hint2 : Integrable (fun x => D_lim 0 1 x * D_lim 1 0 x * ψ x) μ :=
        integrable_mul_bdd ((hD_lim_lp 0 1).integrable_mul (hD_lim_lp 1 0))
          hψ.continuous.aestronglyMeasurable.restrict hCψ
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp [D_lim]
      rw [Matrix.det_fin_two]
      simp only [Matrix.add_apply]
      ring
    rw [hlim_eq] at hsub
    refine hsub.congr fun n => ?_
    have hint1 : Integrable (fun x => D 0 0 n x * D 1 1 n x * ψ x) μ :=
      integrable_mul_bdd ((hD_lp 0 0 n).integrable_mul (hD_lp 1 1 n))
        hψ.continuous.aestronglyMeasurable.restrict hCψ
    have hint2 : Integrable (fun x => D 0 1 n x * D 1 0 n x * ψ x) μ :=
      integrable_mul_bdd ((hD_lp 0 1 n).integrable_mul (hD_lp 1 0 n))
        hψ.continuous.aestronglyMeasurable.restrict hCψ
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hrhs_conv : Tendsto
      (fun n => -∫ x, W₀ n x * (D 1 1 n x * d₀ψ x - D 1 0 n x * d₁ψ x) ∂μ)
      atTop (𝓝 (-∫ x, W₀_lim x * (D_lim 1 1 x * d₀ψ x - D_lim 1 0 x * d₁ψ x) ∂μ)) := by
    refine Tendsto.neg ?_
    have hsub := hrhs1.sub hrhs2
    have hlim_eq :
        (∫ x, W₀_lim x * D_lim 1 1 x * d₀ψ x ∂μ) - (∫ x, W₀_lim x * D_lim 1 0 x * d₁ψ x ∂μ) =
          ∫ x, W₀_lim x * (D_lim 1 1 x * d₀ψ x - D_lim 1 0 x * d₁ψ x) ∂μ := by
      have hint1 : Integrable (fun x => W₀_lim x * D_lim 1 1 x * d₀ψ x) μ :=
        integrable_mul_bdd (hW₀_lim_lp.integrable_mul (hD_lim_lp 1 1))
          hd₀ψ_cont.aestronglyMeasurable.restrict hCd₀ψ
      have hint2 : Integrable (fun x => W₀_lim x * D_lim 1 0 x * d₁ψ x) μ :=
        integrable_mul_bdd (hW₀_lim_lp.integrable_mul (hD_lim_lp 1 0))
          hd₁ψ_cont.aestronglyMeasurable.restrict hCd₁ψ
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hlim_eq] at hsub
    refine hsub.congr fun n => ?_
    have hint1 : Integrable (fun x => W₀ n x * D 1 1 n x * d₀ψ x) μ :=
      integrable_mul_bdd ((hW₀_lp n).integrable_mul (hD_lp 1 1 n))
        hd₀ψ_cont.aestronglyMeasurable.restrict hCd₀ψ
    have hint2 : Integrable (fun x => W₀ n x * D 1 0 n x * d₁ψ x) μ :=
      integrable_mul_bdd ((hW₀_lp n).integrable_mul (hD_lp 1 0 n))
        hd₁ψ_cont.aestronglyMeasurable.restrict hCd₁ψ
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have heq_n : ∀ n,
      (∫ x, ((D 0 0 n x * D 1 1 n x - D 0 1 n x * D 1 0 n x) * ψ x) ∂μ) =
        -∫ x, W₀ n x * (D 1 1 n x * d₀ψ x - D 1 0 n x * d₁ψ x) ∂μ := by
    intro n
    have hjac := setIntegral_jacobian_mul_eq_neg_setIntegral_of_contDiff
      (hW₀_smooth n) (hW₁_smooth n) hψ hψc hψs
    have hd00 : ∀ x, (fderiv ℝ (W₀ n) x) (basisVec 0) = D 0 0 n x :=
      fderiv_affine_add_apply_basisVec ξ 0 0 (hw₀_smooth n)
    have hd01 : ∀ x, (fderiv ℝ (W₀ n) x) (basisVec 1) = D 0 1 n x :=
      fderiv_affine_add_apply_basisVec ξ 0 1 (hw₀_smooth n)
    have hd10 : ∀ x, (fderiv ℝ (W₁ n) x) (basisVec 0) = D 1 0 n x :=
      fderiv_affine_add_apply_basisVec ξ 1 0 (hw₁_smooth n)
    have hd11 : ∀ x, (fderiv ℝ (W₁ n) x) (basisVec 1) = D 1 1 n x :=
      fderiv_affine_add_apply_basisVec ξ 1 1 (hw₁_smooth n)
    simpa only [μ, Q, hd00, hd01, hd10, hd11, d₀ψ, d₁ψ] using hjac
  exact tendsto_nhds_unique hlhs_conv (hrhs_conv.congr fun n => (heq_n n).symm)

/-- Weak $L^2(\mu)$ convergence is invariant under a.e. modification of the limit function. -/
lemma tendstoWeaklyL2On_congr_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {fLim gLim : α → ℝ}
    (hw : GClosure.Compactness.TendstoWeaklyL2On μ f fLim)
    (hae : fLim =ᵐ[μ] gLim) :
    GClosure.Compactness.TendstoWeaklyL2On μ f gLim := by
  intro ψ hψ
  have heq : (∫ x, fLim x * ψ x ∂μ) = ∫ x, gLim x * ψ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  rw [← heq]
  exact hw ψ hψ

/-- Convergence of slopes `ξ k → ξ_inf` and $L^2((0, L)^2)$ convergence of `φ k · 0 → φ_inf · 0`
imply $L^2((0, L)^2)$ convergence of the affine-plus-periodic map
`x ↦ ξ k 0 0 * x 0 + ξ k 0 1 * x 1 + φ k x 0`. -/
lemma tendsto_integral_sq_affine_add_sub_zero (L : ℕ)
    {ξ : ℕ → Mat 2 2} {ξ_inf : Mat 2 2}
    (hξ : ∀ a b, Tendsto (fun k => ξ k a b) atTop (𝓝 (ξ_inf a b)))
    {u : ℕ → Vec 2 → ℝ} {u_inf : Vec 2 → ℝ}
    (hu : ∀ k, MemLp (u k) 2 (volume.restrict (supercellOpen 2 L)))
    (hu_inf : MemLp u_inf 2 (volume.restrict (supercellOpen 2 L)))
    (hu_conv : Tendsto (fun k => ∫ x in supercellOpen 2 L, (u k x - u_inf x) ^ 2) atTop (𝓝 0)) :
    Tendsto
      (fun k => ∫ x in supercellOpen 2 L,
        ((ξ k 0 0 * x 0 + ξ k 0 1 * x 1 + u k x) -
          (ξ_inf 0 0 * x 0 + ξ_inf 0 1 * x 1 + u_inf x)) ^ 2)
      atTop (𝓝 0) := by
  let Q : Set (Vec 2) := supercellOpen 2 L
  let μ : Measure (Vec 2) := volume.restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  have hcoord_lp : ∀ b : Fin 2, MemLp (fun x : Vec 2 => x b) 2 μ :=
    fun b => memLp_supercellOpen_of_continuous L 2 (continuous_apply b)
  have h0_conv : Tendsto (fun k => (ξ k 0 0 - ξ_inf 0 0) ^ 2 * ∫ x, (x 0) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k => (ξ k 0 0 - ξ_inf 0 0) ^ 2) atTop (𝓝 0) := by
      simpa using ((hξ 0 0).sub_const (ξ_inf 0 0)).pow 2
    simpa using hsub.mul_const (∫ x, (x 0) ^ 2 ∂μ)
  have h1_conv : Tendsto (fun k => (ξ k 0 1 - ξ_inf 0 1) ^ 2 * ∫ x, (x 1) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k => (ξ k 0 1 - ξ_inf 0 1) ^ 2) atTop (𝓝 0) := by
      simpa using ((hξ 0 1).sub_const (ξ_inf 0 1)).pow 2
    simpa using hsub.mul_const (∫ x, (x 1) ^ 2 ∂μ)
  have h_upper : Tendsto
      (fun k => 3 * ((ξ k 0 0 - ξ_inf 0 0) ^ 2 * ∫ x, (x 0) ^ 2 ∂μ +
        (ξ k 0 1 - ξ_inf 0 1) ^ 2 * ∫ x, (x 1) ^ 2 ∂μ +
        ∫ x, (u k x - u_inf x) ^ 2 ∂μ))
      atTop (𝓝 0) := by
    have hsum := (h0_conv.add h1_conv).add hu_conv
    simpa using hsum.const_mul 3
  refine squeeze_zero (fun k => integral_nonneg fun x => sq_nonneg _) (fun k => ?_) h_upper
  have hint0 : Integrable (fun x : Vec 2 => (ξ k 0 0 - ξ_inf 0 0) ^ 2 * (x 0) ^ 2) μ :=
    (hcoord_lp 0).integrable_sq.const_mul _
  have hint1 : Integrable (fun x : Vec 2 => (ξ k 0 1 - ξ_inf 0 1) ^ 2 * (x 1) ^ 2) μ :=
    (hcoord_lp 1).integrable_sq.const_mul _
  have hintu : Integrable (fun x : Vec 2 => (u k x - u_inf x) ^ 2) μ :=
    ((hu k).sub hu_inf).integrable_sq
  have hint01 : Integrable (fun x : Vec 2 =>
      (ξ k 0 0 - ξ_inf 0 0) ^ 2 * (x 0) ^ 2 + (ξ k 0 1 - ξ_inf 0 1) ^ 2 * (x 1) ^ 2) μ :=
    hint0.add hint1
  have hrhs_eq :
      3 * ((ξ k 0 0 - ξ_inf 0 0) ^ 2 * ∫ x, (x 0) ^ 2 ∂μ +
        (ξ k 0 1 - ξ_inf 0 1) ^ 2 * ∫ x, (x 1) ^ 2 ∂μ +
        ∫ x, (u k x - u_inf x) ^ 2 ∂μ) =
      ∫ x, 3 * ((ξ k 0 0 - ξ_inf 0 0) ^ 2 * (x 0) ^ 2 +
        (ξ k 0 1 - ξ_inf 0 1) ^ 2 * (x 1) ^ 2 +
        (u k x - u_inf x) ^ 2) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint0 hint1,
      ← integral_add hint01 hintu, ← integral_const_mul]
  rw [hrhs_eq]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((hint01.add hintu).const_mul 3) (Eventually.of_forall fun x => ?_)
  dsimp only
  set A := (ξ k 0 0 - ξ_inf 0 0) * x 0
  set B := (ξ k 0 1 - ξ_inf 0 1) * x 1
  set C := u k x - u_inf x
  have hrew : (ξ k 0 0 * x 0 + ξ k 0 1 * x 1 + u k x) -
      (ξ_inf 0 0 * x 0 + ξ_inf 0 1 * x 1 + u_inf x) = A + B + C := by
    dsimp [A, B, C]; ring
  have hsqA : A ^ 2 = (ξ k 0 0 - ξ_inf 0 0) ^ 2 * (x 0) ^ 2 := by dsimp [A]; ring
  have hsqB : B ^ 2 = (ξ k 0 1 - ξ_inf 0 1) ^ 2 * (x 1) ^ 2 := by dsimp [B]; ring
  rw [hrew, ← hsqA, ← hsqB]
  nlinarith [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (B - C)]

/-- **Weak continuity of the $2 \times 2$ Jacobian determinant on $(0, L)^2$.**
If $\xi_k \to \xi_\infty$, $\varphi_{k, 0} \to \varphi_{\infty, 0}$ strongly in $L^2((0, L)^2)$,
$\xi_k + \nabla\varphi_k \rightharpoonup \xi_\infty + \nabla\varphi_\infty$ weakly in $L^2((0, L)^2)$
with bounded $L^2((0, L)^2)$ norms, and $\det(\xi_k + \nabla\varphi_k) \rightharpoonup \delta_\infty$
weakly in $L^2((0, L)^2)$, then $\delta_\infty(x) = \det(\xi_\infty + \nabla\varphi_\infty(x))$ for
almost every $x \in (0, L)^2$. -/
theorem ae_eq_det_add_gradient_of_weak_limit {L : ℕ} (hL : 1 ≤ L)
    {ξ : ℕ → Mat 2 2} {ξ_inf : Mat 2 2}
    (hξ : ∀ a b, Tendsto (fun k => ξ k a b) atTop (𝓝 (ξ_inf a b)))
    {φ : ℕ → SobolevPeriodicCorrector2D L} {φ_inf : SobolevPeriodicCorrector2D L}
    (hφ₀_conv : Tendsto
      (fun k => ∫ x in supercellOpen 2 L, ((φ k).toFun x 0 - φ_inf.toFun x 0) ^ 2)
      atTop (𝓝 0))
    (hD_weak : ∀ a b, GClosure.Compactness.TendstoWeaklyL2On
      (volume.restrict (supercellOpen 2 L))
      (fun k x => ξ k a b + (φ k).gradient x a b)
      (fun x => ξ_inf a b + φ_inf.gradient x a b))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hD_bdd : ∀ a b k, ∫ x in supercellOpen 2 L, (ξ k a b + (φ k).gradient x a b) ^ 2 ≤ M)
    {δ_inf : Vec 2 → ℝ}
    (hδ_lp : MemLp δ_inf 2 (volume.restrict (supercellOpen 2 L)))
    (hδ_weak : GClosure.Compactness.TendstoWeaklyL2On
      (volume.restrict (supercellOpen 2 L))
      (fun k x => (ξ k + (φ k).gradient x).det) δ_inf) :
    δ_inf =ᵐ[volume.restrict (supercellOpen 2 L)]
      fun x => (ξ_inf + φ_inf.gradient x).det := by
  let Q : Set (Vec 2) := supercellOpen 2 L
  let Ω : TopologicalSpace.Opens (Vec 2) := ⟨Q, isOpen_supercellOpen 2 L⟩
  let μ : Measure (Vec 2) := volume.restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  have hdet_inf_lp : MemLp (fun x => (ξ_inf + φ_inf.gradient x).det) 2 μ := by
    have h4 : ∀ a b, MemLp (fun x => ξ_inf a b + φ_inf.gradient x a b) 4 μ :=
      fun a b => (memLp_const (ξ_inf a b)).add (φ_inf.gradient_memLp a b)
    have hdet : (fun x => (ξ_inf + φ_inf.gradient x).det) =
        fun x => (ξ_inf 0 0 + φ_inf.gradient x 0 0) * (ξ_inf 1 1 + φ_inf.gradient x 1 1) -
          (ξ_inf 0 1 + φ_inf.gradient x 0 1) * (ξ_inf 1 0 + φ_inf.gradient x 1 0) := by
      funext x; rw [Matrix.det_fin_two]; rfl
    rw [hdet]
    exact (GClosure.Compactness.memLp_two_mul_of_memLp_four (h4 0 0) (h4 1 1)).sub
      (GClosure.Compactness.memLp_two_mul_of_memLp_four (h4 0 1) (h4 1 0))
  have hδ_int : IntegrableOn δ_inf Ω volume := hδ_lp.integrable one_le_two
  have hdet_int : IntegrableOn (fun x => (ξ_inf + φ_inf.gradient x).det) Ω volume :=
    hdet_inf_lp.integrable one_le_two
  have hδ_loc : LocallyIntegrableOn δ_inf Ω volume := hδ_int.locallyIntegrableOn
  have hdet_loc : LocallyIntegrableOn (fun x => (ξ_inf + φ_inf.gradient x).det) Ω volume :=
    hdet_int.locallyIntegrableOn
  refine EllipticPdes.ae_eq_of_forall_integral_smul_eq hδ_loc hdet_loc ?_
  intro ψ hψ hψc hψs
  -- Rewrite both integrals over ` ℝ^2 ` as integrals over `Q` using `hψs : tsupport ψ ⊆ Q`
  have hsupp_out : ∀ (g : Vec 2 → ℝ) (x : Vec 2), x ∉ Q → ψ x • g x = 0 := by
    intro g x hx
    have hx_not : x ∉ tsupport ψ := fun h => hx (hψs h)
    simp [image_eq_zero_of_notMem_tsupport hx_not]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hsupp_out δ_inf),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hsupp_out (fun x => (ξ_inf + φ_inf.gradient x).det))]
  simp only [smul_eq_mul]
  -- Now show `∫ x in Q, δ_inf x * ψ x = ∫ x in Q, (ξ_inf + φ_inf.gradient x).det * ψ x`
  have hψ_lp : MemLp ψ 2 μ := memLp_supercellOpen_of_continuous L 2 hψ.continuous
  have hlhs_conv : Tendsto (fun k => ∫ x, (ξ k + (φ k).gradient x).det * ψ x ∂μ)
      atTop (𝓝 (∫ x, δ_inf x * ψ x ∂μ)) := hδ_weak ψ hψ_lp
  let W₀ : ℕ → Vec 2 → ℝ := fun k x => ξ k 0 0 * x 0 + ξ k 0 1 * x 1 + (φ k).toFun x 0
  let W₀_inf : Vec 2 → ℝ := fun x => ξ_inf 0 0 * x 0 + ξ_inf 0 1 * x 1 + φ_inf.toFun x 0
  let D : Fin 2 → Fin 2 → ℕ → Vec 2 → ℝ := fun a b k x => ξ k a b + (φ k).gradient x a b
  let D_inf : Fin 2 → Fin 2 → Vec 2 → ℝ := fun a b x => ξ_inf a b + φ_inf.gradient x a b
  have hW₀_lp : ∀ k, MemLp (W₀ k) 2 μ := by
    intro k
    have haff : Continuous (fun x : Vec 2 => ξ k 0 0 * x 0 + ξ k 0 1 * x 1) :=
      (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))
    exact (memLp_supercellOpen_of_continuous L 2 haff).add (((φ k).memLp 0).mono_exponent (by norm_num))
  have hW₀_inf_lp : MemLp W₀_inf 2 μ := by
    have haff : Continuous (fun x : Vec 2 => ξ_inf 0 0 * x 0 + ξ_inf 0 1 * x 1) :=
      (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))
    exact (memLp_supercellOpen_of_continuous L 2 haff).add ((φ_inf.memLp 0).mono_exponent (by norm_num))
  have hD_lp : ∀ a b k, MemLp (D a b k) 2 μ :=
    fun a b k => (memLp_const (ξ k a b)).add (((φ k).gradient_memLp a b).mono_exponent (by norm_num))
  have hD_inf_lp : ∀ a b, MemLp (D_inf a b) 2 μ :=
    fun a b => (memLp_const (ξ_inf a b)).add ((φ_inf.gradient_memLp a b).mono_exponent (by norm_num))
  have hW₀_conv : Tendsto (fun k => ∫ x, (W₀ k x - W₀_inf x) ^ 2 ∂μ) atTop (𝓝 0) :=
    tendsto_integral_sq_affine_add_sub_zero L hξ
      (fun k => ((φ k).memLp 0).mono_exponent (by norm_num))
      ((φ_inf.memLp 0).mono_exponent (by norm_num)) hφ₀_conv
  let d₀ψ : Vec 2 → ℝ := fun x => (fderiv ℝ ψ x) (basisVec 0)
  let d₁ψ : Vec 2 → ℝ := fun x => (fderiv ℝ ψ x) (basisVec 1)
  have hd₀ψ_cont : Continuous d₀ψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₁ψ_cont : Continuous d₁ψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨Cd₀ψ, hCd₀ψ⟩ := (hψc.fderiv_apply (𝕜 := ℝ) (basisVec 0)).exists_bound_of_continuous hd₀ψ_cont
  obtain ⟨Cd₁ψ, hCd₁ψ⟩ := (hψc.fderiv_apply (𝕜 := ℝ) (basisVec 1)).exists_bound_of_continuous hd₁ψ_cont
  let C₀' : ℝ := max Cd₀ψ 0
  let C₁' : ℝ := max Cd₁ψ 0
  have hCd₀ψ' : ∀ x, ‖d₀ψ x‖ ≤ C₀' := fun x => le_trans (hCd₀ψ x) (le_max_left _ _)
  have hCd₁ψ' : ∀ x, ‖d₁ψ x‖ ≤ C₁' := fun x => le_trans (hCd₁ψ x) (le_max_left _ _)
  let B₀ : ℕ → Vec 2 → ℝ := fun k x => d₀ψ x * D 1 1 k x
  let B₀_inf : Vec 2 → ℝ := fun x => d₀ψ x * D_inf 1 1 x
  let B₁ : ℕ → Vec 2 → ℝ := fun k x => d₁ψ x * D 1 0 k x
  let B₁_inf : Vec 2 → ℝ := fun x => d₁ψ x * D_inf 1 0 x
  have hB₀_lp : ∀ k, MemLp (B₀ k) 2 μ :=
    fun k => memLp_bdd_mul (hD_lp 1 1 k) hd₀ψ_cont.aestronglyMeasurable.restrict hCd₀ψ'
  have hB₀_inf_lp : MemLp B₀_inf 2 μ :=
    memLp_bdd_mul (hD_inf_lp 1 1) hd₀ψ_cont.aestronglyMeasurable.restrict hCd₀ψ'
  have hB₁_lp : ∀ k, MemLp (B₁ k) 2 μ :=
    fun k => memLp_bdd_mul (hD_lp 1 0 k) hd₁ψ_cont.aestronglyMeasurable.restrict hCd₁ψ'
  have hB₁_inf_lp : MemLp B₁_inf 2 μ :=
    memLp_bdd_mul (hD_inf_lp 1 0) hd₁ψ_cont.aestronglyMeasurable.restrict hCd₁ψ'
  have hB₀_weak : GClosure.Compactness.TendstoWeaklyL2On μ B₀ B₀_inf :=
    (hD_weak 1 1).mul_bdd hd₀ψ_cont.aestronglyMeasurable.restrict hCd₀ψ'
  have hB₁_weak : GClosure.Compactness.TendstoWeaklyL2On μ B₁ B₁_inf :=
    (hD_weak 1 0).mul_bdd hd₁ψ_cont.aestronglyMeasurable.restrict hCd₁ψ'
  have hB₀_bdd : ∀ k, ∫ x, (B₀ k x) ^ 2 ∂μ ≤ C₀' ^ 2 * M := by
    intro k
    calc
      ∫ x, (B₀ k x) ^ 2 ∂μ ≤ ∫ x, C₀' ^ 2 * (D 1 1 k x) ^ 2 ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          ((hD_lp 1 1 k).integrable_sq.const_mul (C₀' ^ 2)) (Eventually.of_forall fun x => ?_)
        dsimp [B₀]
        rw [mul_pow]
        have hsq : (d₀ψ x) ^ 2 ≤ C₀' ^ 2 := by
          have h1 : |d₀ψ x| ≤ C₀' := by simpa [Real.norm_eq_abs] using hCd₀ψ' x
          nlinarith [abs_nonneg (d₀ψ x), sq_abs (d₀ψ x)]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = C₀' ^ 2 * ∫ x, (D 1 1 k x) ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ C₀' ^ 2 * M := mul_le_mul_of_nonneg_left (hD_bdd 1 1 k) (sq_nonneg C₀')
  have hB₁_bdd : ∀ k, ∫ x, (B₁ k x) ^ 2 ∂μ ≤ C₁' ^ 2 * M := by
    intro k
    calc
      ∫ x, (B₁ k x) ^ 2 ∂μ ≤ ∫ x, C₁' ^ 2 * (D 1 0 k x) ^ 2 ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          ((hD_lp 1 0 k).integrable_sq.const_mul (C₁' ^ 2)) (Eventually.of_forall fun x => ?_)
        dsimp [B₁]
        rw [mul_pow]
        have hsq : (d₁ψ x) ^ 2 ≤ C₁' ^ 2 := by
          have h1 : |d₁ψ x| ≤ C₁' := by simpa [Real.norm_eq_abs] using hCd₁ψ' x
          nlinarith [abs_nonneg (d₁ψ x), sq_abs (d₁ψ x)]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = C₁' ^ 2 * ∫ x, (D 1 0 k x) ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ C₁' ^ 2 * M := mul_le_mul_of_nonneg_left (hD_bdd 1 0 k) (sq_nonneg C₁')
  have hterm0 := tendsto_integral_mul_of_strong_and_weak_L2
    hW₀_lp hB₀_lp hW₀_inf_lp hB₀_inf_lp hW₀_conv hB₀_weak (mul_nonneg (sq_nonneg C₀') hM0) hB₀_bdd
  have hterm1 := tendsto_integral_mul_of_strong_and_weak_L2
    hW₀_lp hB₁_lp hW₀_inf_lp hB₁_inf_lp hW₀_conv hB₁_weak (mul_nonneg (sq_nonneg C₁') hM0) hB₁_bdd
  have hrhs_conv : Tendsto
      (fun k => -∫ x, W₀ k x * (D 1 1 k x * d₀ψ x - D 1 0 k x * d₁ψ x) ∂μ)
      atTop (𝓝 (-∫ x, W₀_inf x * (D_inf 1 1 x * d₀ψ x - D_inf 1 0 x * d₁ψ x) ∂μ)) := by
    refine Tendsto.neg ?_
    have hsub := hterm0.sub hterm1
    have hlim_eq :
        (∫ x, W₀_inf x * B₀_inf x ∂μ) - (∫ x, W₀_inf x * B₁_inf x ∂μ) =
          ∫ x, W₀_inf x * (D_inf 1 1 x * d₀ψ x - D_inf 1 0 x * d₁ψ x) ∂μ := by
      have hint0 : Integrable (fun x => W₀_inf x * B₀_inf x) μ := hW₀_inf_lp.integrable_mul hB₀_inf_lp
      have hint1 : Integrable (fun x => W₀_inf x * B₁_inf x) μ := hW₀_inf_lp.integrable_mul hB₁_inf_lp
      rw [← integral_sub hint0 hint1]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp [B₀_inf, B₁_inf]; ring)
    rw [hlim_eq] at hsub
    refine hsub.congr fun k => ?_
    have hint0 : Integrable (fun x => W₀ k x * B₀ k x) μ := (hW₀_lp k).integrable_mul (hB₀_lp k)
    have hint1 : Integrable (fun x => W₀ k x * B₁ k x) μ := (hW₀_lp k).integrable_mul (hB₁_lp k)
    rw [← integral_sub hint0 hint1]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp [B₀, B₁]; ring)
  have hjac_k : ∀ k,
      (∫ x, (ξ k + (φ k).gradient x).det * ψ x ∂μ) =
        -∫ x, W₀ k x * (D 1 1 k x * d₀ψ x - D 1 0 k x * d₁ψ x) ∂μ :=
    fun k => setIntegral_det_add_gradient_mul_eq_neg_setIntegral hL (ξ k) (φ k) hψ hψc hψs
  have hjac_inf :
      (∫ x, (ξ_inf + φ_inf.gradient x).det * ψ x ∂μ) =
        -∫ x, W₀_inf x * (D_inf 1 1 x * d₀ψ x - D_inf 1 0 x * d₁ψ x) ∂μ :=
    setIntegral_det_add_gradient_mul_eq_neg_setIntegral hL ξ_inf φ_inf hψ hψc hψs
  have hlhs_eq :
      (∫ x, δ_inf x * ψ x ∂μ) =
        -∫ x, W₀_inf x * (D_inf 1 1 x * d₀ψ x - D_inf 1 0 x * d₁ψ x) ∂μ :=
    tendsto_nhds_unique hlhs_conv (hrhs_conv.congr fun k => (hjac_k k).symm)
  have hcomm_lhs : (∫ x, ψ x * δ_inf x ∂μ) = ∫ x, δ_inf x * ψ x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have hcomm_rhs : (∫ x, ψ x * (ξ_inf + φ_inf.gradient x).det ∂μ) =
      ∫ x, (ξ_inf + φ_inf.gradient x).det * ψ x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [hcomm_lhs, hcomm_rhs, hlhs_eq, hjac_inf]

/-! ## 2. Rellich Subsequence Extraction for Periodic Correctors on $(0, L)^2$ -/

/-- Pulling back the indicator of an $L$-periodic function on `periodicBox2D L 1` along
`planeCoordinates : ℂ → Vec 2` yields an $L^2(\mathbb{C})$ function whose squared $L^2(\mathbb{C})$
integral is at most $9$ times its squared $L^2((0, L)^2)$ integral. -/
lemma memLp_and_integral_sq_periodicBox2D_planeCoordinates {L : ℕ} (hL : 1 ≤ L)
    {F : Vec 2 → ℝ}
    (hF4 : MemLp F 4 (volume.restrict (supercellOpen 2 L)))
    (hF_per : IsPeriodicOnSupercell L F)
    {M : ℝ} (hF_sq : ∫ x in supercellOpen 2 L, (F x) ^ 2 ≤ M) :
    MemLp (fun z : ℂ => (periodicBox2D L 1).indicator F (GClosure.Compactness.planeCoordinates z))
        2 (volume : Measure ℂ) ∧
      (∫ z : ℂ, ((periodicBox2D L 1).indicator F (GClosure.Compactness.planeCoordinates z)) ^ 2) ≤
        9 * M := by
  let B : Set (Vec 2) := periodicBox2D L 1
  have hBm : MeasurableSet B := measurableSet_periodicBox2D L 1
  have hF_B4 : MemLp F 4 (volume.restrict B) :=
    memLp_periodicBox2D_of_isPeriodicOnSupercell hL 1 hF4 hF_per
  let : IsFiniteMeasure (volume.restrict B) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    unfold B periodicBox2D
    rw [MeasureTheory.volume_pi_pi]
    simp only [Fin.prod_univ_two, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hF_B2 : MemLp F 2 (volume.restrict B) := hF_B4.mono_exponent (by norm_num)
  have hF_ind2 : MemLp (B.indicator F) 2 (volume : Measure (Vec 2)) :=
    (memLp_indicator_iff_restrict hBm).mpr hF_B2
  have hmp : MeasurePreserving GClosure.Compactness.planeCoordinates volume volume :=
    Complex.volume_preserving_equiv_pi
  have hme : MeasurableEmbedding GClosure.Compactness.planeCoordinates :=
    Complex.measurableEquivPi.measurableEmbedding
  have hlp : MemLp (fun z : ℂ => B.indicator F (GClosure.Compactness.planeCoordinates z)) 2 volume :=
    hF_ind2.comp_measurePreserving hmp
  refine ⟨hlp, ?_⟩
  have hint_comp :
      (∫ z : ℂ, (B.indicator F (GClosure.Compactness.planeCoordinates z)) ^ 2) =
        ∫ x : Vec 2, (B.indicator F x) ^ 2 :=
    hmp.integral_comp hme (fun x => (B.indicator F x) ^ 2)
  have hind_sq : (fun x : Vec 2 => (B.indicator F x) ^ 2) = B.indicator (fun x => (F x) ^ 2) := by
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [hint_comp, hind_sq, integral_indicator hBm]
  have hF2_cell : MemLp F 2 (volume.restrict (supercellOpen 2 L)) := by
    let : IsFiniteMeasure (volume.restrict (supercellOpen 2 L)) :=
      isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
    exact hF4.mono_exponent (by norm_num)
  have hsq_per : IsPeriodicOnSupercell L (fun x => (F x) ^ 2) := by
    intro x i
    dsimp only
    rw [hF_per x i]
  have hbox := (integrableOn_and_setIntegral_periodicBox2D hL 1
    hF2_cell.integrable_sq hsq_per).2
  have hcard : ((cellIndexFinset 1).card : ℝ) = 9 := by
    unfold cellIndexFinset
    norm_num
  change (∫ x in periodicBox2D L 1, (F x) ^ 2) ≤ 9 * M
  rw [hbox, hcard]
  linarith

/-- **Rellich compactness for a sequence of periodic correctors on $(0, L)^2$.**
If a sequence $\varphi_k \in \mathrm{SobolevPeriodicCorrector2D}\,L$ has uniformly bounded
$L^2((0, L)^2)$ integrals of $\varphi_{k, a}$ and $\partial_b \varphi_{k, a}$ ($b \in \{0, 1\}$),
then there exist a strictly monotone subsequence $\sigma : \mathbb{N} \to \mathbb{N}$ and a function
$u_\infty \in L^2((0, L)^2)$ such that $\int_{(0, L)^2} (\varphi_{\sigma(k), a} - u_\infty)^2 \to 0$. -/
theorem exists_L2_subseq_of_sobolevPeriodicCorrector2D {L : ℕ} (hL : 1 ≤ L)
    (φ : ℕ → SobolevPeriodicCorrector2D L) (a : Fin 2)
    {M : ℝ} (_hM0 : 0 ≤ M)
    (hu_bdd : ∀ k, ∫ x in supercellOpen 2 L, ((φ k).toFun x a) ^ 2 ≤ M)
    (hdu_bdd : ∀ k b, ∫ x in supercellOpen 2 L, ((φ k).gradient x a b) ^ 2 ≤ M) :
    ∃ (σ : ℕ → ℕ) (u_inf : Vec 2 → ℝ),
      StrictMono σ ∧
      MemLp u_inf 2 (volume.restrict (supercellOpen 2 L)) ∧
      Tendsto (fun k => ∫ x in supercellOpen 2 L, ((φ (σ k)).toFun x a - u_inf x) ^ 2)
        atTop (𝓝 0) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let K_vec : Set (Vec 2) := Set.Icc (0 : Vec 2) (fun _ => (L : ℝ))
  let U_vec : Set (Vec 2) := Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (-(L : ℝ)) (2 * (L : ℝ)))
  let B_vec : Set (Vec 2) := periodicBox2D L 1
  let K : Set ℂ := GClosure.Compactness.planeCoordinates.symm '' K_vec
  let Ω : Set ℂ := GClosure.Compactness.planeCoordinates ⁻¹' U_vec
  have hK : IsCompact K :=
    isCompact_Icc.image GClosure.Compactness.planeCoordinates.symm.continuous
  have hU_vec_open : IsOpen U_vec := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hΩo : IsOpen Ω := hU_vec_open.preimage GClosure.Compactness.planeCoordinates.continuous
  have hΩb : Bornology.IsBounded Ω := by
    have hsub : Ω ⊆ GClosure.Compactness.planeCoordinates.symm ''
        Set.Icc (fun _ : Fin 2 => -(L : ℝ)) (fun _ : Fin 2 => 2 * (L : ℝ)) := by
      intro z hz
      refine ⟨GClosure.Compactness.planeCoordinates z, ?_,
        GClosure.Compactness.planeCoordinates.symm_apply_apply z⟩
      exact ⟨fun i => le_of_lt (hz i (Set.mem_univ i)).1,
        fun i => le_of_lt (hz i (Set.mem_univ i)).2⟩
    exact (isCompact_Icc.image GClosure.Compactness.planeCoordinates.symm.continuous).isBounded.subset hsub
  have hKΩ : K ⊆ Ω := by
    rintro z ⟨x, hx, rfl⟩ i -
    simp only [ContinuousLinearEquiv.apply_symm_apply, Set.mem_Ioo]
    have hx0 : 0 ≤ x i := hx.1 i
    have hxL : x i ≤ (L : ℝ) := hx.2 i
    exact ⟨by linarith, by linarith⟩
  have hU_sub_B : U_vec ⊆ B_vec := by
    intro x hx i _
    have hi := hx i (Set.mem_univ i)
    simp only [Set.mem_Ioo] at hi
    simp only [Set.mem_Ico]
    push_cast
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  obtain ⟨χ, hχ_smooth, hχc, hχ_supp, hχ_one, hχ_Icc⟩ :=
    EllipticPdes.exists_contDiff_one_on_compact hK hΩo hKΩ
  have hχ_norm : ∀ z : ℂ, ‖χ z‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ_Icc z).1]
    exact (hχ_Icc z).2
  have hdχ_cont : Continuous (fderiv ℝ χ) := hχ_smooth.continuous_fderiv (by simp)
  have hdχ_supp : HasCompactSupport (fderiv ℝ χ) := hχc.fderiv ℝ
  obtain ⟨Cdχ₀, hCdχ₀⟩ := hdχ_supp.exists_bound_of_continuous hdχ_cont
  let Cdχ : ℝ := max Cdχ₀ 0
  have hCdχ_nn : 0 ≤ Cdχ := le_max_right Cdχ₀ 0
  have hCdχ : ∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ Cdχ :=
    fun z => le_trans (hCdχ₀ z) (le_max_left Cdχ₀ 0)
  let vχ : ℂ → ℂ := fun z => (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ χ z)
  have hvχ_cont : Continuous vχ :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp hdχ_cont
  have hvχ_norm : ∀ z : ℂ, ‖vχ z‖ ≤ Cdχ := by
    intro z
    dsimp [vχ]
    rw [LinearIsometryEquiv.norm_map]
    exact hCdχ z
  have hvχ_zero_outside_B : ∀ z : ℂ, GClosure.Compactness.planeCoordinates z ∉ B_vec → vχ z = 0 := by
    intro z hzB
    have hz_not_tsupp : z ∉ tsupport χ := by
      intro hz
      exact hzB (hU_sub_B (hχ_supp hz))
    have h0 : χ =ᶠ[𝓝 z] 0 :=
      (isClosed_tsupport (f := χ)).isOpen_compl.eventually_mem hz_not_tsupp |>.mono
        fun y hy => image_eq_zero_of_notMem_tsupport hy
    dsimp [vχ]
    rw [h0.fderiv_eq]
    simp
  have hχ_zero_outside_B : ∀ z : ℂ, GClosure.Compactness.planeCoordinates z ∉ B_vec → χ z = 0 := by
    intro z hzB
    have hz_not_tsupp : z ∉ tsupport χ := fun hz => hzB (hU_sub_B (hχ_supp hz))
    exact image_eq_zero_of_notMem_tsupport hz_not_tsupp
  -- Define `w k : ℂ → ℝ` and `g k : ℂ → ℂ`
  let u : ℕ → Vec 2 → ℝ := fun k x => (φ k).toFun x a
  let Du : ℕ → Vec 2 → Vec 2 := fun k x b => (φ k).gradient x a b
  let w : ℕ → ℂ → ℝ := fun k z => χ z * u k (GClosure.Compactness.planeCoordinates z)
  let g : ℕ → ℂ → ℂ := fun k z =>
    χ z • GClosure.Compactness.planeCoordinates.symm (Du k (GClosure.Compactness.planeCoordinates z)) +
      u k (GClosure.Compactness.planeCoordinates z) • vχ z
  have hw_cs : ∀ k, HasCompactSupport (w k) := fun _ => hχc.mul_right
  have hw_supp : ∀ k, tsupport (w k) ⊆ Ω := fun _ => tsupport_mul_subset_left.trans hχ_supp
  have hwg : ∀ k, EllipticPdes.HasWeakFDerivOn ⊤ (w k) (fun z => innerSL ℝ (g k z)) volume := by
    intro k
    have hbase := GClosure.Compactness.weakGradient_planeCoordinates
      ((φ k).locallyIntegrable a) ((φ k).gradient_locallyIntegrable a) ((φ k).hasWeakGradient a)
    have hprod := hbase.smul_left hχ_smooth
    convert hprod using 1
    funext z
    ext y
    simp only [g, vχ, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left, inner_smul_left,
      InnerProductSpace.toDual_symm_apply, RCLike.conj_to_real, smul_eq_mul]
    ring
  -- Dominate `w k` and `g k` by real-valued `L^2(ℂ)` box indicators
  let u_box : ℕ → ℂ → ℝ :=
    fun k z => B_vec.indicator (u k) (GClosure.Compactness.planeCoordinates z)
  let d₀_box : ℕ → ℂ → ℝ :=
    fun k z => B_vec.indicator (fun x => Du k x 0) (GClosure.Compactness.planeCoordinates z)
  let d₁_box : ℕ → ℂ → ℝ :=
    fun k z => B_vec.indicator (fun x => Du k x 1) (GClosure.Compactness.planeCoordinates z)
  have hu_box : ∀ k, MemLp (u_box k) 2 volume ∧ (∫ z : ℂ, (u_box k z) ^ 2) ≤ 9 * M :=
    fun k => memLp_and_integral_sq_periodicBox2D_planeCoordinates hL ((φ k).memLp a)
      (fun x i => congrFun ((φ k).periodic_toFun x i) a) (hu_bdd k)
  have hd₀_box : ∀ k, MemLp (d₀_box k) 2 volume ∧ (∫ z : ℂ, (d₀_box k z) ^ 2) ≤ 9 * M :=
    fun k => memLp_and_integral_sq_periodicBox2D_planeCoordinates hL ((φ k).gradient_memLp a 0)
      (fun x i => congrFun (congrFun ((φ k).periodic_gradient x i) a) 0) (hdu_bdd k 0)
  have hd₁_box : ∀ k, MemLp (d₁_box k) 2 volume ∧ (∫ z : ℂ, (d₁_box k z) ^ 2) ≤ 9 * M :=
    fun k => memLp_and_integral_sq_periodicBox2D_planeCoordinates hL ((φ k).gradient_memLp a 1)
      (fun x i => congrFun (congrFun ((φ k).periodic_gradient x i) a) 1) (hdu_bdd k 1)
  have hw_dom : ∀ k z, ‖w k z‖ ≤ ‖u_box k z‖ := by
    intro k z
    change ‖χ z * u k (GClosure.Compactness.planeCoordinates z)‖ ≤
      ‖B_vec.indicator (u k) (GClosure.Compactness.planeCoordinates z)‖
    by_cases hzB : GClosure.Compactness.planeCoordinates z ∈ B_vec
    · rw [Set.indicator_of_mem hzB, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_norm z)
    · rw [Set.indicator_of_notMem hzB, hχ_zero_outside_B z hzB, zero_mul]
  have hw_lp : ∀ k, MemLp (w k) 2 volume := by
    intro k
    have hm : AEStronglyMeasurable (w k) volume :=
      hχ_smooth.continuous.aestronglyMeasurable.mul
        ((GClosure.Compactness.locallyIntegrable_planeCoordinates ((φ k).locallyIntegrable a)).aestronglyMeasurable)
    exact (hu_box k).1.norm.mono' hm (Eventually.of_forall (hw_dom k))
  let G_dom : ℕ → ℂ → ℝ :=
    fun k z => ‖d₀_box k z‖ + ‖d₁_box k z‖ + Cdχ * ‖u_box k z‖
  have hG_dom_lp : ∀ k, MemLp (G_dom k) 2 volume :=
    fun k => (((hd₀_box k).1.norm.add (hd₁_box k).1.norm).add ((hu_box k).1.norm.const_mul Cdχ))
  have hg_dom : ∀ k z, ‖g k z‖ ≤ G_dom k z := by
    intro k z
    change ‖χ z • GClosure.Compactness.planeCoordinates.symm (Du k (GClosure.Compactness.planeCoordinates z)) +
        u k (GClosure.Compactness.planeCoordinates z) • vχ z‖ ≤
      ‖B_vec.indicator (fun x => Du k x 0) (GClosure.Compactness.planeCoordinates z)‖ +
        ‖B_vec.indicator (fun x => Du k x 1) (GClosure.Compactness.planeCoordinates z)‖ +
        Cdχ * ‖B_vec.indicator (u k) (GClosure.Compactness.planeCoordinates z)‖
    by_cases hzB : GClosure.Compactness.planeCoordinates z ∈ B_vec
    · rw [Set.indicator_of_mem hzB, Set.indicator_of_mem hzB, Set.indicator_of_mem hzB]
      have hvec : ∀ v : Vec 2, ‖GClosure.Compactness.planeCoordinates.symm v‖ ≤ ‖v 0‖ + ‖v 1‖ := by
        intro v
        have heq : GClosure.Compactness.planeCoordinates.symm v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
          GClosure.Compactness.planeCoordinates_symm_apply v
        rw [heq]
        calc
          ‖(v 0 : ℂ) + (v 1 : ℂ) * Complex.I‖
            ≤ ‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = ‖v 0‖ + ‖v 1‖ := by simp [Complex.norm_real]
      calc
        ‖χ z • GClosure.Compactness.planeCoordinates.symm (Du k (GClosure.Compactness.planeCoordinates z)) +
            u k (GClosure.Compactness.planeCoordinates z) • vχ z‖
          ≤ ‖χ z • GClosure.Compactness.planeCoordinates.symm (Du k (GClosure.Compactness.planeCoordinates z))‖ +
              ‖u k (GClosure.Compactness.planeCoordinates z) • vχ z‖ := norm_add_le _ _
        _ = ‖χ z‖ * ‖GClosure.Compactness.planeCoordinates.symm (Du k (GClosure.Compactness.planeCoordinates z))‖ +
              ‖u k (GClosure.Compactness.planeCoordinates z)‖ * ‖vχ z‖ := by
            rw [norm_smul, norm_smul]
        _ ≤ 1 * (‖Du k (GClosure.Compactness.planeCoordinates z) 0‖ +
              ‖Du k (GClosure.Compactness.planeCoordinates z) 1‖) +
              ‖u k (GClosure.Compactness.planeCoordinates z)‖ * Cdχ := by
            gcongr
            · exact hχ_norm z
            · exact hvec _
            · exact hvχ_norm z
        _ = ‖Du k (GClosure.Compactness.planeCoordinates z) 0‖ +
              ‖Du k (GClosure.Compactness.planeCoordinates z) 1‖ +
              Cdχ * ‖u k (GClosure.Compactness.planeCoordinates z)‖ := by ring
    · rw [Set.indicator_of_notMem hzB, Set.indicator_of_notMem hzB, Set.indicator_of_notMem hzB,
        hχ_zero_outside_B z hzB, hvχ_zero_outside_B z hzB]
      simp
  have hg_lp : ∀ k, MemLp (g k) 2 volume := by
    intro k
    have hm_u : AEStronglyMeasurable (fun z => u k (GClosure.Compactness.planeCoordinates z)) volume :=
      (GClosure.Compactness.locallyIntegrable_planeCoordinates ((φ k).locallyIntegrable a)).aestronglyMeasurable
    have hm_d0 : AEStronglyMeasurable (fun z => Du k (GClosure.Compactness.planeCoordinates z) 0) volume :=
      (GClosure.Compactness.locallyIntegrable_planeCoordinates ((φ k).gradient_locallyIntegrable a 0)).aestronglyMeasurable
    have hm_d1 : AEStronglyMeasurable (fun z => Du k (GClosure.Compactness.planeCoordinates z) 1) volume :=
      (GClosure.Compactness.locallyIntegrable_planeCoordinates ((φ k).gradient_locallyIntegrable a 1)).aestronglyMeasurable
    have hm_Du : AEStronglyMeasurable
        (fun z => GClosure.Compactness.planeCoordinates.symm (Du k (GClosure.Compactness.planeCoordinates z)))
        volume := by
      have heq : (fun z => GClosure.Compactness.planeCoordinates.symm (Du k (GClosure.Compactness.planeCoordinates z))) =
          fun z => (Du k (GClosure.Compactness.planeCoordinates z) 0) • (1 : ℂ) +
            (Du k (GClosure.Compactness.planeCoordinates z) 1) • Complex.I := by
        funext z
        simp [GClosure.Compactness.planeCoordinates_symm_apply, Complex.real_smul]
      rw [heq]
      exact (hm_d0.smul aestronglyMeasurable_const).add (hm_d1.smul aestronglyMeasurable_const)
    have hm_g : AEStronglyMeasurable (g k) volume :=
      (hχ_smooth.continuous.aestronglyMeasurable.smul hm_Du).add
        (hm_u.smul hvχ_cont.aestronglyMeasurable)
    exact (hG_dom_lp k).mono' hm_g (Eventually.of_forall (hg_dom k))
  -- Uniform `H¹(Ω)` energy bound
  let C_tot : ℝ := 9 * M + 27 * (2 + Cdχ ^ 2) * M
  have h_energy_bdd : ∀ k,
      ‖((hw_lp k).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w k)‖ ^ 2 +
      ‖((hg_lp k).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (g k)‖ ^ 2 ≤ C_tot := by
    intro k
    have hw_sq_le : ‖((hw_lp k).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w k)‖ ^ 2 ≤
        9 * M := by
      have h1 : ‖((hw_lp k).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w k)‖ ^ 2 =
          ∫ z in Ω, (w k z) ^ 2 := by
        rw [L2.norm_sq_eq_integral_sq]
        exact integral_congr_ae (by
          filter_upwards [((hw_lp k).mono_measure (Measure.restrict_le_self (s := Ω))).coeFn_toLp]
            with z hz; rw [hz])
      have h2 : (∫ z in Ω, (w k z) ^ 2) ≤ ∫ z : ℂ, (w k z) ^ 2 :=
        setIntegral_le_integral (hw_lp k).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
      have h3 : (∫ z : ℂ, (w k z) ^ 2) ≤ ∫ z : ℂ, (u_box k z) ^ 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (hu_box k).1.integrable_sq (Eventually.of_forall fun z => ?_)
        have hdom := hw_dom k z
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hdom
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdom 2
        rwa [sq_abs, sq_abs] at hsq
      linarith [h1, h2, h3, (hu_box k).2]
    have hg_sq_le : ‖((hg_lp k).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (g k)‖ ^ 2 ≤
        27 * (2 + Cdχ ^ 2) * M := by
      have hG_sq : (∫ z : ℂ, (G_dom k z) ^ 2) ≤
          3 * (∫ z : ℂ, (d₀_box k z) ^ 2) + 3 * (∫ z : ℂ, (d₁_box k z) ^ 2) +
            3 * Cdχ ^ 2 * ∫ z : ℂ, (u_box k z) ^ 2 := by
        have hint0 : Integrable (fun z : ℂ => 3 * (d₀_box k z) ^ 2) volume :=
          (hd₀_box k).1.integrable_sq.const_mul 3
        have hint1 : Integrable (fun z : ℂ => 3 * (d₁_box k z) ^ 2) volume :=
          (hd₁_box k).1.integrable_sq.const_mul 3
        have hintu : Integrable (fun z : ℂ => 3 * Cdχ ^ 2 * (u_box k z) ^ 2) volume :=
          (hu_box k).1.integrable_sq.const_mul (3 * Cdχ ^ 2)
        have hint01 : Integrable (fun z : ℂ => 3 * (d₀_box k z) ^ 2 + 3 * (d₁_box k z) ^ 2) volume :=
          hint0.add hint1
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_add hint0 hint1, ← integral_add hint01 hintu]
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (hint01.add hintu) (Eventually.of_forall fun z => ?_)
        change (‖d₀_box k z‖ + ‖d₁_box k z‖ + Cdχ * ‖u_box k z‖) ^ 2 ≤
          3 * (d₀_box k z) ^ 2 + 3 * (d₁_box k z) ^ 2 + 3 * Cdχ ^ 2 * (u_box k z) ^ 2
        have hA2 : ‖d₀_box k z‖ ^ 2 = (d₀_box k z) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        have hB2 : ‖d₁_box k z‖ ^ 2 = (d₁_box k z) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        have hC2 : (Cdχ * ‖u_box k z‖) ^ 2 = Cdχ ^ 2 * (u_box k z) ^ 2 := by
          rw [mul_pow, Real.norm_eq_abs, sq_abs]
        nlinarith [hA2, hB2, hC2,
          sq_nonneg (‖d₀_box k z‖ - ‖d₁_box k z‖),
          sq_nonneg (‖d₀_box k z‖ - Cdχ * ‖u_box k z‖),
          sq_nonneg (‖d₁_box k z‖ - Cdχ * ‖u_box k z‖)]
      have h1 : ‖((hg_lp k).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (g k)‖ ^ 2 =
          ∫ z in Ω, ‖g k z‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [((hg_lp k).mono_measure (Measure.restrict_le_self (s := Ω))).coeFn_toLp]
          with z hz
        rw [hz, real_inner_self_eq_norm_sq]
      have h2 : (∫ z in Ω, ‖g k z‖ ^ 2) ≤ ∫ z : ℂ, ‖g k z‖ ^ 2 :=
        setIntegral_le_integral (hg_lp k).norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
      have h3 : (∫ z : ℂ, ‖g k z‖ ^ 2) ≤ ∫ z : ℂ, (G_dom k z) ^ 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (hG_dom_lp k).integrable_sq (Eventually.of_forall fun z => ?_)
        exact pow_le_pow_left₀ (norm_nonneg _) (hg_dom k z) 2
      have h4 : (∫ z : ℂ, (G_dom k z) ^ 2) ≤ 27 * (2 + Cdχ ^ 2) * M := by
        calc
          (∫ z : ℂ, (G_dom k z) ^ 2)
            ≤ 3 * (9 * M) + 3 * (9 * M) + 3 * Cdχ ^ 2 * (9 * M) := by
                linarith [hG_sq, (hd₀_box k).2, (hd₁_box k).2,
                  mul_le_mul_of_nonneg_left (hu_box k).2 (by positivity : (0 : ℝ) ≤ 3 * Cdχ ^ 2)]
          _ = 27 * (2 + Cdχ ^ 2) * M := by ring
      linarith [h1, h2, h3, h4]
    dsimp [C_tot]
    linarith
  -- Apply `exists_L2_subsequence_of_weakGradient_energy`
  obtain ⟨u_lim_C, σ, hσ, ht_C⟩ :=
    GClosure.Compactness.exists_L2_subsequence_of_weakGradient_energy
      hΩo hΩb w g hw_lp hg_lp hwg hw_cs hw_supp C_tot h_energy_bdd
  -- Restrict from `Ω ⊆ ℂ` to `supercellOpen 2 L ⊆ Vec 2`
  let u_inf : Vec 2 → ℝ := fun x => (u_lim_C : ℂ → ℝ) (GClosure.Compactness.planeCoordinates.symm x)
  have hQ_sub_Ω : GClosure.Compactness.planeCoordinates.symm '' (supercellOpen 2 L) ⊆ Ω := by
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    refine hKΩ ⟨x, ?_, rfl⟩
    exact ⟨fun i => le_of_lt (hx i).1, fun i => le_of_lt (hx i).2⟩
  have hmp_symm : MeasurePreserving GClosure.Compactness.planeCoordinates.symm volume volume :=
    Complex.volume_preserving_equiv_pi.symm
  have hme_symm : MeasurableEmbedding GClosure.Compactness.planeCoordinates.symm :=
    Complex.measurableEquivPi.symm.measurableEmbedding
  have hu_lim_C_lp : MemLp (u_lim_C : ℂ → ℝ) 2 (volume.restrict Ω) := Lp.memLp u_lim_C
  have hu_inf_lp : MemLp u_inf 2 (volume.restrict (supercellOpen 2 L)) := by
    have hsub : supercellOpen 2 L ⊆ GClosure.Compactness.planeCoordinates.symm ⁻¹' Ω := by
      intro x hx
      exact hQ_sub_Ω ⟨x, hx, rfl⟩
    have hpull : MemLp u_inf 2 (volume.restrict (GClosure.Compactness.planeCoordinates.symm ⁻¹' Ω)) := by
      rw [← memLp_indicator_iff_restrict (hme_symm.measurable hΩo.measurableSet)]
      have hind_eq : (GClosure.Compactness.planeCoordinates.symm ⁻¹' Ω).indicator u_inf =
          fun x => (Ω.indicator (u_lim_C : ℂ → ℝ)) (GClosure.Compactness.planeCoordinates.symm x) := by
        funext x
        by_cases hx : GClosure.Compactness.planeCoordinates.symm x ∈ Ω
        · have hx' : x ∈ GClosure.Compactness.planeCoordinates.symm ⁻¹' Ω := hx
          rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
        · have hx' : x ∉ GClosure.Compactness.planeCoordinates.symm ⁻¹' Ω := hx
          rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
      rw [hind_eq]
      exact ((memLp_indicator_iff_restrict hΩo.measurableSet).mpr hu_lim_C_lp).comp_measurePreserving hmp_symm
    exact hpull.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine ⟨σ, u_inf, hσ, hu_inf_lp, ?_⟩
  have ht_norm_sub : Tendsto
      (fun k => ‖((hw_lp (σ k)).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w (σ k)) - u_lim_C‖ ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp ht_C).pow 2
  refine squeeze_zero (fun k => integral_nonneg fun x => sq_nonneg _) (fun k => ?_) ht_norm_sub
  rw [L2.norm_sq_eq_integral_sq]
  have hrhs_eq :
      (∫ z in Ω, (((hw_lp (σ k)).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w (σ k)) - u_lim_C) z ^ 2) =
        ∫ z in Ω, (w (σ k) z - (u_lim_C : ℂ → ℝ) z) ^ 2 := by
    refine integral_congr_ae ?_
    have hcoe := ((hw_lp (σ k)).mono_measure (Measure.restrict_le_self (s := Ω))).coeFn_toLp
    filter_upwards [Lp.coeFn_sub
      (((hw_lp (σ k)).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w (σ k))) u_lim_C,
      hcoe] with z hsub hz
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hz]
  rw [hrhs_eq]
  have hQ_eq :
      (∫ x in supercellOpen 2 L, ((φ (σ k)).toFun x a - u_inf x) ^ 2) =
        ∫ x in supercellOpen 2 L,
          (w (σ k) (GClosure.Compactness.planeCoordinates.symm x) -
            (u_lim_C : ℂ → ℝ) (GClosure.Compactness.planeCoordinates.symm x)) ^ 2 := by
    refine setIntegral_congr_fun (measurableSet_supercellOpen 2 L) fun x hx => ?_
    have hxK : GClosure.Compactness.planeCoordinates.symm x ∈ K :=
      ⟨x, ⟨fun i => le_of_lt (hx i).1, fun i => le_of_lt (hx i).2⟩, rfl⟩
    have hwx : w (σ k) (GClosure.Compactness.planeCoordinates.symm x) = (φ (σ k)).toFun x a := by
      change χ (GClosure.Compactness.planeCoordinates.symm x) *
        (φ (σ k)).toFun (GClosure.Compactness.planeCoordinates (GClosure.Compactness.planeCoordinates.symm x)) a =
        (φ (σ k)).toFun x a
      rw [hχ_one _ hxK, one_mul, ContinuousLinearEquiv.apply_symm_apply]
    rw [hwx]
  rw [hQ_eq]
  have himg := hmp_symm.setIntegral_image_emb hme_symm
    (fun z : ℂ => (w (σ k) z - (u_lim_C : ℂ → ℝ) z) ^ 2) (supercellOpen 2 L)
  rw [← himg]
  have hint_Ω : IntegrableOn (fun z : ℂ => (w (σ k) z - (u_lim_C : ℂ → ℝ) z) ^ 2) Ω volume :=
    (((hw_lp (σ k)).mono_measure (Measure.restrict_le_self (s := Ω))).sub hu_lim_C_lp).integrable_sq
  exact setIntegral_mono_set hint_Ω (Eventually.of_forall fun _ => sq_nonneg _)
    hQ_sub_Ω.eventuallyLE

/-! ## 3. Elementary Pointwise Bounds -/

/-- Pointwise bound $(A_{a, b})^4 \le (\mathrm{matNorm}\,A)^4$ for any $2 \times 2$ matrix $A$. -/
lemma entry_pow_four_le_matNorm_pow_four (A : Mat 2 2) (a b : Fin 2) :
    (A a b) ^ 4 ≤ (matNorm A) ^ 4 := by
  have hsq : (A a b) ^ 2 ≤ (matNorm A) ^ 2 := by
    rw [matNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1), sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
  calc
    (A a b) ^ 4 = ((A a b) ^ 2) ^ 2 := by ring
    _ ≤ ((matNorm A) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = (matNorm A) ^ 4 := by ring

/-- Pointwise bound $(\det A)^2 \le \sum_{a, b} (A_{a, b})^4$ for any $2 \times 2$ matrix $A$. -/
lemma det_sq_le_sum_entry_pow_four (A : Mat 2 2) :
    (A.det) ^ 2 ≤ (A 0 0) ^ 4 + (A 1 1) ^ 4 + (A 0 1) ^ 4 + (A 1 0) ^ 4 := by
  rw [Matrix.det_fin_two]
  nlinarith [sq_nonneg (A 0 0 * A 1 1 + A 0 1 * A 1 0),
    sq_nonneg ((A 0 0) ^ 2 - (A 1 1) ^ 2),
    sq_nonneg ((A 0 1) ^ 2 - (A 1 0) ^ 2)]

/-- Elementary quartic-to-linear and quartic-to-quadratic bounds on $\mathbb{R}$. -/
lemma abs_le_pow_four_add_two (t : ℝ) : |t| ≤ t ^ 4 + 2 := by
  nlinarith [sq_nonneg (|t| - 1), sq_nonneg (t ^ 2 - 1), abs_nonneg t, sq_abs t]

lemma sq_le_pow_four_add_one (t : ℝ) : t ^ 2 ≤ t ^ 4 + 1 := by
  nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg t]

end GClosure.Foundations
