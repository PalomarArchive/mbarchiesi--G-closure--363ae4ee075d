module

public import GClosure.Analysis.Rigidity.WeakDerivativeIdentification
public import GClosure.Analysis.Compactness.EllipticPdes.Embedding.Convolution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-!
# Local rigidity from distributional planar derivatives

This combines the adapted RiemannDynamics Weyl lemma, uniqueness of actual
weak derivatives, and the maximum-modulus argument, on balls of the plane.
The two main results are `exists_holomorphic_ae_eq_of_weak_cauchyRiemann_ball`
(a locally integrable map with bounded weak gradient that satisfies the
Cauchy--Riemann equations almost everywhere agrees almost everywhere on a ball
with a holomorphic map) and `ae_const_of_weak_cauchyRiemann_ball` (constant-modulus
rigidity on a ball, without assuming continuity).
-/

open Set MeasureTheory Filter Topology Complex
open scoped ContDiff ENNReal NNReal

namespace GClosure.Analysis.Rigidity

/-- A weak directional derivative depends only on the a.e. equivalence class of the function
and of its derivative on the open set `Ω`. -/
theorem HasWeakDirDeriv.congr_ae {v : ℂ} {f₁ f₂ g₁ g₂ : ℂ → ℂ} {Ω : Set ℂ}
    (h : HasWeakDirDeriv v g₁ f₁ Ω)
    (hf : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω → f₁ z = f₂ z)
    (hg : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω → g₁ z = g₂ z) :
    HasWeakDirDeriv v g₂ f₂ Ω := by
  intro φ hφ hcs htsupp
  have hts_dφ : tsupport (fun z => (fderiv ℝ φ z) v) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans htsupp
  have ef : (∫ z, ((fderiv ℝ φ z) v) • f₂ z) = ∫ z, ((fderiv ℝ φ z) v) • f₁ z := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with z hz
    by_cases hmem : z ∈ tsupport (fun w => (fderiv ℝ φ w) v)
    · rw [hz (hts_dφ hmem)]
    · have h0 : (fderiv ℝ φ z) v = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun w => (fderiv ℝ φ w) v) hmem
      simp [h0]
  have eg : (∫ z, φ z • g₂ z) = ∫ z, φ z • g₁ z := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with z hz
    by_cases hmem : z ∈ tsupport φ
    · rw [hz (htsupp hmem)]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hmem
      simp [h0]
  rw [ef, eg, h φ hφ hcs htsupp]

/-- A weak gradient depends only on the a.e. equivalence class of `f`, `gx`, `gy` on `Ω`. -/
theorem HasWeakGradient.congr_ae {f₁ f₂ gx₁ gx₂ gy₁ gy₂ : ℂ → ℂ} {Ω : Set ℂ}
    (h : HasWeakGradient gx₁ gy₁ f₁ Ω)
    (hf : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω → f₁ z = f₂ z)
    (hgx : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω → gx₁ z = gx₂ z)
    (hgy : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω → gy₁ z = gy₂ z) :
    HasWeakGradient gx₂ gy₂ f₂ Ω :=
  ⟨h.1.congr_ae hf hgx, h.2.congr_ae hf hgy⟩

/-- Restriction of a weak directional derivative to a smaller open set. -/
theorem HasWeakDirDeriv.mono {v : ℂ} {f g : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : HasWeakDirDeriv v g f Ω) (hsub : Ω' ⊆ Ω) :
    HasWeakDirDeriv v g f Ω' :=
  fun φ hφ hcs htsupp => h φ hφ hcs (htsupp.trans hsub)

/-- Restriction of a weak gradient to a smaller open set. -/
theorem HasWeakGradient.mono {f gx gy : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : HasWeakGradient gx gy f Ω) (hsub : Ω' ⊆ Ω) :
    HasWeakGradient gx gy f Ω' :=
  ⟨h.1.mono hsub, h.2.mono hsub⟩

/-- A full-measure subset of a nonempty open set in `ℂ` is dense in that open set. -/
private lemma dense_of_ae_ball {B : Set ℂ} (hB_open : IsOpen B)
    {P : ℂ → Prop} (hP : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ B → P z) :
    ∀ w ∈ B, ∀ ε > 0, ∃ z ∈ B, P z ∧ dist z w < ε := by
  intro w hw ε hε
  obtain ⟨r, hr0, hrB⟩ := Metric.isOpen_iff.mp hB_open w hw
  set δ := min r ε
  have hδ0 : 0 < δ := lt_min hr0 hε
  have hball_sub : Metric.ball w δ ⊆ B :=
    (Metric.ball_subset_ball (min_le_left r ε)).trans hrB
  have hpos : 0 < volume (Metric.ball w δ) :=
    Metric.measure_ball_pos volume w hδ0
  have h_not_ae : ¬ (∀ᵐ z ∂(volume : Measure ℂ), z ∉ Metric.ball w δ) := by
    intro h_ae
    apply hpos.ne'
    exact measure_mono_null (fun z hz => by simpa using hz) (ae_iff.mp h_ae)
  have h_ex : ∃ z, P z ∧ z ∈ Metric.ball w δ := by
    by_contra h_no
    apply h_not_ae
    filter_upwards [hP] with z hz hz_ball
    exact h_no ⟨z, hz (hball_sub hz_ball), hz_ball⟩
  obtain ⟨z, hzP, hz_ball⟩ := h_ex
  exact ⟨z, hball_sub hz_ball, hzP, (Metric.mem_ball.mp hz_ball).trans_le (min_le_right r ε)⟩

/-- **Local holomorphic representative on a ball without assuming continuity of `f`.**
If `f` is locally integrable on an open set `V ⊆ ℂ`, has weak gradient `(gx, gy)` on `V`
with `gx + I * gy = 0` a.e. on `V` and `‖gx z‖ ≤ M` a.e. on `V`, then on any ball
`B = Metric.ball z₀ (4 * r)` (`r > 0`) with `Metric.closedBall z₀ (6 * r) ⊆ V`, there exists a
holomorphic function `f_star : ℂ → ℂ` on `B` such that `f_star = f` a.e. on `B` and
`deriv f_star = gx` a.e. on `B`. -/
theorem exists_holomorphic_ae_eq_of_weak_cauchyRiemann_ball
    {V : Set ℂ} {f gx gy : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ}
    (_hV : IsOpen V) (hr0 : 0 < r) (_hM0 : 0 ≤ M)
    (hcbV : Metric.closedBall z₀ (6 * r) ⊆ V)
    (hf : LocallyIntegrableOn f V)
    (hgrad : HasWeakGradient gx gy f V)
    (hgx : LocallyIntegrableOn gx V)
    (hgy : LocallyIntegrableOn gy V)
    (hcomb : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ V → gx z + Complex.I * gy z = 0)
    (hbound : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ V → ‖gx z‖ ≤ M) :
    ∃ f_star : ℂ → ℂ,
      DifferentiableOn ℂ f_star (Metric.ball z₀ (4 * r)) ∧
      (∀ᵐ z ∂(volume : Measure ℂ), z ∈ Metric.ball z₀ (4 * r) → f_star z = f z) ∧
      (∀ᵐ z ∂(volume : Measure ℂ), z ∈ Metric.ball z₀ (4 * r) → deriv f_star z = gx z) := by
  classical
  set B := Metric.ball z₀ (4 * r) with hBdef
  have hball5V : Metric.ball z₀ (5 * r) ⊆ V :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcbV
  have hB_sub5 : B ⊆ Metric.ball z₀ (5 * r) := Metric.ball_subset_ball (by linarith)
  have hB_subV : B ⊆ V := hB_sub5.trans hball5V
  -- Smooth cutoff `χ`: `1` on `closedBall z₀ (5 * r)`, support in `closedBall z₀ (6 * r)`.
  set χ : ContDiffBump z₀ :=
    { rIn := 5 * r, rOut := 6 * r,
      rIn_pos := by linarith,
      rIn_lt_rOut := by linarith } with hχdef
  have hrIn : χ.rIn = 5 * r := rfl
  have hrOut : χ.rOut = 6 * r := rfl
  set F : ℂ → ℂ := fun w => ((χ w : ℝ) : ℂ) * f w with hFdef
  have hFf : ∀ u ∈ Metric.ball z₀ (5 * r), F u = f u := by
    intro u hu
    have hχ1 : χ u = 1 := χ.one_of_mem_closedBall
      (show u ∈ Metric.closedBall z₀ χ.rIn by
        rw [hrIn]; exact Metric.ball_subset_closedBall hu)
    simp [hFdef, hχ1]
  have hint_compact : ∀ {ψ : ℂ → ℝ} {g : ℂ → ℂ},
      Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ V → LocallyIntegrableOn g V →
      Integrable (fun u => ψ u • g u) volume := by
    intro ψ g hψc hψk hψsub hg
    have hK : IsCompact (tsupport ψ) := hψk
    have hgon : IntegrableOn g (tsupport ψ) volume :=
      hg.integrableOn_compact_subset hψsub hK
    have hon : IntegrableOn (fun u => ψ u • g u) (tsupport ψ) volume :=
      hgon.continuousOn_smul hψc.continuousOn hK
    have hsupp3 : Function.support (fun u => ψ u • g u) ⊆ tsupport ψ := by
      intro u hu
      apply subset_tsupport ψ
      simp only [Function.mem_support] at hu ⊢
      intro h0
      apply hu
      simp [h0]
    exact (MeasureTheory.integrableOn_iff_integrable_of_support_subset hsupp3).mp hon
  have hF_int : Integrable F volume := by
    have htsupp : tsupport (χ : ℂ → ℝ) ⊆ V := by
      rw [χ.tsupport_eq, hrOut]; exact hcbV
    simpa [hFdef, Complex.real_smul] using
      hint_compact χ.continuous χ.hasCompactSupport htsupp hf
  have hFloc : LocallyIntegrable F volume := hF_int.locallyIntegrable
  have hF_memLp1 : MemLp F 1 volume := memLp_one_iff_integrable.mpr hF_int
  -- Mollifier sequence with `rOut ≤ r` and `rOut → 0`.
  set L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hLdef
  set φB : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    { rIn := r / (n + 2), rOut := 2 * r / (n + 2),
      rIn_pos := by positivity,
      rIn_lt_rOut := by
        rw [div_lt_div_iff_of_pos_right (by positivity)]; linarith } with hφBdef
  have hφrout : Filter.Tendsto (fun n => (φB n).rOut) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun n : ℕ => 2 * r / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.div_atTop tendsto_const_nhds
      exact Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [hφBdef] using h
  have hφle : ∀ n, (φB n).rOut ≤ r := by
    intro n
    simp only [hφBdef]
    rw [div_le_iff₀ (by positivity)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  set ρ : ℕ → ℂ → ℝ := fun n => (φB n).normed MeasureTheory.volume with hρdef
  set fn : ℕ → ℂ → ℂ := fun n =>
    MeasureTheory.convolution (ρ n) F L MeasureTheory.volume with hfndef
  have hρsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ n) := fun n =>
    (φB n).contDiff_normed (n := ⊤)
  have hρsupp : ∀ n, HasCompactSupport (ρ n) := fun n => (φB n).hasCompactSupport_normed
  have hρ_one : ∀ n, ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) (ρ n) := fun n =>
    (hρsm n).of_le (by exact_mod_cast le_top)
  have hρ_diff : ∀ n, Differentiable ℝ (ρ n) := fun n =>
    (hρ_one n).differentiable (by exact_mod_cast (one_ne_zero : (1 : ℕ∞) ≠ 0))
  have hdρsupp : ∀ n, HasCompactSupport (fderiv ℝ (ρ n)) := fun n => (hρsupp n).fderiv ℝ
  have hdρcont : ∀ n, Continuous (fderiv ℝ (ρ n)) := fun n =>
    (hρ_one n).continuous_fderiv (by exact_mod_cast (one_ne_zero : (1 : ℕ∞) ≠ 0))
  have hstep : ∀ (n : ℕ) (z v : ℂ), (fderiv ℝ (fn n) z) v
      = ∫ u, ((fderiv ℝ (ρ n) (z - u)) v) • F u := by
    intro n z v
    have hderiv : HasFDerivAt (fn n)
        (MeasureTheory.convolution (fderiv ℝ (ρ n)) F (L.precompL ℂ)
          MeasureTheory.volume z) z :=
      HasCompactSupport.hasFDerivAt_convolution_left L (hρsupp n) (hρ_one n) hFloc z
    rw [hderiv.fderiv]
    have hconvex : MeasureTheory.ConvolutionExistsAt (fderiv ℝ (ρ n)) F z (L.precompL ℂ)
        MeasureTheory.volume :=
      ((hdρsupp n).convolutionExists_left (L.precompL ℂ) (hdρcont n) hFloc) z
    rw [MeasureTheory.convolution_def, ContinuousLinearMap.integral_apply hconvex.integrable]
    simp only [ContinuousLinearMap.precompL_apply, hLdef, ContinuousLinearMap.lsmul_apply]
    have hself := MeasureTheory.integral_sub_left_eq_self
      (fun t => ((fderiv ℝ (ρ n) t) v) • F (z - t)) MeasureTheory.volume z
    simp only [sub_sub_cancel] at hself
    exact hself.symm
  have hcball : ∀ z ∈ B, ∀ n : ℕ,
      Metric.closedBall z ((φB n).rOut) ⊆ Metric.ball z₀ (5 * r) := by
    intro z hz n u hu
    rw [hBdef, Metric.mem_ball] at hz
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hu
    have h1 : dist u z ≤ r := hu.trans (hφle n)
    calc dist u z₀ ≤ dist u z + dist z z₀ := dist_triangle _ _ _
      _ < 5 * r := by linarith
  -- Directional derivatives and Cauchy-Riemann for `fn n` on `B`.
  have hkey_and_bound : ∀ (n : ℕ), ∀ z ∈ B,
      dzbar (fn n) z = 0 ∧ ‖(fderiv ℝ (fn n) z) 1‖ ≤ M := by
    intro n z hz
    set φt : ℂ → ℝ := fun u => ρ n (z - u) with hφtdef
    have hφt_smooth : ContDiff ℝ ∞ φt := (hρsm n).comp (contDiff_const.sub contDiff_id)
    have hφt_supp : HasCompactSupport φt :=
      (hρsupp n).comp_homeomorph (Homeomorph.subLeft z)
    have hφt_tsub : tsupport φt ⊆ Metric.closedBall z ((φB n).rOut) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro u hu
      rw [Function.mem_support] at hu
      have h2 : z - u ∈ Function.support (ρ n) := Function.mem_support.mpr hu
      simp only [hρdef] at h2
      rw [(φB n).support_normed_eq] at h2
      rw [Metric.mem_ball, dist_zero_right] at h2
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      exact h2.le
    have hφt_tsuppV : tsupport φt ⊆ V :=
      hφt_tsub.trans ((hcball z hz n).trans hball5V)
    have hφt_fderiv : ∀ (u v : ℂ), (fderiv ℝ φt u) v = -((fderiv ℝ (ρ n) (z - u)) v) := by
      intro u v
      have hsub : HasFDerivAt (fun w : ℂ => z - w) (-ContinuousLinearMap.id ℝ ℂ) u := by
        simpa using (hasFDerivAt_id u).const_sub z
      have hcomp : HasFDerivAt φt
          ((fderiv ℝ (ρ n) (z - u)).comp (-ContinuousLinearMap.id ℝ ℂ)) u :=
        (hρ_diff n (z - u)).hasFDerivAt.comp u hsub
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, map_neg]
    have hswap : ∀ (v u : ℂ),
        ((fderiv ℝ (ρ n) (z - u)) v) • F u = ((fderiv ℝ (ρ n) (z - u)) v) • f u := by
      intro v u
      by_cases hu : u ∈ Metric.closedBall z ((φB n).rOut)
      · rw [hFf u (hcball z hz n hu)]
      · have h1 : z - u ∉ tsupport (ρ n) := by
          simp only [hρdef]
          rw [(φB n).tsupport_normed_eq]
          intro hmem
          apply hu
          rw [Metric.mem_closedBall] at hmem ⊢
          rw [dist_zero_right] at hmem
          rw [dist_comm, dist_eq_norm]
          exact hmem
        have h2 : fderiv ℝ (ρ n) (z - u) = 0 := by
          by_contra h
          exact h1 (support_fderiv_subset ℝ (Function.mem_support.mpr h))
        rw [h2]
        simp
    have hdir : ∀ (v : ℂ) (gv : ℂ → ℂ), HasWeakDirDeriv v gv f V →
        (fderiv ℝ (fn n) z) v = ∫ u, φt u • gv u := by
      intro v gv hw
      have e1 : ∫ u, ((fderiv ℝ (ρ n) (z - u)) v) • F u
          = ∫ u, ((fderiv ℝ (ρ n) (z - u)) v) • f u :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (hswap v))
      have e2 : ∫ u, ((fderiv ℝ (ρ n) (z - u)) v) • f u
          = - ∫ u, ((fderiv ℝ φt u) v) • f u := by
        rw [← MeasureTheory.integral_neg]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
        change ((fderiv ℝ (ρ n) (z - u)) v) • f u = -(((fderiv ℝ φt u) v) • f u)
        rw [hφt_fderiv u v, Complex.real_smul, Complex.real_smul]
        push_cast
        ring
      have e3 := hw φt hφt_smooth hφt_supp hφt_tsuppV
      rw [hstep n z v, e1, e2, e3, neg_neg]
    obtain ⟨hwx, hwy⟩ := hgrad
    have hdx := hdir 1 gx hwx
    have hdy := hdir Complex.I gy hwy
    have hint : ∀ {g : ℂ → ℂ}, LocallyIntegrableOn g V →
        Integrable (fun u => φt u • g u) volume :=
      fun hg => hint_compact hφt_smooth.continuous hφt_supp hφt_tsuppV hg
    have hIx : Integrable (fun u => φt u • gx u) volume := hint hgx
    have hIy : Integrable (fun u => φt u • gy u) volume := hint hgy
    have hIy' : Integrable (fun u => Complex.I * (φt u • gy u)) volume := hIy.const_mul _
    have hIint : Complex.I * ∫ u, φt u • gy u = ∫ u, Complex.I * (φt u • gy u) :=
      (MeasureTheory.integral_const_mul Complex.I (fun u => φt u • gy u)).symm
    have hzero : ∫ u, (φt u • gx u + Complex.I * (φt u • gy u)) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [hcomb] with u hu
      by_cases huT : u ∈ tsupport φt
      · have h5 := hu (hφt_tsuppV huT)
        change φt u • gx u + Complex.I * (φt u • gy u) = 0
        rw [Complex.real_smul, Complex.real_smul]
        calc ((φt u : ℝ) : ℂ) * gx u + Complex.I * (((φt u : ℝ) : ℂ) * gy u)
            = ((φt u : ℝ) : ℂ) * (gx u + Complex.I * gy u) := by ring
          _ = 0 := by rw [h5, mul_zero]
      · have h6 : φt u = 0 := image_eq_zero_of_notMem_tsupport huT
        change φt u • gx u + Complex.I * (φt u • gy u) = 0
        rw [h6]
        simp
    have hEq2 : (∫ u, φt u • gx u) + Complex.I * ∫ u, φt u • gy u = 0 := by
      rw [hIint, ← MeasureTheory.integral_add hIx hIy']
      exact hzero
    refine ⟨by rw [dzbar, hdx, hdy, hEq2, mul_zero], ?_⟩
    rw [hdx]
    have hφt_nn : ∀ u, 0 ≤ φt u := fun u => (φB n).nonneg_normed (z - u)
    have hφt_int : Integrable φt volume :=
      hφt_smooth.continuous.integrable_of_hasCompactSupport hφt_supp
    have hφt_mass : ∫ u, φt u ∂volume = 1 := by
      have hself := MeasureTheory.integral_sub_left_eq_self (ρ n) volume z
      simpa [hφtdef, hρdef, (φB n).integral_normed] using hself
    calc ‖∫ u, φt u • gx u‖
        ≤ ∫ u, ‖φt u • gx u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, φt u * M := by
          refine integral_mono_ae hIx.norm (hφt_int.mul_const M) ?_
          filter_upwards [hbound] with u hu
          rw [norm_smul, Real.norm_of_nonneg (hφt_nn u)]
          by_cases huT : u ∈ tsupport φt
          · exact mul_le_mul_of_nonneg_left (hu (hφt_tsuppV huT)) (hφt_nn u)
          · rw [image_eq_zero_of_notMem_tsupport huT, zero_mul, zero_mul]
      _ = (∫ u, φt u) * M := integral_mul_const M φt
      _ = M := by rw [hφt_mass, one_mul]
  -- Each `fn n` is holomorphic and `M`-Lipschitz on `B`.
  have hfn_smooth : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fn n) := fun n =>
    (hρsupp n).contDiff_convolution_left L (hρsm n) hFloc
  have hfn_holo : ∀ n, DifferentiableOn ℂ (fn n) B := by
    intro n
    refine (differentiableOn_iff_dzbar_eq_zero Metric.isOpen_ball ?_).mpr
      (fun z hz => (hkey_and_bound n z hz).1)
    exact fun z _ =>
      (((hfn_smooth n).differentiable (by simp)).differentiableAt).differentiableWithinAt
  have hfn_deriv_le : ∀ n, ∀ z ∈ B, ‖deriv (fn n) z‖ ≤ M := by
    intro n z hz
    have hd := (hfn_holo n z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    obtain ⟨hr, hCR⟩ := differentiableAt_complex_iff_differentiableAt_real.mp hd
    rw [complexOfReal_deriv hr hCR]
    exact (hkey_and_bound n z hz).2
  have hfn_lip : ∀ n, ∀ x ∈ B, ∀ y ∈ B, dist (fn n x) (fn n y) ≤ M * dist x y := by
    intro n x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hfn_holo n z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      (fun z hz => hfn_deriv_le n z hz)
      (convex_ball z₀ (4 * r)) hy hx
  -- `fn n → F` in `L¹(ℂ)`, hence a subsequence converges a.e. to `F` (which equals `f` on `B`).
  have hL1 : Filter.Tendsto (fun n => eLpNorm (fn n - F) 1 volume) Filter.atTop (nhds 0) :=
    EllipticPdes.Embedding.tendsto_eLpNorm_normed_convolution_sub
      le_rfl ENNReal.one_ne_top hF_memLp1 hφrout
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1).exists_seq_tendsto_ae
  have h_ae_B : ∀ᵐ z ∂volume, z ∈ B →
      Filter.Tendsto (fun k => fn (φ k) z) Filter.atTop (nhds (f z)) := by
    filter_upwards [hφ_ae] with z hz hzB
    rw [← hFf z (hB_sub5 hzB)]
    exact hz
  -- Since each `fn (φ k)` is `M`-Lipschitz on `B` and converges on a dense subset of `B`,
  -- `fn (φ k) w` is Cauchy for every `w ∈ B`, so it converges pointwise everywhere on `B`.
  have h_dense := dense_of_ae_ball Metric.isOpen_ball h_ae_B
  have h_ptwise : ∀ w ∈ B, ∃ L_w : ℂ,
      Filter.Tendsto (fun k => fn (φ k) w) Filter.atTop (nhds L_w) := by
    intro w hw
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set δ := ε / (3 * (M + 1))
    have hδ0 : 0 < δ := by positivity
    obtain ⟨z, hzB, hz_conv, hzw⟩ := h_dense w hw δ hδ0
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz_conv.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun j hj k hk => ?_⟩
    have h1 : dist (fn (φ j) w) (fn (φ j) z) ≤ M * dist w z := hfn_lip (φ j) w hw z hzB
    have h2 : dist (fn (φ k) z) (fn (φ k) w) ≤ M * dist z w := hfn_lip (φ k) z hzB w hw
    have h3 : dist (fn (φ j) z) (fn (φ k) z) < ε / 3 := hN j hj k hk
    have hMδ : M * dist z w < ε / 3 := by
      calc M * dist z w ≤ (M + 1) * dist z w := by
            nlinarith [dist_nonneg (x := z) (y := w)]
        _ < (M + 1) * δ := mul_lt_mul_of_pos_left hzw (by positivity)
        _ = ε / 3 := by dsimp [δ]; field_simp
    have hMδ' : M * dist w z < ε / 3 := by rwa [dist_comm]
    calc dist (fn (φ j) w) (fn (φ k) w)
        ≤ dist (fn (φ j) w) (fn (φ j) z) + dist (fn (φ j) z) (fn (φ k) z) +
            dist (fn (φ k) z) (fn (φ k) w) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- Define `f_star` on `ℂ` as the pointwise limit of `fn (φ k)` on `B` (and `f` outside `B`).
  set f_star : ℂ → ℂ := fun w =>
    if hw : w ∈ B then (h_ptwise w hw).choose else f w with hf_star_def
  have hf_star_tendsto : ∀ w ∈ B,
      Filter.Tendsto (fun k => fn (φ k) w) Filter.atTop (nhds (f_star w)) := by
    intro w hw
    have h_eq : f_star w = (h_ptwise w hw).choose := dite_eq_left_of_eq_true (eq_true hw)
    rw [h_eq]
    exact (h_ptwise w hw).choose_spec
  have hf_star_lip : ∀ x ∈ B, ∀ y ∈ B, dist (f_star x) (f_star y) ≤ M * dist x y := by
    intro x hx y hy
    exact le_of_tendsto
      (Filter.Tendsto.dist (hf_star_tendsto x hx) (hf_star_tendsto y hy))
      (Filter.Eventually.of_forall (fun k => hfn_lip (φ k) x hx y hy))
  have hf_star_cont : ContinuousOn f_star B := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (M + 1), by positivity, fun y hy hxy => ?_⟩
    calc dist (f_star y) (f_star x) ≤ M * dist y x := hf_star_lip y hy x hx
      _ ≤ (M + 1) * dist y x := by nlinarith [dist_nonneg (x := y) (y := x)]
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hf_star_ae : ∀ᵐ z ∂volume, z ∈ B → f_star z = f z := by
    filter_upwards [h_ae_B] with z hz hzB
    exact tendsto_nhds_unique (hf_star_tendsto z hzB) (hz hzB)
  have hgrad_star : HasWeakGradient gx gy f_star B :=
    (hgrad.mono hB_subV).congr_ae
      (by filter_upwards [hf_star_ae] with z hz hzB using (hz hzB).symm)
      (Filter.Eventually.of_forall (fun _ _ => rfl))
      (Filter.Eventually.of_forall (fun _ _ => rfl))
  have hcomb_B : ∀ᵐ z ∂volume, z ∈ B → gx z + Complex.I * gy z = 0 := by
    filter_upwards [hcomb] with z hz hzB using hz (hB_subV hzB)
  have hf_star_holo : DifferentiableOn ℂ f_star B :=
    weyl_lemma_on Metric.isOpen_ball hf_star_cont hgrad_star
      (hgx.mono_set hB_subV) (hgy.mono_set hB_subV) hcomb_B
  have hf_star_deriv : ∀ᵐ z ∂volume, z ∈ B → deriv f_star z = gx z :=
    deriv_ae_eq_weak_x Metric.isOpen_ball hf_star_holo hgrad_star.1 (hgx.mono_set hB_subV)
  exact ⟨f_star, hf_star_holo, hf_star_ae, hf_star_deriv⟩

/-- **Local constant-modulus rigidity on a ball without assuming continuity of `f`.**
If `f` satisfies the hypotheses of `exists_holomorphic_ae_eq_of_weak_cauchyRiemann_ball` on
`V ⊆ ℂ`, and `Φ : ℂ → ℂ` is holomorphic on `B = Metric.ball z₀ (4 * r)` such that
`‖Φ z * gx z‖ = 1` for a.e. `z ∈ B`, then there exists `c : ℂ` with `‖c‖ = 1` such that
`Φ z * gx z = c` for a.e. `z ∈ B`. -/
theorem ae_const_of_weak_cauchyRiemann_ball
    {V : Set ℂ} {f gx gy Φ : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ}
    (hV : IsOpen V) (hr0 : 0 < r) (hM0 : 0 ≤ M)
    (hcbV : Metric.closedBall z₀ (6 * r) ⊆ V)
    (hf : LocallyIntegrableOn f V)
    (hgrad : HasWeakGradient gx gy f V)
    (hgx : LocallyIntegrableOn gx V)
    (hgy : LocallyIntegrableOn gy V)
    (hcomb : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ V → gx z + Complex.I * gy z = 0)
    (hbound : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ V → ‖gx z‖ ≤ M)
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball z₀ (4 * r)))
    (hunit : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Metric.ball z₀ (4 * r) → ‖Φ z * gx z‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Metric.ball z₀ (4 * r) → Φ z * gx z = c := by
  set B := Metric.ball z₀ (4 * r)
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conn : IsPreconnected B := (convex_ball z₀ (4 * r)).isPreconnected
  have hz₀B : z₀ ∈ B := Metric.mem_ball_self (by positivity)
  obtain ⟨f_star, hf_star_holo, _, hf_star_deriv⟩ :=
    exists_holomorphic_ae_eq_of_weak_cauchyRiemann_ball
      hV hr0 hM0 hcbV hf hgrad hgx hgy hcomb hbound
  set H : ℂ → ℂ := fun z => Φ z * deriv f_star z
  have hH_holo : DifferentiableOn ℂ H B := hΦ.mul (hf_star_holo.deriv hB_open)
  have hH_ae : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ B → H z = Φ z * gx z := by
    filter_upwards [hf_star_deriv] with z hz hzB
    dsimp [H]
    rw [hz hzB]
  have hH_norm_ae : ∀ᵐ z ∂volume.restrict B, ‖H z‖ = 1 := by
    rw [ae_restrict_iff' hB_open.measurableSet]
    filter_upwards [hH_ae, hunit] with z hz hu hzB
    rw [hz hzB, hu hzB]
  have hH_norm_pt : ∀ z ∈ B, ‖H z‖ = 1 :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hH_norm_ae hB_open
      hH_holo.continuousOn.norm continuousOn_const
  have hH_const : B.EqOn H (fun _ => H z₀) := by
    apply Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hB_conn hB_open hH_holo hz₀B
    intro z hz
    change ‖H z‖ ≤ ‖H z₀‖
    rw [hH_norm_pt z hz, hH_norm_pt z₀ hz₀B]
  refine ⟨H z₀, hH_norm_pt z₀ hz₀B, ?_⟩
  filter_upwards [hH_ae] with z hz hzB
  rw [← hz hzB, hH_const hzB]

end GClosure.Analysis.Rigidity
