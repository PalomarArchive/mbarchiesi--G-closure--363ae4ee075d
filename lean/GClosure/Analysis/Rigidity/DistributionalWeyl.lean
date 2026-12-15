module

/-
The convolution argument adapts WeylLocal.lean, which was extracted from
Will (Ziang) Li's RiemannDynamics and is licensed under Apache 2.0.
-/
public import GClosure.Analysis.Rigidity.Wirtinger
public import GClosure.Analysis.Compactness.EllipticPdes.Embedding.Convolution
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-!
# Weyl's lemma for the distributional Cauchy–Riemann equation

The zero extension of an `L²` function can be mollified on the whole plane.
The distributional equation makes the mollifications holomorphic in the
interior. The area mean-value formula bounds their difference on a small
disk by its `L¹` norm on a larger disk, giving local uniform convergence.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal Topology

namespace GClosure.Analysis.Rigidity

private theorem integral_circleMap_Ioo {g : ℂ → ℂ} {c : ℂ} {s : ℝ} (hs : 0 < s)
    (hg : DiffContOnCl ℂ g (ball c s)) :
    (∫ θ in Ioo (-Real.pi) Real.pi, g (circleMap c s θ)) = (2 * Real.pi) • g c := by
  have hmean : Real.circleAverage g c s = g c :=
    DiffContOnCl.circleAverage (by rwa [abs_of_pos hs])
  have hshift := Real.circleAverage_eq_integral_add (f := g) (c := c) (R := s) (-Real.pi)
  rw [intervalIntegral.integral_comp_add_right (fun θ ↦ g (circleMap c s θ)),
    zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    at hshift
  rw [← hmean, hshift, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

private theorem integral_disk_of_holomorphic {g : ℂ → ℂ} (hc : Continuous g)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball c r)) :
    (∫ z in ball c r, g z) = (Real.pi * r ^ 2) • g c := by
  let F : ℂ → ℂ := fun z ↦ g (c + z)
  let A : Set (ℝ × ℝ) := {p | p.1 < r}
  let H : ℝ × ℝ → ℂ := fun p ↦ p.1 • g (circleMap c p.1 p.2)
  have htranslate : (∫ z in ball c r, g z) = ∫ z in ball (0 : ℂ) r, F z := by
    rw [← integral_indicator isOpen_ball.measurableSet,
      ← integral_indicator isOpen_ball.measurableSet]
    rw [← integral_add_left_eq_self c (f := (ball c r).indicator g)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change (ball c r).indicator g (c + z) = (ball (0 : ℂ) r).indicator F z
    have hz : c + z ∈ ball c r ↔ z ∈ ball (0 : ℂ) r := by
      simp [mem_ball, dist_eq_norm]
    by_cases h : z ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem (hz.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (fun hz' ↦ h (hz.mp hz')), indicator_of_notMem h]
  have hA : MeasurableSet A := measurableSet_lt measurable_fst measurable_const
  have hrect : Complex.polarCoord.target ∩ A = Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [Complex.polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo,
      A, mem_ofPred_eq]
    tauto
  have hpolar : (∫ z in ball (0 : ℂ) r, F z)
      = ∫ p in Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi, H p := by
    rw [← integral_indicator isOpen_ball.measurableSet,
      ← Complex.integral_comp_polarCoord_symm]
    rw [← hrect, ← setIntegral_indicator hA]
    refine setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p hp ↦ ?_
    have hp0 : 0 < p.1 := hp.1
    have hpBall : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r ↔ p ∈ A := by
      simp [mem_ball, A, abs_of_pos hp0]
    by_cases h : p ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (hpBall.mpr h)]
      simp [F, H, circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun hp' ↦ h (hpBall.mp hp')), smul_zero]
  have hH : Continuous H := by unfold H circleMap; fun_prop
  have hHint : IntegrableOn H (Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi) volume :=
    (hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [htranslate, hpolar, Measure.volume_eq_prod, setIntegral_prod H hHint]
  calc
    (∫ s in Ioo 0 r, ∫ θ in Ioo (-Real.pi) Real.pi, H (s, θ))
        = ∫ s in Ioo 0 r, s • ((2 * Real.pi) • g c) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hsmall : closedBall c s ⊆ ball c r := fun z hz ↦
            (mem_closedBall.mp hz).trans_lt hs.2
          change (∫ θ in Ioo (-Real.pi) Real.pi, s • g (circleMap c s θ)) = _
          rw [integral_smul, integral_circleMap_Ioo hs.1 (hg.diffContOnCl_ball hsmall)]
    _ = (Real.pi * r ^ 2) • g c := by
      rw [integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.le, integral_id, smul_smul]
      congr 1
      ring

private def ZeroWeakDbarOn (f : ℂ → ℂ) (V : Set ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    (∫ z, (((fderiv ℝ φ z) 1 : ℂ) + Complex.I * ((fderiv ℝ φ z) Complex.I : ℂ)) * f z) = 0

private theorem ZeroWeakDbarOn.indicator {f : ℂ → ℂ} {V : Set ℂ}
    (h : ZeroWeakDbarOn f V) : ZeroWeakDbarOn (V.indicator f) V := by
  classical
  intro φ hφ hφk hφV
  rw [← h φ hφ hφk hφV]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ V
  · simp [indicator_of_mem hz]
  · have hφd : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ (fun hz' ↦ hz (hφV hz'))
    simp [hφd]

private theorem differentiableOn_mollification {F : ℂ → ℂ} {U V : Set ℂ}
    (hF : LocallyIntegrable F volume) (hweak : ZeroWeakDbarOn F V) (hU : IsOpen U)
    (b : ContDiffBump (0 : ℂ)) (hb : ∀ z ∈ U, closedBall z b.rOut ⊆ V) :
    DifferentiableOn ℂ (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) U := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  let ρ := b.normed volume
  have hρ : ContDiff ℝ ∞ ρ := b.contDiff_normed (n := ⊤)
  have hρone : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have hρk : HasCompactSupport ρ := b.hasCompactSupport_normed
  refine (differentiableOn_iff_dzbar_eq_zero hU
    ((EllipticPdes.contDiff_normed_convolution b hF).differentiable (by simp)).differentiableOn).2
    (fun z hz ↦ ?_)
  let ψ : ℂ → ℝ := fun u ↦ ρ (z - u)
  have hψ : ContDiff ℝ ∞ ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hψk : HasCompactSupport ψ := hρk.comp_homeomorph (Homeomorph.subLeft z)
  have hψts : tsupport ψ ⊆ closedBall z b.rOut := by
    refine closure_minimal ?_ isClosed_closedBall
    intro u hu
    have hbu : z - u ∈ Function.support (b.normed volume) := hu
    rw [b.support_normed_eq, mem_ball, dist_zero_right] at hbu
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hbu.le
  have hψd (u v : ℂ) : fderiv ℝ ψ u v = -(fderiv ℝ ρ (z - u) v) := by
    have hsub : HasFDerivAt (fun w : ℂ ↦ z - w) (-ContinuousLinearMap.id ℝ ℂ) u := by
      simpa using (hasFDerivAt_id u).const_sub z
    have hρd :
        HasFDerivAt ψ ((fderiv ℝ ρ (z - u)).comp (-ContinuousLinearMap.id ℝ ℂ)) u :=
      (hρone.differentiable (by simp) (z - u)).hasFDerivAt.comp u hsub
    rw [hρd.fderiv]
    simp
  have hderiv : HasFDerivAt (ρ ⋆[L, volume] F)
      ((F ⋆[L.flip.precompR ℂ, volume] fderiv ℝ ρ) z) z := by
    rw [← convolution_flip]
    exact hρk.hasFDerivAt_convolution_right L.flip hF hρone z
  have hex : ConvolutionExistsAt F (fderiv ℝ ρ) z (L.flip.precompR ℂ) volume :=
    (hρk.fderiv ℝ).convolutionExists_right _ hF (hρone.continuous_fderiv (by simp)) z
  let D : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) +
      (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.apply ℝ ℂ Complex.I)
  change (1 / 2 : ℂ) * D (fderiv ℝ (ρ ⋆[L, volume] F) z) = 0
  rw [hderiv.fderiv, convolution_def, ← D.integral_comp_comm hex.integrable]
  suffices (∫ u, D ((L.flip.precompR ℂ) (F u) (fderiv ℝ ρ (z - u)))) = 0 by rw [this, mul_zero]
  rw [← neg_zero, ← hweak ψ hψ hψk (hψts.trans (hb z hz)), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  change (fderiv ℝ ρ (z - u) 1) • F u + Complex.I * ((fderiv ℝ ρ (z - u) Complex.I) • F u)
    = -((((fderiv ℝ ψ u) 1 : ℂ) + Complex.I * ((fderiv ℝ ψ u) Complex.I : ℂ)) * F u)
  simp only [hψd, Complex.real_smul, Complex.ofReal_neg]
  ring

private theorem tendsto_integral_disk_norm_sub {F : ℂ → ℂ} {a : ℕ → ℂ → ℂ}
    (hF : AEStronglyMeasurable F volume) (ha : ∀ n, Continuous (a n))
    (hL : Tendsto (fun n ↦ eLpNorm (a n - F) 2 volume) atTop (𝓝 0))
    (c : ℂ) (r : ℝ) :
    Tendsto (fun n ↦ ∫ z in ball c r, ‖a n z - F z‖) atTop (𝓝 0) := by
  let μ := volume.restrict (ball c r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨A, hA⟩ := EllipticPdes.Embedding.exists_const_eLpNorm_le_of_le
    (μ := μ) (E := ℂ) (p := 1) (q := 2) one_ne_zero (by norm_num)
  have hm (n : ℕ) : AEStronglyMeasurable (a n - F) μ :=
    ((ha n).aestronglyMeasurable.sub hF).restrict
  have hloc : Tendsto (fun n ↦ eLpNorm (a n - F) 1 μ) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n ↦ (A : ℝ≥0∞) * eLpNorm (a n - F) 2 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := (A : ℝ≥0∞)) hL (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ zero_le) ?_
    intro n
    exact (hA (a n - F) (hm n)).trans
      (mul_le_mul_right (eLpNorm_mono_measure (a n - F) Measure.restrict_le_self) _)
  have heq (n : ℕ) : (∫ z in ball c r, ‖a n z - F z‖) = (eLpNorm (a n - F) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm (hm n), ← integral_norm_eq_lintegral_enorm (hm n)]
    rfl
  simp only [heq]
  simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hloc

private theorem uniformCauchySeqOn_inner_disk {F : ℂ → ℂ} {a : ℕ → ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hF : LocallyIntegrable F volume) (ha : ∀ n, Continuous (a n))
    (hholo : ∀ᶠ n in atTop, DifferentiableOn ℂ (a n) (ball c (2 * r)))
    (hL : Tendsto (fun n ↦ eLpNorm (a n - F) 2 volume) atTop (𝓝 0)) :
    UniformCauchySeqOn a atTop (ball c r) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  let K := Real.pi * r ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hlim := tendsto_integral_disk_norm_sub hF.aestronglyMeasurable ha hL c (2 * r)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hholo.and (hlim.eventually (eventually_lt_nhds (show 0 < K * ε / 2 by positivity))))
  refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
  have hball : ball z r ⊆ ball c (2 * r) := by
    intro w hw
    rw [mem_ball] at hw hz ⊢
    exact (dist_triangle w z c).trans_lt (by linarith)
  have hcont : Continuous fun w ↦ a m w - a n w := (ha m).sub (ha n)
  have hh : DifferentiableOn ℂ (fun w ↦ a m w - a n w) (ball z r) :=
    (((hN m hm).1).sub (hN n hn).1).mono hball
  have hcompact := isCompact_closedBall c (2 * r)
  have hint (i : ℕ) : IntegrableOn (fun w ↦ ‖a i w - F w‖) (ball c (2 * r)) volume :=
    (((ha i).continuousOn.integrableOn_compact hcompact).mono_set ball_subset_closedBall).sub
      (hF.integrableOn_isCompact hcompact |>.mono_set ball_subset_closedBall) |>.norm
  have hdiff : IntegrableOn (fun w ↦ ‖a m w - a n w‖) (ball c (2 * r)) volume :=
    (hcont.norm.continuousOn.integrableOn_compact hcompact).mono_set ball_subset_closedBall
  apply (mul_lt_mul_iff_right₀ hK).mp
  calc
    K * dist (a m z) (a n z) = ‖K • (a m z - a n z)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hK.le, dist_eq_norm]
    _ = ‖∫ w in ball z r, (a m w - a n w)‖ :=
      congrArg norm (integral_disk_of_holomorphic hcont hr hh).symm
    _ ≤ ∫ w in ball z r, ‖a m w - a n w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w in ball c (2 * r), ‖a m w - a n w‖ :=
      setIntegral_mono_set hdiff (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall hball)
    _ ≤ ∫ w in ball c (2 * r), (‖a m w - F w‖ + ‖a n w - F w‖) := by
      refine integral_mono hdiff ((hint m).add (hint n)) fun w ↦ ?_
      simpa only [dist_eq_norm, norm_sub_rev (F w) (a n w)] using dist_triangle (a m w) (F w) (a n w)
    _ < K * ε := by
      rw [integral_add (hint m) (hint n)]
      linarith [(hN m hm).2, (hN n hn).2]

/-- An `L²` function on an open set with vanishing distributional `∂̄` has a holomorphic
representative on that open set. -/
theorem exists_holomorphic_of_weak_dbar {V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℂ}
    (hf : MemLp f 2 (volume.restrict V))
    (h : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ z, (((fderiv ℝ φ z) 1 : ℂ) + Complex.I * ((fderiv ℝ φ z) Complex.I : ℂ)) * f z) = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ f =ᵐ[volume.restrict V] g := by
  classical
  let F := V.indicator f
  have hF : MemLp F 2 volume := (memLp_indicator_iff_restrict hV.measurableSet).mpr hf
  have hFloc : LocallyIntegrable F volume := hF.locallyIntegrable (by norm_num)
  have hFweak : ZeroWeakDbarOn F V := ZeroWeakDbarOn.indicator h
  let b : ℕ → ContDiffBump (0 : ℂ) := EllipticPdes.mollifier zero_lt_one
  let a : ℕ → ℂ → ℂ := fun n ↦ (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have ha (n : ℕ) : Continuous (a n) :=
    (EllipticPdes.contDiff_normed_convolution (b n) hFloc).continuous
  have hb : Tendsto (fun n ↦ (b n).rOut) atTop (𝓝 0) :=
    EllipticPdes.tendsto_rOut_mollifier zero_lt_one
  have hL : Tendsto (fun n ↦ eLpNorm (a n - F) 2 volume) atTop (𝓝 0) :=
    EllipticPdes.Embedding.tendsto_eLpNorm_normed_convolution_sub (by norm_num) (by simp) hF hb
  have hlocal (c : ℂ) (hc : c ∈ V) :
      ∃ r > 0, ball c r ⊆ V ∧
        UniformCauchySeqOn a atTop (ball c r) ∧
          ∀ᶠ n in atTop, DifferentiableOn ℂ (a n) (ball c r) := by
    obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV c hc
    let r := R / 3
    have hr : 0 < r := by dsimp [r]; positivity
    have hsmall : ball c r ⊆ ball c (2 * r) := ball_subset_ball (by linarith)
    have hRr : 3 * r = R := by dsimp [r]; ring
    have hbig : ∀ᶠ n in atTop, DifferentiableOn ℂ (a n) (ball c (2 * r)) := by
      filter_upwards [hb.eventually (eventually_lt_nhds hr)] with n hn
      refine differentiableOn_mollification hFloc hFweak isOpen_ball (b n) fun z hz w hw ↦ ?_
      apply hRV
      rw [mem_closedBall] at hw
      rw [mem_ball] at hz ⊢
      exact (dist_triangle w z c).trans_lt (by linarith)
    exact ⟨r, hr, (ball_subset_ball (by linarith)).trans hRV,
      uniformCauchySeqOn_inner_disk hr hFloc ha hbig hL, hbig.mono fun _ hn ↦ hn.mono hsmall⟩
  have hpoint (c : ℂ) (hc : c ∈ V) : ∃ w, Tendsto (fun n ↦ a n c) atTop (𝓝 w) := by
    obtain ⟨r, hr, _, hC, _⟩ := hlocal c hc
    exact cauchySeq_tendsto_of_complete (hC.cauchySeq (mem_ball_self hr))
  let g (c : ℂ) : ℂ := if hc : c ∈ V then (hpoint c hc).choose else 0
  have hg (c : ℂ) (hc : c ∈ V) : Tendsto (fun n ↦ a n c) atTop (𝓝 (g c)) := by
    simpa [g, hc] using (hpoint c hc).choose_spec
  refine ⟨g, ?_, ?_⟩
  · intro c hc
    obtain ⟨r, hr, hsub, hC, hholo⟩ := hlocal c hc
    have huni := hC.tendstoUniformlyOn_of_tendsto fun z hz ↦ hg z (hsub hz)
    have hd := huni.tendstoLocallyUniformlyOn.differentiableOn hholo isOpen_ball
    exact ((hd c (mem_ball_self hr)).differentiableAt (ball_mem_nhds c hr)).differentiableWithinAt
  · obtain ⟨ns, hns, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL).exists_seq_tendsto_ae
    change ∀ᵐ c ∂volume.restrict V, f c = g c
    rw [ae_restrict_iff' hV.measurableSet]
    filter_upwards [hns_ae] with c hcn hc
    rw [← indicator_of_mem hc (f := f)]
    exact tendsto_nhds_unique hcn ((hg c hc).comp hns.tendsto_atTop)

end GClosure.Analysis.Rigidity
