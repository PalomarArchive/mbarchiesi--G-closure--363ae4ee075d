module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# Local estimate for a holomorphic map with modulus close to one

The Cauchy formula identifies the first moment on a disk with the derivative
at its center. When the modulus error is small, the map is uniformly bounded
away from zero on a smaller disk. The conjugate of its reciprocal contributes
zero to the first moment, so the modulus error controls the moment there.
-/

open Complex MeasureTheory Metric Real Set
open scoped ComplexConjugate Interval

namespace GClosure.Analysis.Rigidity

private theorem integral_ball_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℂ → E} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall z r)) :
    (∫ w in ball z r, f w) = (2 * π) • ∫ s in 0..r, s • circleAverage f z s := by
  let K : ℝ × ℝ → E := fun p => p.1 • f (circleMap z p.1 p.2)
  have hcircle (p : ℝ × ℝ) :
      z + Complex.polarCoord.symm p = circleMap z p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  have hshift :
      (∫ w in ball z r, f w) = ∫ w, (ball z r).indicator f (z + w) := by
    rw [integral_add_left_eq_self, integral_indicator isOpen_ball.measurableSet]
  have hcongr : EqOn
      (fun p => p.1 • (ball z r).indicator f (z + Complex.polarCoord.symm p))
      ((Iio r ×ˢ (univ : Set ℝ)).indicator K) Complex.polarCoord.target := by
    intro p hp
    have hp₁ : 0 < p.1 := by rw [Complex.polarCoord_target] at hp; exact hp.1
    have hmem : z + Complex.polarCoord.symm p ∈ ball z r ↔ p.1 < r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
        abs_of_pos hp₁]
    change p.1 • (ball z r).indicator f (z + Complex.polarCoord.symm p) =
      (Iio r ×ˢ (univ : Set ℝ)).indicator K p
    by_cases h : p.1 < r
    · have hp' : p ∈ Iio r ×ˢ (univ : Set ℝ) := ⟨h, mem_univ _⟩
      rw [indicator_of_mem (hmem.mpr h), hcircle, indicator_of_mem hp']
    · have hp' : p ∉ Iio r ×ˢ (univ : Set ℝ) := fun hm => h hm.1
      rw [indicator_of_notMem (fun hm => h (hmem.mp hm)), indicator_of_notMem hp', smul_zero]
  have hset : Ioi (0 : ℝ) ×ˢ Ioo (-π) π ∩ Iio r ×ˢ (univ : Set ℝ) =
      Ioo 0 r ×ˢ Ioo (-π) π := by
    ext p
    simp [and_assoc, and_left_comm, and_comm]
  have hKcont : ContinuousOn K (Icc 0 r ×ˢ Icc (-π) π) := by
    refine continuous_fst.continuousOn.smul (hf.comp circleMap.continuous.continuousOn ?_)
    intro p hp
    change circleMap z p.1 p.2 ∈ closedBall z r
    rw [← hcircle, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1]
    exact hp.1.2
  have hKint : IntegrableOn K (Ioo 0 r ×ˢ Ioo (-π) π) volume :=
    (hKcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hKint
  have hang (s : ℝ) :
      (∫ t in Ioo (-π) π, K (s, t)) = (2 * π) • (s • circleAverage f z s) := by
    have hperiod : Function.Periodic (fun t ↦ K (s, t)) (2 * π) :=
      fun t => by simp only [K, periodic_circleMap z s t]
    have heq : (∫ t in -π..π, K (s, t)) = ∫ t in 0..2 * π, K (s, t) := by
      have hπ : -π + 2 * π = π := by ring
      simpa only [hπ, zero_add] using hperiod.intervalIntegral_add_eq (-π) 0
    have hπ : -π ≤ π := by linarith [Real.pi_pos]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hπ, heq,
      circleAverage_def]
    simp only [K, intervalIntegral.integral_smul, smul_smul]
    congr 1
    field_simp [Real.pi_ne_zero]
  calc
    (∫ w in ball z r, f w) =
        ∫ p in Complex.polarCoord.target,
          p.1 • (ball z r).indicator f (z + Complex.polarCoord.symm p) := by
      rw [hshift]
      exact (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in Complex.polarCoord.target, (Iio r ×ˢ (univ : Set ℝ)).indicator K p :=
      setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hcongr
    _ = _ := ?_
  rw [setIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ),
    Complex.polarCoord_target, hset, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod K hKint]
  simp_rw [hang]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_smul]

private theorem integral_ball_of_differentiableOn {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall z r)) :
    (∫ w in ball z r, f w) = (π * r ^ 2) • f z := by
  have hmean : (∫ s in 0..r, s • circleAverage f z s) = ∫ s in 0..r, s • f z := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.le] at hs
    have hcont : DiffContOnCl ℂ f (ball z |s|) := by
      rw [abs_of_nonneg hs.1]
      exact (hf.mono (closure_ball_subset_closedBall.trans
        (closedBall_subset_closedBall hs.2))).diffContOnCl
    change s • circleAverage f z s = s • f z
    rw [hcont.circleAverage]
  rw [integral_ball_eq_circleAverage hr hf.continuousOn, hmean,
    intervalIntegral.integral_smul_const, integral_id, smul_smul]
  congr 1
  ring

private theorem circleAverage_conj_mul_of_differentiableOn {f : ℂ → ℂ} {z : ℂ} {s : ℝ}
    (hs : 0 < s) (hf : DifferentiableOn ℂ f (closedBall z s)) :
    circleAverage (fun w => conj (w - z) * f w) z s = s ^ 2 • deriv f z := by
  rw [circleAverage_eq_circleIntegral hs.ne']
  have hcongr : EqOn
      (fun w => (w - z)⁻¹ • (conj (w - z) * f w))
      (fun w => (s : ℂ) ^ 2 • ((1 / (w - z) ^ 2) • f w)) (sphere z s) := by
    intro w hw
    have hnorm : ‖w - z‖ = s := by simpa [mem_sphere, dist_eq_norm] using hw
    have hmul := Complex.mul_conj' (w - z)
    rw [hnorm] at hmul
    have hnz : w - z ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sphere hw hs.ne')
    simp only [smul_eq_mul, one_div]
    calc
      (w - z)⁻¹ * (conj (w - z) * f w) =
          ((w - z)⁻¹) ^ 2 * ((w - z) * conj (w - z)) * f w := by
        field_simp [hnz]
      _ = (s : ℂ) ^ 2 * (((w - z) ^ 2)⁻¹ * f w) := by rw [hmul, inv_pow]; ring
  rw [circleIntegral.integral_congr hs.le hcongr, circleIntegral.integral_smul,
    hf.deriv_eq_smul_circleIntegral hs, Complex.real_smul, Complex.ofReal_pow]
  simp only [smul_eq_mul]
  have hπI : (2 * ↑π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  field_simp

private theorem integral_ball_conj_mul_of_differentiableOn {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall z r)) :
    (∫ w in ball z r, conj (w - z) * f w) = (π * r ^ 4 / 2) • deriv f z := by
  have hcont : ContinuousOn (fun w => conj (w - z) * f w) (closedBall z r) :=
    (Complex.continuous_conj.comp (continuous_id.sub continuous_const)).continuousOn.mul
      hf.continuousOn
  have hmoment : (∫ s in 0..r, s • circleAverage (fun w => conj (w - z) * f w) z s) =
      ∫ s in 0..r, s ^ 3 • deriv f z := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.le] at hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h]
    change s • circleAverage (fun w => conj (w - z) * f w) z s = s ^ 3 • deriv f z
    rw [circleAverage_conj_mul_of_differentiableOn h
      (hf.mono (closedBall_subset_closedBall hs.2)), smul_smul, ← pow_succ']
  rw [integral_ball_eq_circleAverage hr hcont, hmoment,
    intervalIntegral.integral_smul_const, integral_pow, smul_smul]
  congr 1
  ring

private theorem volumeReal_ball (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure ℂ).real (ball z r) = π * r ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm]

private theorem integrableOn_ball_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {z : ℂ} {r : ℝ} (hf : ContinuousOn f (closedBall z r)) :
    IntegrableOn f (ball z r) volume :=
  (hf.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall

private theorem integral_ball_sq_le_mul_integral_sq {g : ℂ → ℝ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hg : ContinuousOn g (closedBall z r)) (hg₀ : ∀ w, 0 ≤ g w) :
    (∫ w in ball z r, g w) ^ 2 ≤ π * r ^ 2 * ∫ w in ball z r, g w ^ 2 := by
  let μ : Measure ℂ := volume.restrict (ball z r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hgint : Integrable g μ := integrableOn_ball_of_continuousOn hg
  have hg2 : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgint.aestronglyMeasurable).mpr
    (integrableOn_ball_of_continuousOn (hg.pow 2))
  have hc : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := fun _ => (1 : ℝ)) (g := g)
    hc (Filter.Eventually.of_forall fun _ => zero_le_one) (Filter.Eventually.of_forall hg₀)
    (memLp_const 1) (by simpa using hg2)
  have hvol : μ.real univ = π * r ^ 2 := by
    change ((volume.restrict (ball z r)) univ).toReal = _
    rw [Measure.restrict_apply_univ]
    exact volumeReal_ball z hr.le
  have hle : (∫ w, g w ∂μ) ≤ √(π * r ^ 2) * √(∫ w, g w ^ 2 ∂μ) := by
    simpa only [one_mul, one_pow, Real.one_rpow, Real.rpow_two, integral_const, smul_eq_mul, mul_one,
      ← Real.sqrt_eq_rpow, hvol] using h
  have hgint₀ : 0 ≤ ∫ w, g w ∂μ := integral_nonneg hg₀
  have h2₀ : 0 ≤ ∫ w, g w ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hsquare := (sq_le_sq₀ hgint₀ (by positivity)).mpr hle
  rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h2₀] at hsquare

private theorem sq_deriv_le_of_moment {g : ℂ → ℂ} {e : ℂ → ℝ} {d z : ℂ} {r a : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hg : ContinuousOn g (closedBall z r))
    (he : ContinuousOn e (closedBall z r)) (he₀ : ∀ w, 0 ≤ e w)
    (hle : ∀ w ∈ ball z r, ‖g w‖ ≤ a * e w)
    (hmoment : (∫ w in ball z r, conj (w - z) * g w) = (π * r ^ 4 / 2) • d) :
    r ^ 4 * ‖d‖ ^ 2 ≤ (4 * a ^ 2 / π) * ∫ w in ball z r, e w ^ 2 := by
  have hweight : ContinuousOn (fun w => conj (w - z) * g w) (closedBall z r) :=
    (Complex.continuous_conj.comp (continuous_id.sub continuous_const)).continuousOn.mul hg
  have hb : (π * r ^ 4 / 2) * ‖d‖ ≤ (r * a) * ∫ w in ball z r, e w := calc
    _ = ‖(π * r ^ 4 / 2) • d‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ = ‖∫ w in ball z r, conj (w - z) * g w‖ := congrArg norm hmoment.symm
    _ ≤ ∫ w in ball z r, ‖conj (w - z) * g w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w in ball z r, (r * a) * e w := by
      refine setIntegral_mono_on (integrableOn_ball_of_continuousOn hweight.norm)
        ((integrableOn_ball_of_continuousOn he).const_mul _) isOpen_ball.measurableSet
        (fun w hw => ?_)
      have hwr : ‖w - z‖ ≤ r := by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hw).le
      rw [norm_mul, Complex.norm_conj, mul_assoc]
      exact mul_le_mul hwr (hle w hw) (norm_nonneg _) hr.le
    _ = _ := integral_const_mul _ _
  have heint₀ : 0 ≤ ∫ w in ball z r, e w := integral_nonneg he₀
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hb
  have hsq' : ((π * r ^ 4 / 2) * ‖d‖) ^ 2 ≤
      (r * a) ^ 2 * (π * r ^ 2 * ∫ w in ball z r, e w ^ 2) := by
    refine hsq.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (integral_ball_sq_le_mul_integral_sq hr he he₀) (sq_nonneg _)
  have hden : 0 < π ^ 2 * r ^ 4 / 4 := by positivity
  calc
    _ = ((π * r ^ 4 / 2) * ‖d‖) ^ 2 / (π ^ 2 * r ^ 4 / 4) := by
      field_simp [Real.pi_ne_zero, hr.ne']
      ring
    _ ≤ ((r * a) ^ 2 * (π * r ^ 2 * ∫ w in ball z r, e w ^ 2)) / (π ^ 2 * r ^ 4 / 4) :=
      div_le_div_of_nonneg_right hsq' hden.le
    _ = _ := by
      field_simp [Real.pi_ne_zero, hr.ne']

private theorem integral_const_real_ball (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    (∫ _ in ball z r, c) = c * (π * r ^ 2) := by
  rw [setIntegral_const, volumeReal_ball z hr, smul_eq_mul, mul_comm]

private theorem integral_modulus_error_mono {f : ℂ → ℂ} {z w : ℂ} {r s : ℝ}
    (hf : ContinuousOn f (closedBall z r)) (hs : ball w s ⊆ ball z r) :
    (∫ u in ball w s, (‖f u‖ - 1) ^ 2) ≤ ∫ u in ball z r, (‖f u‖ - 1) ^ 2 :=
  setIntegral_mono_set
    (integrableOn_ball_of_continuousOn ((hf.norm.sub continuousOn_const).pow 2))
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hs)

private theorem sq_deriv_le_modulus_error_add_radius {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall z r)) :
    r ^ 4 * ‖deriv f z‖ ^ 2 ≤ 8 * r ^ 2 + (8 / π) * ∫ w in ball z r, (‖f w‖ - 1) ^ 2 := by
  have hfcont := hf.continuousOn
  have he : ContinuousOn (fun w => (‖f w‖ - 1) ^ 2) (closedBall z r) :=
    (hfcont.norm.sub continuousOn_const).pow 2
  have hsq : (∫ w in ball z r, ‖f w‖ ^ 2) ≤
      2 * (π * r ^ 2) + 2 * ∫ w in ball z r, (‖f w‖ - 1) ^ 2 := calc
    _ ≤ ∫ w in ball z r, (2 + 2 * (‖f w‖ - 1) ^ 2) := by
      refine setIntegral_mono_on (integrableOn_ball_of_continuousOn (hfcont.norm.pow 2))
        (integrableOn_ball_of_continuousOn (continuousOn_const.add (continuousOn_const.mul he)))
        isOpen_ball.measurableSet (fun w _ => ?_)
      nlinarith [sq_nonneg (‖f w‖ - 2)]
    _ = _ := by
      rw [integral_add (integrableOn_ball_of_continuousOn continuousOn_const)
        ((integrableOn_ball_of_continuousOn he).const_mul _),
        integral_const_real_ball z hr.le, integral_const_mul]
  calc
    _ ≤ (4 / π) * ∫ w in ball z r, ‖f w‖ ^ 2 := by
      simpa only [one_pow, mul_one, one_mul] using
        sq_deriv_le_of_moment (a := 1) hr zero_le_one hfcont hfcont.norm
          (fun _ => norm_nonneg _) (fun _ _ => by simp)
          (integral_ball_conj_mul_of_differentiableOn hr hf)
    _ ≤ (4 / π) * (2 * (π * r ^ 2) + 2 * ∫ w in ball z r, (‖f w‖ - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by
      field_simp [Real.pi_ne_zero]
      ring

private theorem norm_sub_conj_inv_le (u : ℂ) (hu : 1 / 2 ≤ ‖u‖) :
    ‖u - conj (u⁻¹)‖ ≤ 3 * |‖u‖ - 1| := by
  have hpos : 0 < ‖u‖ := by linarith
  have hne : u ≠ 0 := norm_pos_iff.mp hpos
  have hrec : 1 / ‖u‖ ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
  calc
    ‖u - conj (u⁻¹)‖ = ‖(u - conj (u⁻¹)) * conj u‖ / ‖u‖ := by
      rw [norm_mul, Complex.norm_conj, mul_div_cancel_right₀ _ hpos.ne']
    _ = |‖u‖ - 1| * (1 + 1 / ‖u‖) := by
      rw [sub_mul, Complex.mul_conj', ← map_mul, inv_mul_cancel₀ hne, map_one,
        ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      rw [show ‖u‖ ^ 2 - 1 = (‖u‖ - 1) * (‖u‖ + 1) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖u‖ + 1)]
      field_simp
    _ ≤ |‖u‖ - 1| * 3 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := mul_comm _ _

private theorem sq_deriv_le_modulus_error_of_lower {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall z r))
    (hlo : ∀ w ∈ closedBall z r, 1 / 2 ≤ ‖f w‖) :
    r ^ 4 * ‖deriv f z‖ ^ 2 ≤ (36 / π) * ∫ w in ball z r, (‖f w‖ - 1) ^ 2 := by
  have hfi : DifferentiableOn ℂ (fun w => (f w)⁻¹) (closedBall z r) :=
    hf.inv (fun w hw => norm_pos_iff.mp (by linarith [hlo w hw]))
  have hg : DifferentiableOn ℂ (fun w => (w - z) * (f w)⁻¹) (closedBall z r) :=
    (differentiableOn_id.sub (differentiableOn_const z)).mul hfi
  have hanti : (∫ w in ball z r, conj (w - z) * conj ((f w)⁻¹)) = 0 := by
    simp_rw [← map_mul]
    rw [integral_conj, integral_ball_of_differentiableOn hr hg]
    simp
  have hcontConj : ContinuousOn (fun w => conj ((f w)⁻¹)) (closedBall z r) :=
    Complex.continuous_conj.comp_continuousOn hfi.continuousOn
  have hcontWeight : ContinuousOn (fun w => conj (w - z)) (closedBall z r) :=
    (Complex.continuous_conj.comp (continuous_id.sub continuous_const)).continuousOn
  have hmoment : (∫ w in ball z r, conj (w - z) * (f w - conj ((f w)⁻¹))) =
      (π * r ^ 4 / 2) • deriv f z := by
    have h₁ : IntegrableOn (fun w => conj (w - z) * f w) (ball z r) volume :=
      integrableOn_ball_of_continuousOn (hcontWeight.mul hf.continuousOn)
    have h₂ : IntegrableOn (fun w => conj (w - z) * conj ((f w)⁻¹)) (ball z r) volume :=
      integrableOn_ball_of_continuousOn (hcontWeight.mul hcontConj)
    simp_rw [mul_sub]
    rw [integral_sub h₁ h₂,
      integral_ball_conj_mul_of_differentiableOn hr hf, hanti, sub_zero]
  have herror : ContinuousOn (fun w => |‖f w‖ - 1|) (closedBall z r) :=
    (hf.continuousOn.norm.sub continuousOn_const).abs
  have hsq := sq_deriv_le_of_moment hr (show (0 : ℝ) ≤ 3 by norm_num)
    (hf.continuousOn.sub hcontConj) herror (fun _ => abs_nonneg _)
    (fun w hw => norm_sub_conj_inv_le _ (hlo w (ball_subset_closedBall hw))) hmoment
  norm_num [sq_abs] at hsq ⊢
  exact hsq

private theorem norm_le_six_of_modulus_error {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball z (2 * r)))
    (hE : (∫ w in ball z r, (‖f w‖ - 1) ^ 2) ≤ π * r ^ 2) :
    ∀ w ∈ ball z (r / 2), ‖f w‖ ≤ 6 := by
  intro w hw
  have hsub : closedBall w (r / 2) ⊆ ball z r := by
    intro u hu
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hu
    exact (dist_triangle u w z).trans_lt (by linarith)
  have hrd : 0 < r / 2 := by positivity
  have hf' := hf.mono (hsub.trans (ball_subset_ball (show r ≤ 2 * r by linarith)))
  have hfcont : ContinuousOn f (closedBall z r) :=
    (hf.mono (closedBall_subset_ball (by linarith : r < 2 * r))).continuousOn
  have hE' := (integral_modulus_error_mono hfcont (ball_subset_closedBall.trans hsub)).trans hE
  have hgcont : ContinuousOn (fun u => (‖f u‖ - 1) ^ 2) (closedBall w (r / 2)) :=
    (hf'.continuousOn.norm.sub continuousOn_const).pow 2
  apply (mul_le_mul_iff_of_pos_left (show 0 < π * (r / 2) ^ 2 by positivity)).mp
  calc
    _ = ‖(π * (r / 2) ^ 2) • f w‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ = ‖∫ u in ball w (r / 2), f u‖ := by rw [integral_ball_of_differentiableOn hrd hf']
    _ ≤ ∫ u in ball w (r / 2), ‖f u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in ball w (r / 2), (2 + (‖f u‖ - 1) ^ 2) := by
      refine setIntegral_mono_on (integrableOn_ball_of_continuousOn hf'.continuousOn.norm)
        (integrableOn_ball_of_continuousOn (continuousOn_const.add hgcont))
        isOpen_ball.measurableSet (fun u _ => ?_)
      nlinarith [sq_nonneg (‖f u‖ - 3 / 2)]
    _ = 2 * (π * (r / 2) ^ 2) + ∫ u in ball w (r / 2), (‖f u‖ - 1) ^ 2 := by
      rw [integral_add (integrableOn_ball_of_continuousOn continuousOn_const)
        (integrableOn_ball_of_continuousOn hgcont), integral_const_real_ball w hrd.le]
    _ ≤ 2 * (π * (r / 2) ^ 2) + π * r ^ 2 := add_le_add_right hE' _
    _ = _ := by ring

private theorem local_oscillation_le_of_modulus_error {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball z (2 * r)))
    (hE : (∫ w in ball z r, (‖f w‖ - 1) ^ 2) ≤ π * r ^ 2) :
    ∀ w ∈ closedBall z (r / 4), ‖f w - f z‖ ≤ (48 / r) * ‖w - z‖ := by
  have hbound := norm_le_six_of_modulus_error hr hf hE
  have hderiv (w : ℂ) (hw : w ∈ closedBall z (r / 4)) : ‖deriv f w‖ ≤ 48 / r := by
    have hsub : ball w (r / 4) ⊆ ball z (r / 2) := by
      intro u hu
      rw [mem_closedBall] at hw
      rw [mem_ball] at hu ⊢
      exact (dist_triangle u w z).trans_lt (by linarith)
    have hw' : w ∈ ball z (r / 2) := closedBall_subset_ball (by linarith) hw
    have hmaps : MapsTo f (ball w (r / 4)) (closedBall (f w) 12) := by
      intro u hu
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hbound _ (hsub hu), hbound _ hw'])
    calc
      _ ≤ 12 / (r / 4) := Complex.norm_deriv_le_div_of_mapsTo_ball
        (hf.mono (hsub.trans (ball_subset_ball (by linarith)))) hmaps (by positivity)
      _ = _ := by rw [div_div_eq_mul_div]; norm_num
  have hdiff (w : ℂ) (hw : w ∈ closedBall z (r / 4)) : DifferentiableAt ℂ f w := by
    have hw' : w ∈ ball z (2 * r) := closedBall_subset_ball (by linarith) hw
    exact (hf w hw').differentiableAt (isOpen_ball.mem_nhds hw')
  exact fun w hw => (convex_closedBall z (r / 4)).norm_image_sub_le_of_norm_deriv_le
    hdiff hderiv (mem_closedBall_self (by positivity)) hw

private theorem norm_ge_half_of_small_modulus_error {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball z (2 * r)))
    (hE : (∫ w in ball z r, (‖f w‖ - 1) ^ 2) < (π / (16 * 384 ^ 2)) * r ^ 2) :
    ∀ w ∈ closedBall z (r / 384), 1 / 2 ≤ ‖f w‖ := by
  let ρ : ℝ := r / 384
  change ∀ w ∈ closedBall z ρ, 1 / 2 ≤ ‖f w‖
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρr : ρ ≤ r := by dsimp [ρ]; linarith
  have hE' : (∫ w in ball z r, (‖f w‖ - 1) ^ 2) ≤ π * r ^ 2 :=
    hE.le.trans (mul_le_mul_of_nonneg_right
      (div_le_self Real.pi_pos.le (by norm_num)) (sq_nonneg _))
  have hosc (w : ℂ) (hw : w ∈ closedBall z ρ) : ‖f w - f z‖ ≤ 1 / 8 := by
    have hwr : ‖w - z‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hw' : w ∈ closedBall z (r / 4) :=
      closedBall_subset_closedBall (by dsimp [ρ]; linarith) hw
    calc
      _ ≤ (48 / r) * ‖w - z‖ := local_oscillation_le_of_modulus_error hr hf hE' w hw'
      _ ≤ (48 / r) * ρ := mul_le_mul_of_nonneg_left hwr (by positivity)
      _ = _ := by
        dsimp [ρ]
        field_simp
        norm_num
  have hfcont : ContinuousOn f (closedBall z r) :=
    (hf.mono (closedBall_subset_ball (by linarith : r < 2 * r))).continuousOn
  have hcenter : (5 / 8 : ℝ) ≤ ‖f z‖ := by
    by_contra! h
    have hpoint (u : ℂ) (hu : u ∈ ball z ρ) : (1 / 16 : ℝ) ≤ (‖f u‖ - 1) ^ 2 := by
      have hu₁ := (norm_sub_norm_le (f u) (f z)).trans (hosc u (ball_subset_closedBall hu))
      have hu₂ : 1 / 4 ≤ 1 - ‖f u‖ := by linarith
      calc
        _ = (1 / 4 : ℝ) ^ 2 := by norm_num
        _ ≤ (1 - ‖f u‖) ^ 2 := (sq_le_sq₀ (by norm_num) (by linarith)).mpr hu₂
        _ = _ := by ring
    have hfun : ContinuousOn (fun w => (‖f w‖ - 1) ^ 2) (closedBall z ρ) :=
      ((hfcont.mono (closedBall_subset_closedBall hρr)).norm.sub continuousOn_const).pow 2
    apply (not_le_of_gt hE)
    calc
      _ = (1 / 16) * (π * ρ ^ 2) := by dsimp [ρ]; ring
      _ = ∫ _ in ball z ρ, (1 / 16 : ℝ) := (integral_const_real_ball z hρ.le _).symm
      _ ≤ ∫ u in ball z ρ, (‖f u‖ - 1) ^ 2 :=
        setIntegral_mono_on (integrableOn_ball_of_continuousOn continuousOn_const)
          (integrableOn_ball_of_continuousOn hfun) isOpen_ball.measurableSet hpoint
      _ ≤ _ := integral_modulus_error_mono hfcont (ball_subset_ball hρr)
  intro w hw
  have hw' := (norm_sub_norm_le (f z) (f w)).trans
    (by simpa only [norm_sub_rev] using hosc w hw)
  linarith

/-- The derivative at the center is bounded in terms of the squared modulus error on the disk. -/
theorem exists_local_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (z : ℂ) (r : ℝ), 0 < r →
      DifferentiableOn ℂ f (ball z (2 * r)) →
      r ^ 4 * ‖deriv f z‖ ^ 2 ≤ C * ∫ w in ball z r, (‖f w‖ - 1) ^ 2 := by
  let δ : ℝ := π / (16 * 384 ^ 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨8 / δ + 8 / π + 384 ^ 4 * (36 / π), by positivity, ?_⟩
  intro f z r hr hf
  let E : ℝ := ∫ w in ball z r, (‖f w‖ - 1) ^ 2
  change r ^ 4 * ‖deriv f z‖ ^ 2 ≤ (8 / δ + 8 / π + 384 ^ 4 * (36 / π)) * E
  have hfd : DifferentiableOn ℂ f (closedBall z r) :=
    hf.mono (closedBall_subset_ball (by linarith))
  have hE₀ : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  by_cases hlarge : δ * r ^ 2 ≤ E
  · have hrad : r ^ 2 ≤ E / δ := (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hlarge)
    calc
      _ ≤ 8 * r ^ 2 + (8 / π) * E := sq_deriv_le_modulus_error_add_radius hr hfd
      _ ≤ 8 * (E / δ) + (8 / π) * E :=
        add_le_add_left (mul_le_mul_of_nonneg_left hrad (by norm_num)) _
      _ = (8 / δ + 8 / π) * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE₀
  · let ρ : ℝ := r / 384
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρr : ρ ≤ r := by dsimp [ρ]; linarith
    have hlo := norm_ge_half_of_small_modulus_error hr hf (lt_of_not_ge hlarge)
    have hs := sq_deriv_le_modulus_error_of_lower hρ
      (hfd.mono (closedBall_subset_closedBall hρr)) hlo
    have hmono := integral_modulus_error_mono hfd.continuousOn (ball_subset_ball hρr)
    calc
      _ = 384 ^ 4 * (ρ ^ 4 * ‖deriv f z‖ ^ 2) := by dsimp [ρ]; ring
      _ ≤ 384 ^ 4 * ((36 / π) * E) := mul_le_mul_of_nonneg_left
        (hs.trans (mul_le_mul_of_nonneg_left hmono (by positivity))) (by positivity)
      _ = (384 ^ 4 * (36 / π)) * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hE₀

end GClosure.Analysis.Rigidity
