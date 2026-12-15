module

public import GClosure.Homogenization.PeriodicRescalingAndMollification
public import GClosure.Analysis.Maximal.WeakType
public import GClosure.Homogenization.DiagonalCap

@[expose] public section

/-!
# Section 3 (Part 2): Torus Lipschitz Truncation and Bounded-Slope Replacement (Lemma 3.1)

This module formalizes the Lusin–Sobolev pointwise estimate on the flat torus, the periodic
McShane Lipschitz extension `truncateSmoothCorrector`, the three-level weak-type maximal tail
bound, and the concrete energy-preserving bounded-slope replacement theorem **Lemma 3.1**
(`lem:replacement`) from Section 3 of M. Barchiesi, *"The local character of $G$-closure for
nonconvex integral functionals"* (2026).

Note on the proof. The paper proves Lemma 3.1 by choosing the truncation level with a dyadic
averaging argument. The proof formalised here selects the truncation levels along a subsequence by
a diagonal cap selection (`diagonal_cap_selection`), which is not in the paper. The theorem
`exists_bounded_slope_replacement` below is therefore a sequential form of the lemma for a fixed
period: it holds after passing to a subsequence, with a slope bound that may depend on the
sequence.
-/

open MeasureTheory Set Filter Topology Metric GClosure.Foundations GClosure.Homogenization
open GClosure.Analysis.Maximal
open scoped ENNReal NNReal Pointwise Convolution

noncomputable section

namespace GClosure.Homogenization.Variational

/-! ## 1. Weak $(1, 1)$ Maximal Estimate on `Vec n` and Centered Cube Averages -/

/-- Volume of an open $\ell^\infty$-ball (cube) in `Vec n` of positive radius $r > 0$. -/
lemma volume_ball_vec {n : ℕ} (x : Vec n) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal ((2 * r) ^ n) := by
  rw [volume_pi_ball x hr]
  simp [Real.volume_ball, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * r)]

/-- Volume of an open $\ell^\infty$-ball in `Vec n` as a real number for $r > 0$. -/
lemma volume_ball_vec_toReal {n : ℕ} (x : Vec n) {r : ℝ} (hr : 0 < r) :
    (volume (ball x r)).toReal = (2 * r) ^ n := by
  rw [volume_ball_vec x hr, ENNReal.toReal_ofReal (by positivity)]

lemma integrableOn_const_ball {n : ℕ} (x : Vec n) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    IntegrableOn (fun _ : Vec n => c) (ball x r) volume :=
  integrableOn_const (hs := by rw [volume_ball_vec x hr]; exact ENNReal.ofReal_ne_top)

lemma integrableOn_ball_vec {n : ℕ} {f : Vec n → ℝ} (hf : Continuous f)
    (x : Vec n) (r : ℝ) :
    IntegrableOn f (ball x r) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall

/-- Fourfold doubling property of Lebesgue measure on `Vec n` with respect to the $\ell^\infty$
metric (`ball z r`). -/
lemma volume_ball_four_le_vec {n : ℕ} (z : Vec n) (r : ℝ) :
    volume (ball z (4 * r)) ≤ (4 : ℝ≥0∞) ^ n * volume (ball z r) := by
  rcases le_or_gt r 0 with hr | hr
  · have hr4 : 4 * r ≤ 0 := by linarith
    rw [ball_eq_empty.mpr hr4, measure_empty]
    exact bot_le
  · have hr4 : 0 < 4 * r := by positivity
    rw [volume_ball_vec z hr4, volume_ball_vec z hr]
    have hpow : (2 * (4 * r)) ^ n = (4 : ℝ) ^ n * (2 * r) ^ n := by
      rw [← mul_pow]
      ring
    rw [hpow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp

/-- Weak $(1, 1)$ maximal inequality on `Vec n` (derived from `maximalDensity_weak` and
`volume_ball_four_le_vec`). -/
theorem maximalDensity_vec_weak {n : ℕ} (g : Vec n → ℝ≥0∞) (t : ℝ≥0∞) :
    t * volume {x : Vec n | t < maximalDensity volume g x} ≤
      (4 : ℝ≥0∞) ^ n * ∫⁻ x, g x :=
  maximalDensity_weak volume_ball_four_le_vec g t

/-- Centered ball average of $q : \mathrm{Vec}\,n \to \mathbb{R}$ at $x$ with radius $r > 0$:
$$\mathrm{centeredBallAvg}\,q\,r\,x := \frac{1}{(2r)^n} \int_{w \in \mathrm{ball}\,0\,r} q(x + w)\,dw.$$ -/
def centeredBallAvg {n : ℕ} (q : Vec n → ℝ) (r : ℝ) (x : Vec n) : ℝ :=
  ((2 * r) ^ n)⁻¹ * ∫ w in ball 0 r, q (x + w)

/-- Centered maximal function with radius $r \in (0, 1]$ on `Vec n`:
$$\mathrm{centeredMaximal}\,q\,x := \sup_{r \in (0, 1]} \max(0, \mathrm{centeredBallAvg}\,q\,r\,x).$$ -/
def centeredMaximal {n : ℕ} (q : Vec n → ℝ) (x : Vec n) : ℝ :=
  ⨆ r : Set.Ioc (0 : ℝ) 1, max 0 (centeredBallAvg q r.1 x)

lemma centeredBallAvg_nonneg {n : ℕ} {q : Vec n → ℝ} (hq : ∀ x, 0 ≤ q x) (r : ℝ) (x : Vec n) :
    0 ≤ centeredBallAvg q r x := by
  rcases le_or_gt r 0 with hr | hr
  · unfold centeredBallAvg
    rw [ball_eq_empty.mpr hr, setIntegral_empty, mul_zero]
  · refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
    exact setIntegral_nonneg measurableSet_ball fun w _ => hq (x + w)

lemma centeredBallAvg_le_of_upper {n : ℕ} {q : Vec n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hq_le : ∀ x, q x ≤ B) {r : ℝ} (hr : 0 < r) (x : Vec n) :
    centeredBallAvg q r x ≤ B := by
  unfold centeredBallAvg
  by_cases hint : IntegrableOn (fun w => q (x + w)) (ball 0 r) volume
  · have hconst : IntegrableOn (fun _ : Vec n => B) (ball 0 r) volume :=
      integrableOn_const_ball 0 hr B
    have hle := integral_mono hint hconst fun w => hq_le (x + w)
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_vec_toReal 0 hr] at hle
    calc
      ((2 * r) ^ n)⁻¹ * ∫ w in ball 0 r, q (x + w) ≤
          ((2 * r) ^ n)⁻¹ * ((2 * r) ^ n * B) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by positivity))
      _ = B := inv_mul_cancel_left₀ (by positivity) B
  · rw [integral_undef hint, mul_zero]
    exact hB

lemma bddAbove_range_centeredBallAvg {n : ℕ} {q : Vec n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hq_le : ∀ x, q x ≤ B) (x : Vec n) :
    BddAbove (Set.range fun r : Set.Ioc (0 : ℝ) 1 => max 0 (centeredBallAvg q r.1 x)) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact max_le hB (centeredBallAvg_le_of_upper hB hq_le r.2.1 x)

lemma centeredMaximal_nonneg {n : ℕ} (q : Vec n → ℝ) (x : Vec n) :
    0 ≤ centeredMaximal q x := by
  unfold centeredMaximal
  exact Real.iSup_nonneg fun r => le_max_left 0 _

lemma centeredBallAvg_le_centeredMaximal {n : ℕ} {q : Vec n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hq_le : ∀ x, q x ≤ B) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (x : Vec n) :
    centeredBallAvg q r x ≤ centeredMaximal q x := by
  let r' : Set.Ioc (0 : ℝ) 1 := ⟨r, hr0, hr1⟩
  exact (le_max_right 0 (centeredBallAvg q r x)).trans
    (le_ciSup (bddAbove_range_centeredBallAvg hB hq_le x) r')

lemma centeredMaximal_le_of_upper {n : ℕ} {q : Vec n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hq_le : ∀ x, q x ≤ B) (x : Vec n) :
    centeredMaximal q x ≤ B := by
  have : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  exact ciSup_le fun r => max_le hB (centeredBallAvg_le_of_upper hB hq_le r.2.1 x)

/-- If $q$ is $1$-periodic on $\mathbb{R}^n$, then `centeredMaximal q` is $1$-periodic on $\mathbb{R}^n$. -/
lemma isPeriodicOnSupercell_centeredMaximal {n : ℕ} {q : Vec n → ℝ}
    (hq : IsPeriodicOnSupercell 1 q) :
    IsPeriodicOnSupercell 1 (centeredMaximal q) := by
  intro x i
  unfold centeredMaximal centeredBallAvg
  have hshift : ∀ w : Vec n, q (x + Pi.single i ((1 : ℕ) : ℝ) + w) = q (x + w) := by
    intro w
    have h1 : x + Pi.single i ((1 : ℕ) : ℝ) + w = (x + w) + Pi.single i ((1 : ℕ) : ℝ) := by
      ext j; simp only [Pi.add_apply]; ring
    rw [h1, hq (x + w) i]
  simp_rw [hshift]

/-- If $q$ is continuous, bounded above by $B \ge 0$, and $L$-Lipschitz on `Vec n`, then
`centeredMaximal q` is $L$-Lipschitz (and in particular continuous) on `Vec n`. -/
lemma lipschitzWith_centeredMaximal {n : ℕ} {q : Vec n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hq_le : ∀ x, q x ≤ B) {L : ℝ≥0} (hL : LipschitzWith L q) :
    LipschitzWith L (centeredMaximal q) := by
  have : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, abs_le]
  have hsub : ∀ u v : Vec n,
      centeredMaximal q u - centeredMaximal q v ≤ (L : ℝ) * dist u v := by
    intro u v
    rw [sub_le_iff_le_add]
    refine ciSup_le fun r => ?_
    have hr : 0 < r.1 := r.2.1
    have hdist_nn : 0 ≤ (L : ℝ) * dist u v := mul_nonneg L.2 dist_nonneg
    have h0 : 0 ≤ (L : ℝ) * dist u v + centeredMaximal q v :=
      add_nonneg hdist_nn (centeredMaximal_nonneg q v)
    refine max_le h0 ?_
    have hu_int : IntegrableOn (fun w => q (u + w)) (ball 0 r.1) volume :=
      integrableOn_ball_vec (hL.continuous.comp (continuous_const.add continuous_id)) 0 r.1
    have hv_int : IntegrableOn (fun w => q (v + w)) (ball 0 r.1) volume :=
      integrableOn_ball_vec (hL.continuous.comp (continuous_const.add continuous_id)) 0 r.1
    have hconst_int : IntegrableOn (fun _ : Vec n => (L : ℝ) * dist u v) (ball 0 r.1) volume :=
      integrableOn_const_ball 0 hr ((L : ℝ) * dist u v)
    have hle_int : ∫ w in ball 0 r.1, q (u + w) ≤
        (∫ w in ball 0 r.1, q (v + w)) + ((2 * r.1) ^ n) * ((L : ℝ) * dist u v) := by
      have hmono : (∫ w in ball 0 r.1, q (u + w)) ≤
          ∫ w in ball 0 r.1, (q (v + w) + (L : ℝ) * dist u v) := by
        refine integral_mono hu_int (hv_int.add hconst_int) fun w => ?_
        dsimp only [Pi.add_apply]
        have hd := lipschitzWith_iff_dist_le_mul.mp hL (u + w) (v + w)
        rw [Real.dist_eq, dist_add_right] at hd
        linarith [(abs_le.mp hd).2]
      rw [integral_add hv_int hconst_int, setIntegral_const, smul_eq_mul, Measure.real,
        volume_ball_vec_toReal 0 hr] at hmono
      exact hmono
    have havg : centeredBallAvg q r.1 u ≤ (L : ℝ) * dist u v + centeredBallAvg q r.1 v := by
      unfold centeredBallAvg
      calc
        ((2 * r.1) ^ n)⁻¹ * ∫ w in ball 0 r.1, q (u + w) ≤
            ((2 * r.1) ^ n)⁻¹ *
              ((∫ w in ball 0 r.1, q (v + w)) + ((2 * r.1) ^ n) * ((L : ℝ) * dist u v)) :=
          mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr (by positivity))
        _ = (L : ℝ) * dist u v + ((2 * r.1) ^ n)⁻¹ * (∫ w in ball 0 r.1, q (v + w)) := by
          rw [mul_add, inv_mul_cancel_left₀ (by positivity), add_comm]
    exact havg.trans (add_le_add_right
      (centeredBallAvg_le_centeredMaximal hB hq_le r.2.1 r.2.2 v) _)
  constructor
  · have h := hsub y x
    rw [dist_comm] at h
    linarith
  · exact hsub x y

/-- Every ball $\mathrm{ball}\,x\,r$ with $x \in \mathrm{cube}\,n\,1$ and $r \le 1$ is contained
in `periodicBoxN n 1 1` $= [-1, 2)^n$. -/
lemma ball_subset_periodicBoxN_one {n : ℕ} {x : Vec n} (hx : x ∈ cube n 1)
    {r : ℝ} (hr : r ≤ 1) {y : Vec n} (hy : y ∈ ball x r) :
    y ∈ periodicBoxN n 1 1 := by
  intro i _
  have hxi : 0 < x i ∧ x i < 1 := by simpa using hx i
  have hdist : |y i - x i| < r := by
    have h1 : ‖y i - x i‖ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) i
    rw [Real.norm_eq_abs] at h1
    exact lt_of_le_of_lt h1 (mem_ball.mp hy)
  rw [abs_lt] at hdist
  change -((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ≤ y i ∧ y i < (((1 : ℕ) : ℝ) + 1) * ((1 : ℕ) : ℝ)
  push_cast
  constructor <;> linarith

/-- Translation of $\mathrm{ball}\,0\,r$ by $x$ is $\mathrm{ball}\,x\,r$, so the integral of
$w \mapsto f(x + w)$ over $\mathrm{ball}\,0\,r$ equals the integral of $f$ over $\mathrm{ball}\,x\,r$. -/
lemma setIntegral_ball_zero_add {n : ℕ} (f : Vec n → ℝ) (x : Vec n) (r : ℝ) :
    (∫ w in ball 0 r, f (x + w)) = ∫ y in ball x r, f y := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self (fun y => (ball x r).indicator f y) x]
  congr 1
  ext w
  by_cases hw : w ∈ ball (0 : Vec n) r
  · have hxw : x + w ∈ ball x r := by simpa [mem_ball, dist_eq_norm] using hw
    rw [Set.indicator_of_mem hw, Set.indicator_of_mem hxw]
  · have hxw : x + w ∉ ball x r := by simpa [mem_ball, dist_eq_norm] using hw
    rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hxw]

/-- Dilation of $\mathrm{ball}\,0\,r$ by $t > 0$ is $\mathrm{ball}\,0\,(t * r)$. -/
lemma smul_ball_zero {n : ℕ} {t : ℝ} (ht : 0 < t) (r : ℝ) :
    t • (ball (0 : Vec n) r) = ball (0 : Vec n) (t * r) := by
  ext v
  simp only [Set.mem_smul_set, mem_ball, dist_zero_right]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_lt_mul_of_pos_left hw ht
  · intro hv
    refine ⟨t⁻¹ • v, ?_, smul_inv_smul₀ ht.ne' v⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le, ← div_eq_inv_mul, div_lt_iff₀ ht]
    linarith

/-- Change of variables $v = t \cdot w$ ($t > 0$, $r > 0$) identifies the scaled ball average of
$w \mapsto q(x + t \cdot w)$ with `centeredBallAvg q (t * r) x`. -/
lemma centeredBallAvg_smul_eq {n : ℕ} {q : Vec n → ℝ} (hq_cont : Continuous q)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : Vec n) :
    ((2 * r) ^ n)⁻¹ * (∫ w in ball 0 r, q (x + t • w)) =
      centeredBallAvg q (t * r) x := by
  unfold centeredBallAvg
  have htr : 0 < t * r := mul_pos ht hr
  have hmap := map_smul_volume_restrict (d := n) (a := t) ht (ball 0 r)
  rw [smul_ball_zero ht r] at hmap
  have hmeas : AEStronglyMeasurable (fun v => q (x + v))
      (Measure.map (fun w : Vec n => t • w) (volume.restrict (ball 0 r))) := by
    rw [hmap]
    exact (hq_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hint := integral_map (measurable_const_smul t).aemeasurable hmeas
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hint
  have hpow : (2 * (t * r)) ^ n = t ^ n * (2 * r) ^ n := by
    rw [← mul_pow]; ring
  rw [← hint, hpow]
  ring

/-! ## 2. Lusin–Sobolev Pointwise Estimate on the Torus -/

/-- Any vector $w \in \mathrm{Vec}\,n$ decomposes in the standard basis as
$w = \sum_{i : \mathrm{Fin}\,n} w_i \cdot e_i$. -/
lemma vec_eq_sum_pi_single {n : ℕ} (w : Vec n) :
    w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Fundamental Theorem of Calculus along a ray $t \in [0, 1] \mapsto x + t \cdot w$:
for any $C^1$ function $u : \mathrm{Vec}\,n \to \mathbb{R}$, $x \in \mathrm{Vec}\,n$, and
$w \in \mathrm{ball}\,0\,r$ ($r > 0$),
$$|u(x + w) - u(x)| \le r * \int_{t \in \mathrm{Ioc}\,0\,1}
  \Bigl(\sum_{i : \mathrm{Fin}\,n} |\mathrm{fderiv}\,\mathbb{R}\,u\,(x + t \cdot w)\,(\mathrm{Pi.single}\,i\,1)|\Bigr)\,dt.$$ -/
lemma abs_sub_le_ray_integral_of_contDiff {n : ℕ} {u : Vec n → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Vec n) {r : ℝ} (_hr : 0 < r)
    {w : Vec n} (hw : w ∈ ball (0 : Vec n) r) :
    let q : Vec n → ℝ := fun z => ∑ i : Fin n, |fderiv ℝ u z (Pi.single i (1 : ℝ))|
    |u (x + w) - u x| ≤ r * ∫ t in Set.Ioc (0 : ℝ) 1, q (x + t • w) := by
  intro q
  let γ : ℝ → Vec n := fun t => x + t • w
  have hγ_hasDeriv : ∀ t : ℝ, HasDerivAt γ w t := fun t => by
    have h1 := ((hasDerivAt_id t).smul_const w).const_add x
    rw [one_smul] at h1
    exact h1
  have hu_deriv : ∀ t : ℝ, HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) w) t := fun t =>
    (hu.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_hasDeriv t)
  have hcont_deriv : Continuous (fun t : ℝ => fderiv ℝ u (γ t) w) := by
    have hf : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
    have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact (hf.comp hγ).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1 : ℝ)) (fun t _ => hu_deriv t) (hcont_deriv.intervalIntegrable 0 1)
  have h1 : (u ∘ γ) 1 = u (x + w) := by simp [γ]
  have h0 : (u ∘ γ) 0 = u x := by simp [γ]
  rw [h1, h0, intervalIntegral.integral_of_le zero_le_one] at hftc
  rw [← hftc, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hq_cont : Continuous (fun t : ℝ => r * q (γ t)) := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => ?_)
    exact (((hu.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const).abs
  rw [← integral_const_mul]
  refine integral_mono (hcont_deriv.norm.integrableOn_Ioc) (hq_cont.integrableOn_Ioc) fun t => ?_
  rw [Real.norm_eq_abs]
  have hw_sum : fderiv ℝ u (γ t) w =
      ∑ i : Fin n, w i * fderiv ℝ u (γ t) (Pi.single i (1 : ℝ)) := by
    conv_lhs => rw [vec_eq_sum_pi_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hw_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  have hwi : |w i| ≤ r := by
    have hle : ‖w i‖ ≤ ‖w‖ := norm_le_pi_norm w i
    rw [Real.norm_eq_abs] at hle
    have hw_lt : ‖w‖ < r := by simpa [mem_ball, dist_zero_right] using hw
    exact hle.trans hw_lt.le
  exact mul_le_mul_of_nonneg_right hwi (abs_nonneg _)

/-- Averaging `abs_sub_le_ray_integral_of_contDiff` over $w \in \mathrm{ball}\,0\,r$ ($0 < r \le 1$)
and swapping the integrals over $w$ and $t \in (0, 1]$ yields:
$$\frac{1}{(2r)^n} \int_{w \in \mathrm{ball}\,0\,r} |u(x + w) - u(x)|\,dw \le r * \mathrm{centeredMaximal}\,q\,x.$$ -/
lemma centeredBallAvg_abs_sub_le_mul_centeredMaximal {n : ℕ} {u : Vec n → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) {B : ℝ} (hB : 0 ≤ B)
    (hq_le : ∀ z : Vec n, (∑ i : Fin n, |fderiv ℝ u z (Pi.single i (1 : ℝ))|) ≤ B)
    (x : Vec n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let q : Vec n → ℝ := fun z => ∑ i : Fin n, |fderiv ℝ u z (Pi.single i (1 : ℝ))|
    ((2 * r) ^ n)⁻¹ * (∫ w in ball (0 : Vec n) r, |u (x + w) - u x|) ≤
      r * centeredMaximal q x := by
  intro q
  have hq_cont : Continuous q :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).abs
  have hq_nn : ∀ z, 0 ≤ q z := fun z => Finset.sum_nonneg fun i _ => abs_nonneg _
  let μ := volume.restrict (ball (0 : Vec n) r)
  let ν := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, volume_ball_vec 0 hr0]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hprod_int : Integrable (Function.uncurry fun (w : Vec n) (t : ℝ) => q (x + t • w)) (μ.prod ν) := by
    have hcont_uncurry : Continuous (Function.uncurry fun (w : Vec n) (t : ℝ) => q (x + t • w)) :=
      hq_cont.comp (continuous_const.add (continuous_snd.smul continuous_fst))
    refine (integrable_const B).mono' hcont_uncurry.aestronglyMeasurable ?_
    filter_upwards with wt
    dsimp [Function.uncurry]
    rw [abs_of_nonneg (hq_nn _)]
    exact hq_le _
  have hdiff_int : Integrable (fun w : Vec n => |u (x + w) - u x|) μ := by
    have hcont : Continuous (fun w : Vec n => |u (x + w) - u x|) :=
      ((hu.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).abs
    exact integrableOn_ball_vec hcont 0 r
  have hray_int : Integrable (fun w : Vec n => r * ∫ t, q (x + t • w) ∂ν) μ :=
    hprod_int.integral_prod_left.const_mul r
  have hmono : (∫ w, |u (x + w) - u x| ∂μ) ≤ ∫ w, (r * ∫ t, q (x + t • w) ∂ν) ∂μ := by
    refine integral_mono_ae hdiff_int hray_int ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact abs_sub_le_ray_integral_of_contDiff hu x hr0 hw
  rw [integral_const_mul, integral_integral_swap hprod_int] at hmono
  have hmul : ((2 * r) ^ n)⁻¹ * (∫ w, |u (x + w) - u x| ∂μ) ≤
      r * ∫ t, (((2 * r) ^ n)⁻¹ * ∫ w, q (x + t • w) ∂μ) ∂ν := by
    calc
      ((2 * r) ^ n)⁻¹ * (∫ w, |u (x + w) - u x| ∂μ) ≤
          ((2 * r) ^ n)⁻¹ * (r * ∫ t, (∫ w, q (x + t • w) ∂μ) ∂ν) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (by positivity))
      _ = r * (((2 * r) ^ n)⁻¹ * ∫ t, (∫ w, q (x + t • w) ∂μ) ∂ν) := by ring
      _ = r * ∫ t, (((2 * r) ^ n)⁻¹ * ∫ w, q (x + t • w) ∂μ) ∂ν := by
        rw [integral_const_mul]
  refine hmul.trans (mul_le_mul_of_nonneg_left ?_ hr0.le)
  have h1 : (∫ t, centeredMaximal q x ∂ν) = centeredMaximal q x := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
    simp
  rw [← h1]
  refine integral_mono_ae (hprod_int.integral_prod_right.const_mul _) (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [centeredBallAvg_smul_eq hq_cont ht.1 hr0 x]
  exact centeredBallAvg_le_centeredMaximal hB hq_le (mul_pos ht.1 hr0)
    ((mul_le_of_le_one_left hr0.le ht.2).trans hr1) x

/-- **Lusin–Sobolev Inequality on $\mathrm{Vec}\,n$ for Close Points ($\|x - y\| \le 1$)**:
For any smooth $u : \mathrm{Vec}\,n \to \mathbb{R}$ with bounded gradient sum $q \le B$ and any
$x, y \in \mathrm{Vec}\,n$ with $\|x - y\| \le 1$:
$$|u(x) - u(y)| \le 2^n * \|x - y\| * (\mathrm{centeredMaximal}\,q\,x + \mathrm{centeredMaximal}\,q\,y).$$ -/
lemma lusin_sobolev_of_norm_sub_le_one {n : ℕ} {u : Vec n → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) {B : ℝ} (hB : 0 ≤ B)
    (hq_le : ∀ z : Vec n, (∑ i : Fin n, |fderiv ℝ u z (Pi.single i (1 : ℝ))|) ≤ B)
    {x y : Vec n} (hxy : ‖x - y‖ ≤ 1) :
    let q : Vec n → ℝ := fun z => ∑ i : Fin n, |fderiv ℝ u z (Pi.single i (1 : ℝ))|
    |u x - u y| ≤ 2 ^ n * ‖x - y‖ * (centeredMaximal q x + centeredMaximal q y) := by
  intro q
  let r := ‖x - y‖
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hr0 | hr0
  · have hxy_eq : x = y := sub_eq_zero.mp (norm_eq_zero.mp hr0.symm)
    subst hxy_eq
    simp
  · let m : Vec n := (1 / 2 : ℝ) • (x + y)
    have hr2 : 0 < r / 2 := half_pos hr0
    have hsub_x : ball m (r / 2) ⊆ ball x r := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have hdecomp : z - x = (z - m) + (1 / 2 : ℝ) • (y - x) := by
        ext i; dsimp [m]; ring
      rw [hdecomp]
      calc
        ‖(z - m) + (1 / 2 : ℝ) • (y - x)‖ ≤ ‖z - m‖ + ‖(1 / 2 : ℝ) • (y - x)‖ :=
          norm_add_le _ _
        _ < r / 2 + ‖(1 / 2 : ℝ) • (y - x)‖ := add_lt_add_left hz _
        _ = r := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev]
          dsimp [r]; ring
    have hsub_y : ball m (r / 2) ⊆ ball y r := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have hdecomp : z - y = (z - m) + (1 / 2 : ℝ) • (x - y) := by
        ext i; dsimp [m]; ring
      rw [hdecomp]
      calc
        ‖(z - m) + (1 / 2 : ℝ) • (x - y)‖ ≤ ‖z - m‖ + ‖(1 / 2 : ℝ) • (x - y)‖ :=
          norm_add_le _ _
        _ < r / 2 + ‖(1 / 2 : ℝ) • (x - y)‖ := add_lt_add_left hz _
        _ = r := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          dsimp [r]; ring
    have hx_int : IntegrableOn (fun z : Vec n => |u z - u x|) (ball x r) volume :=
      integrableOn_ball_vec ((hu.continuous.sub continuous_const).abs) x r
    have hy_int : IntegrableOn (fun z : Vec n => |u z - u y|) (ball y r) volume :=
      integrableOn_ball_vec ((hu.continuous.sub continuous_const).abs) y r
    have hx_sub_int : IntegrableOn (fun z : Vec n => |u z - u x|) (ball m (r / 2)) volume :=
      hx_int.mono_set hsub_x
    have hy_sub_int : IntegrableOn (fun z : Vec n => |u z - u y|) (ball m (r / 2)) volume :=
      hy_int.mono_set hsub_y
    have hconst_int : IntegrableOn (fun _ : Vec n => |u x - u y|) (ball m (r / 2)) volume :=
      integrableOn_const_ball m hr2 |u x - u y|
    have htri_int : r ^ n * |u x - u y| ≤
        (∫ z in ball x r, |u z - u x|) + (∫ z in ball y r, |u z - u y|) := by
      have h1 : (∫ _ in ball m (r / 2), |u x - u y|) ≤
          ∫ z in ball m (r / 2), (|u z - u x| + |u z - u y|) := by
        refine integral_mono hconst_int (hx_sub_int.add hy_sub_int) fun z => ?_
        dsimp only [Pi.add_apply]
        have : u x - u y = -(u z - u x) + (u z - u y) := by ring
        calc
          |u x - u y| = |-(u z - u x) + (u z - u y)| := by rw [this]
          _ ≤ |-(u z - u x)| + |u z - u y| := abs_add_le _ _
          _ = |u z - u x| + |u z - u y| := by rw [abs_neg]
      have hvol_m : (volume (ball m (r / 2))).toReal = r ^ n := by
        rw [volume_ball_vec_toReal m hr2]
        ring
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_m,
        integral_add hx_sub_int hy_sub_int] at h1
      have h2 : (∫ z in ball m (r / 2), |u z - u x|) ≤ ∫ z in ball x r, |u z - u x| :=
        setIntegral_mono_set hx_int (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall hsub_x)
      have h3 : (∫ z in ball m (r / 2), |u z - u y|) ≤ ∫ z in ball y r, |u z - u y| :=
        setIntegral_mono_set hy_int (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall hsub_y)
      linarith
    have hx_bound : ((2 * r) ^ n)⁻¹ * (∫ w in ball 0 r, |u (x + w) - u x|) ≤
        r * centeredMaximal q x :=
      centeredBallAvg_abs_sub_le_mul_centeredMaximal hu hB hq_le x hr0 hxy
    have hy_bound : ((2 * r) ^ n)⁻¹ * (∫ w in ball 0 r, |u (y + w) - u y|) ≤
        r * centeredMaximal q y :=
      centeredBallAvg_abs_sub_le_mul_centeredMaximal hu hB hq_le y hr0 hxy
    rw [setIntegral_ball_zero_add (fun z => |u z - u x|) x r] at hx_bound
    rw [setIntegral_ball_zero_add (fun z => |u z - u y|) y r] at hy_bound
    have hpow : (2 * r) ^ n = (2 : ℝ) ^ n * r ^ n := mul_pow 2 r n
    calc
      |u x - u y| = (2 : ℝ) ^ n * (((2 * r) ^ n)⁻¹ * (r ^ n * |u x - u y|)) := by
        rw [hpow]
        have hrn : r ^ n ≠ 0 := pow_ne_zero n hr0.ne'
        have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp
      _ ≤ (2 : ℝ) ^ n * (((2 * r) ^ n)⁻¹ *
            ((∫ z in ball x r, |u z - u x|) + (∫ z in ball y r, |u z - u y|))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htri_int (inv_nonneg.mpr (by positivity))) (by positivity)
      _ = (2 : ℝ) ^ n *
            (((2 * r) ^ n)⁻¹ * (∫ z in ball x r, |u z - u x|) +
             ((2 * r) ^ n)⁻¹ * (∫ z in ball y r, |u z - u y|)) := by ring
      _ ≤ (2 : ℝ) ^ n * (r * centeredMaximal q x + r * centeredMaximal q y) :=
        mul_le_mul_of_nonneg_left (add_le_add hx_bound hy_bound) (by positivity)
      _ = 2 ^ n * r * (centeredMaximal q x + centeredMaximal q y) := by ring

/-- **Global Lusin–Sobolev Inequality on the Flat Torus**:
For any smooth $1$-periodic function $u : \mathrm{Vec}\,n \to \mathbb{R}$ and any
$x, y \in \mathrm{Vec}\,n$:
$$|u(x) - u(y)| \le 2^n * \|x - y\| * (\mathrm{centeredMaximal}\,q\,x + \mathrm{centeredMaximal}\,q\,y).$$ -/
theorem lusin_sobolev_torus {n : ℕ} {u : Vec n → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hu_per : IsPeriodicOnSupercell 1 u)
    {B : ℝ} (hB : 0 ≤ B)
    (hq_le : ∀ z : Vec n, (∑ i : Fin n, |fderiv ℝ u z (Pi.single i (1 : ℝ))|) ≤ B)
    (x y : Vec n) :
    let q : Vec n → ℝ := fun z => ∑ i : Fin n, |fderiv ℝ u z (Pi.single i (1 : ℝ))|
    |u x - u y| ≤ 2 ^ n * ‖x - y‖ * (centeredMaximal q x + centeredMaximal q y) := by
  intro q
  rcases le_or_gt ‖x - y‖ 1 with hle | hgt
  · exact lusin_sobolev_of_norm_sub_le_one hu hB hq_le hle
  · -- Shift `y` by `z i = ⌊x i - y i⌋` so `‖x - (y + intShiftVecN 1 z)‖ ≤ 1 < ‖x - y‖`
    let z : Fin n → ℤ := fun i => ⌊x i - y i⌋
    let y' : Vec n := y + intShiftVecN 1 z
    have hnorm_le_one : ‖x - y'‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      have h1 : (⌊x i - y i⌋ : ℝ) ≤ x i - y i := Int.floor_le (x i - y i)
      have h2 : x i - y i < (⌊x i - y i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i - y i)
      change -1 ≤ x i - (y i + (z i : ℝ) * ((1 : ℕ) : ℝ)) ∧
        x i - (y i + (z i : ℝ) * ((1 : ℕ) : ℝ)) ≤ 1
      dsimp [z]
      push_cast
      constructor <;> linarith
    have hu_y' : u y' = u y :=
      _root_.GClosure.Foundations.IsPeriodicOnSupercell.add_intShiftVecN hu_per y z
    have hq_per : IsPeriodicOnSupercell 1 q := by
      intro w j
      dsimp [q]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hshift : u ∘ (id + fun _ : Vec n => Pi.single j ((1 : ℕ) : ℝ)) = u := by
        funext v; exact hu_per v j
      have hfderiv : fderiv ℝ u (w + Pi.single j ((1 : ℕ) : ℝ)) = fderiv ℝ u w := by
        have hcomp := fderiv_comp w (hu.differentiable (by simp) (w + Pi.single j ((1 : ℕ) : ℝ)))
          (differentiableAt_id.add (differentiableAt_const _))
        rw [hshift, fderiv_add differentiableAt_id (differentiableAt_const _),
          fderiv_id, fderiv_const_apply, add_zero, ContinuousLinearMap.comp_id] at hcomp
        exact hcomp.symm
      rw [hfderiv]
    have hg_per : IsPeriodicOnSupercell 1 (centeredMaximal q) :=
      isPeriodicOnSupercell_centeredMaximal hq_per
    have hg_y' : centeredMaximal q y' = centeredMaximal q y :=
      _root_.GClosure.Foundations.IsPeriodicOnSupercell.add_intShiftVecN hg_per y z
    have hclose : |u x - u y'| ≤ 2 ^ n * ‖x - y'‖ * (centeredMaximal q x + centeredMaximal q y') :=
      lusin_sobolev_of_norm_sub_le_one hu hB hq_le hnorm_le_one
    rw [hu_y', hg_y'] at hclose
    exact hclose.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnorm_le_one.trans hgt.le) (by positivity))
      (add_nonneg (centeredMaximal_nonneg q x) (centeredMaximal_nonneg q y)))

/-! ## 3. Periodic McShane Lipschitz Extension and Weak Gradient Construction -/

/-- Any continuous $1$-periodic function on `Vec n` is globally bounded in absolute value. -/
lemma exists_abs_le_of_continuous_periodic {n : ℕ} {f : Vec n → ℝ}
    (hf : Continuous f) (hper : IsPeriodicOnSupercell 1 f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Vec n, |f x| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Vec n) 1).bddAbove_image hf.abs.continuousOn
  refine ⟨max B₀ 0, le_max_right B₀ 0, fun x => ?_⟩
  let z : Fin n → ℤ := fun i => -⌊x i⌋
  let y : Vec n := x + intShiftVecN 1 z
  have hy_ball : y ∈ closedBall (0 : Vec n) 1 := by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have h1 : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le (x i)
    have h2 : x i < (⌊x i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i)
    change -1 ≤ x i + (z i : ℝ) * ((1 : ℕ) : ℝ) ∧
      x i + (z i : ℝ) * ((1 : ℕ) : ℝ) ≤ 1
    dsimp [z]
    push_cast
    constructor <;> linarith
  have hfy : f y = f x :=
    _root_.GClosure.Foundations.IsPeriodicOnSupercell.add_intShiftVecN hper x z
  rw [← hfy]
  exact (hB₀ (Set.mem_image_of_mem (fun w => |f w|) hy_ball)).trans (le_max_left B₀ 0)

/-- If $u : \mathrm{Vec}\,n \to \mathbb{R}$ is smooth and $1$-periodic, then its partial derivative
$x \mapsto \mathrm{fderiv}\,\mathbb{R}\,u\,x\,(\mathrm{Pi.single}\,i\,1)$ is smooth and $1$-periodic. -/
lemma isPeriodicOnSupercell_fderiv_apply {n : ℕ} {u : Vec n → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hu_per : IsPeriodicOnSupercell 1 u) (v : Vec n) :
    IsPeriodicOnSupercell 1 (fun x : Vec n => fderiv ℝ u x v) := by
  intro w j
  have hshift : u ∘ (id + fun _ : Vec n => Pi.single j ((1 : ℕ) : ℝ)) = u := by
    funext z; exact hu_per z j
  have hcomp := fderiv_comp w (hu.differentiable (by simp) (w + Pi.single j ((1 : ℕ) : ℝ)))
    (differentiableAt_id.add (differentiableAt_const _))
  rw [hshift, fderiv_add differentiableAt_id (differentiableAt_const _),
    fderiv_id, fderiv_const_apply, add_zero, ContinuousLinearMap.comp_id] at hcomp
  exact congrArg (fun L : Vec n →L[ℝ] ℝ => L v) hcomp.symm

/-- Any smooth $1$-periodic function on `Vec n` is globally Lipschitz. -/
lemma exists_lipschitzWith_of_contDiff_periodic {n : ℕ} {f : Vec n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hper : IsPeriodicOnSupercell 1 f) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  have hcont_norm : Continuous (fun x : Vec n => ‖fderiv ℝ f x‖) :=
    (hf.continuous_fderiv (by simp)).norm
  have hper_norm : IsPeriodicOnSupercell 1 (fun x : Vec n => ‖fderiv ℝ f x‖) := by
    intro w j
    have hshift : f ∘ (id + fun _ : Vec n => Pi.single j ((1 : ℕ) : ℝ)) = f := by
      funext z; exact hper z j
    have hcomp := fderiv_comp w (hf.differentiable (by simp) (w + Pi.single j ((1 : ℕ) : ℝ)))
      (differentiableAt_id.add (differentiableAt_const _))
    rw [hshift, fderiv_add differentiableAt_id (differentiableAt_const _),
      fderiv_id, fderiv_const_apply, add_zero, ContinuousLinearMap.comp_id] at hcomp
    exact congrArg norm hcomp.symm
  obtain ⟨B, hB0, hB⟩ := exists_abs_le_of_continuous_periodic hcont_norm hper_norm
  let B_nn : ℝ≥0 := ⟨B, hB0⟩
  refine ⟨B_nn, lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (le_abs_self _).trans (hB x)

/-- Monotonicity of `centeredBallAvg` and `centeredMaximal` under pointwise bounds. -/
lemma centeredMaximal_mono {n : ℕ} {q₁ q₂ : Vec n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hq₁_cont : Continuous q₁) (hq₂_cont : Continuous q₂)
    (hq₂_le : ∀ x, q₂ x ≤ B) (h_le : ∀ x, q₁ x ≤ q₂ x) (x : Vec n) :
    centeredMaximal q₁ x ≤ centeredMaximal q₂ x := by
  have : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  refine ciSup_le fun r => max_le (centeredMaximal_nonneg q₂ x) ?_
  have hr : 0 < r.1 := r.2.1
  have h1 : IntegrableOn (fun w => q₁ (x + w)) (ball 0 r.1) volume :=
    integrableOn_ball_vec (hq₁_cont.comp (continuous_const.add continuous_id)) 0 r.1
  have h2 : IntegrableOn (fun w => q₂ (x + w)) (ball 0 r.1) volume :=
    integrableOn_ball_vec (hq₂_cont.comp (continuous_const.add continuous_id)) 0 r.1
  have havg : centeredBallAvg q₁ r.1 x ≤ centeredBallAvg q₂ r.1 x := by
    unfold centeredBallAvg
    exact mul_le_mul_of_nonneg_left (integral_mono h1 h2 fun w => h_le (x + w))
      (inv_nonneg.mpr (by positivity))
  exact havg.trans (centeredBallAvg_le_centeredMaximal hB hq₂_le r.2.1 r.2.2 x)

/-- Pointwise approximation bound for normed mollification: if $f$ is locally integrable and
$|f(x - t) - f(x)| \le C$ ($C \ge 0$) for all $t \in \mathrm{ball}\,0\,\rho.\text{rOut}$, then
$|(\rho.\text{normed}\,\mathrm{volume} \star f)(x) - f(x)| \le C$. -/
lemma abs_normed_convolution_sub_le {n : ℕ} {f : Vec n → ℝ} (hf_loc : LocallyIntegrable f volume)
    (ρ : ContDiffBump (0 : Vec n)) (x : Vec n) {C : ℝ} (_hC : 0 ≤ C)
    (hdiff : ∀ t ∈ ball (0 : Vec n) ρ.rOut, |f (x - t) - f x| ≤ C) :
    |((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) - f x| ≤ C := by
  have hconv_ex : ConvolutionExistsAt (ρ.normed volume) f x
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hf_loc x
  have hconv_int : Integrable (fun t => ρ.normed volume t * f (x - t)) volume :=
    hconv_ex.integrable
  have hint_ρ : Integrable (ρ.normed volume) volume :=
    ρ.continuous_normed.integrable_of_hasCompactSupport ρ.hasCompactSupport_normed
  have hconst_eq : f x = ∫ t, ρ.normed volume t * f x := by
    rw [integral_mul_const, ρ.integral_normed, one_mul]
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub_int : ((∫ t, ρ.normed volume t * f (x - t)) - f x) =
      ∫ t, ρ.normed volume t * (f (x - t) - f x) := by
    conv_lhs => rw [hconst_eq]
    rw [← integral_sub hconv_int (hint_ρ.mul_const (f x))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.sub_apply]; ring
  rw [hsub_int, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdom : ∀ t : Vec n, ‖ρ.normed volume t * (f (x - t) - f x)‖ ≤ ρ.normed volume t * C := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ.nonneg_normed t)]
    by_cases ht : ρ.normed volume t = 0
    · simp [ht]
    · have ht_ball : t ∈ ball (0 : Vec n) ρ.rOut := by
        have ht_supp : t ∈ Function.support (ρ.normed volume) := Function.mem_support.mpr ht
        rwa [ρ.support_normed_eq] at ht_supp
      exact mul_le_mul_of_nonneg_left (hdiff t ht_ball) (ρ.nonneg_normed t)
  have hle := integral_mono
    ((hconv_int.sub (hint_ρ.mul_const (f x))).norm.congr
      (Eventually.of_forall fun t => by dsimp only [Pi.sub_apply]; rw [← mul_sub]))
    (hint_ρ.mul_const C) hdom
  rw [integral_mul_const, ρ.integral_normed, one_mul] at hle
  exact hle

/-- 1D Hilbert projection inequality onto $[-K, K]$: for any $s \in [-K, K]$ and any $t \in \mathbb{R}$,
setting $c = \max(-K, \min(K, t))$, we have $(t - c)^2 \le (t - s) * (t - c)$. -/
lemma sq_sub_clamp_le_mul {K s t : ℝ} (hs : |s| ≤ K) :
    let c := max (-K) (min K t)
    (t - c) ^ 2 ≤ (t - s) * (t - c) := by
  intro c
  rw [abs_le] at hs
  have hdiff : (t - c) ^ 2 - (t - s) * (t - c) = (s - c) * (t - c) := by ring
  suffices (s - c) * (t - c) ≤ 0 by linarith
  by_cases ht1 : t < -K
  · have hc : c = -K := max_eq_left (le_trans (min_le_right K t) ht1.le)
    rw [hc]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · push Not at ht1
    by_cases ht2 : t ≤ K
    · have hc : c = t := by
        dsimp [c]
        rw [min_eq_right ht2, max_eq_right ht1]
      rw [hc, sub_self, mul_zero]
    · push Not at ht2
      have hc : c = K := by
        dsimp [c]
        rw [min_eq_left ht2.le, max_eq_right (by linarith)]
      rw [hc]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- If a sequence $D_j$ satisfies $|D_j(x)| \le K$ on $Q = \mathrm{cube}\,n\,1$, converges weakly
in $L^2(Q)$ to $D_{\mathrm{lim}}$, and converges pointwise on a measurable set $U \subseteq \mathrm{Vec}\,n$
to a continuous bounded function $d_u$, then the representative
`D_final x := if x ∈ U then d_u x else max (-K) (min K (D_lim x))`
is a.e. equal to $D_{\mathrm{lim}}$ on $Q$. -/
lemma ae_eq_clamped_of_tendstoWeaklyL2OnN {n : ℕ} {K : ℝ} (_hK : 0 ≤ K)
    {DSeq : ℕ → Vec n → ℝ} {DLim du : Vec n → ℝ} {U : Set (Vec n)}
    [DecidablePred (· ∈ U)]
    (hU_meas : MeasurableSet U)
    (hDSeq_meas : ∀ j, AEStronglyMeasurable (DSeq j) (volume.restrict (cube n 1)))
    (hDSeq_bound : ∀ j x, |DSeq j x| ≤ K)
    (hDLim_lp2 : MemLp DLim 2 (volume.restrict (cube n 1)))
    (hdu_lp2 : MemLp du 2 (volume.restrict (cube n 1)))
    (hweak : GClosure.Compactness.TendstoWeaklyL2On (volume.restrict (cube n 1)) DSeq DLim)
    (hpt : ∀ x ∈ U, Tendsto (fun j => DSeq j x) atTop (𝓝 (du x))) :
    (fun x => if x ∈ U then du x else max (-K) (min K (DLim x)))
      =ᵐ[volume.restrict (cube n 1)] DLim := by
  let μ := volume.restrict (cube n 1)
  have hfin_cube : volume (cube n 1) ≠ ⊤ := by
    simpa using finite_volume_cube n 1
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin_cube
  -- Part 1: `max (-K) (min K (DLim x)) =ᵐ[μ] DLim x`
  let clamp : Vec n → ℝ := fun x => max (-K) (min K (DLim x))
  have hclamp_meas : AEStronglyMeasurable clamp μ :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hDLim_lp2.aestronglyMeasurable
  have hclamp_lp2 : MemLp clamp 2 μ := by
    refine MemLp.of_bound hclamp_meas K ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left (-K) _, max_le (by linarith) (min_le_left K _)⟩
  let g2 : Vec n → ℝ := fun x => DLim x - clamp x
  have hg2_lp2 : MemLp g2 2 μ := hDLim_lp2.sub hclamp_lp2
  have hg2_sq_int : Integrable (fun x => g2 x ^ 2) μ := by
    have hmul : Integrable (fun x => g2 x * g2 x) μ := hg2_lp2.integrable_mul hg2_lp2
    exact hmul.congr (Eventually.of_forall fun x => (sq (g2 x)).symm)
  have hDLim_g2_int : Integrable (fun x => DLim x * g2 x) μ :=
    hDLim_lp2.integrable_mul hg2_lp2
  have hDSeq_lp2 : ∀ j, MemLp (DSeq j) 2 μ := fun j =>
    MemLp.of_bound (hDSeq_meas j) K (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hDSeq_bound j x)
  have hDSeq_g2_int : ∀ j, Integrable (fun x => DSeq j x * g2 x) μ := fun j =>
    (hDSeq_lp2 j).integrable_mul hg2_lp2
  have hg2_sq_le : ∀ j, (∫ x, g2 x ^ 2 ∂μ) ≤
      (∫ x, DLim x * g2 x ∂μ) - (∫ x, DSeq j x * g2 x ∂μ) := by
    intro j
    rw [← integral_sub hDLim_g2_int (hDSeq_g2_int j)]
    refine integral_mono hg2_sq_int (hDLim_g2_int.sub (hDSeq_g2_int j)) fun x => ?_
    dsimp only [Pi.sub_apply, g2]
    have hproj := sq_sub_clamp_le_mul (t := DLim x) (hDSeq_bound j x)
    dsimp only at hproj
    linarith
  have hlim_zero : Tendsto (fun j => (∫ x, DLim x * g2 x ∂μ) - (∫ x, DSeq j x * g2 x ∂μ))
      atTop (𝓝 0) := by
    rw [← sub_self (∫ x, DLim x * g2 x ∂μ)]
    exact tendsto_const_nhds.sub (hweak g2 hg2_lp2)
  have hg2_sq_nonpos : (∫ x, g2 x ^ 2 ∂μ) ≤ 0 :=
    ge_of_tendsto hlim_zero (Eventually.of_forall hg2_sq_le)
  have hg2_sq_nonneg : 0 ≤ ∫ x, g2 x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (g2 x)
  have hg2_ae : ∀ᵐ x ∂μ, g2 x = 0 := by
    have h0 : (∫ x, g2 x ^ 2 ∂μ) = 0 := le_antisymm hg2_sq_nonpos hg2_sq_nonneg
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg (g2 x)) hg2_sq_int).mp h0
    filter_upwards [hae] with x hx
    exact sq_eq_zero_iff.mp hx
  -- Part 2: On `U`, `du x =ᵐ[μ] DLim x`
  let g1 : Vec n → ℝ := U.indicator (fun x => DLim x - du x)
  have hg1_lp2 : MemLp g1 2 μ := (hDLim_lp2.sub hdu_lp2).indicator hU_meas
  have hg1_int : Integrable g1 μ := hg1_lp2.integrable one_le_two
  have hdom_g1 : Integrable (fun x => K * ‖g1 x‖) μ := hg1_int.norm.const_mul K
  have h_dct : Tendsto (fun j => ∫ x, DSeq j x * g1 x ∂μ) atTop (𝓝 (∫ x, du x * g1 x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => K * ‖g1 x‖)
      (fun j => ((hDSeq_lp2 j).integrable_mul hg1_lp2).aestronglyMeasurable) hdom_g1
      (fun j => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hDSeq_bound j x) (norm_nonneg _)
    · by_cases hx : x ∈ U
      · exact (hpt x hx).mul tendsto_const_nhds
      · simp [g1, Set.indicator_of_notMem hx]
  have h_eq_lim : (∫ x, DLim x * g1 x ∂μ) = ∫ x, du x * g1 x ∂μ :=
    tendsto_nhds_unique (hweak g1 hg1_lp2) h_dct
  have hg1_sq_int : Integrable (fun x => g1 x ^ 2) μ := by
    have hmul : Integrable (fun x => g1 x * g1 x) μ := hg1_lp2.integrable_mul hg1_lp2
    exact hmul.congr (Eventually.of_forall fun x => (sq (g1 x)).symm)
  have hDLim_g1 : Integrable (fun x => DLim x * g1 x) μ := hDLim_lp2.integrable_mul hg1_lp2
  have hdu_g1 : Integrable (fun x => du x * g1 x) μ := hdu_lp2.integrable_mul hg1_lp2
  have hg1_sq_zero : (∫ x, g1 x ^ 2 ∂μ) = 0 := by
    have hsub := integral_sub hDLim_g1 hdu_g1
    rw [h_eq_lim, sub_self] at hsub
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.sub_apply, g1]
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx]; ring
    · simp only [Set.indicator_of_notMem hx]; ring
  have hg1_ae : ∀ᵐ x ∂μ, g1 x = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg (g1 x)) hg1_sq_int).mp hg1_sq_zero
    filter_upwards [hae] with x hx
    exact sq_eq_zero_iff.mp hx
  filter_upwards [hg1_ae, hg2_ae] with x hx1 hx2
  by_cases hx : x ∈ U
  · simp only [hx, ↓reduceIte]
    dsimp [g1] at hx1
    rw [Set.indicator_of_mem hx] at hx1
    linarith
  · simp only [hx, ↓reduceIte]
    dsimp [g2] at hx2
    linarith

set_option maxHeartbeats 800000 in
/-- **Scalar Torus Lipschitz Truncation (`exists_truncated_periodic_sobolev`)**:
Given a smooth $1$-periodic scalar function $u : \mathrm{Vec}\,n \to \mathbb{R}$ with weak gradient
$\nabla u$, a continuous $1$-periodic majorant $g : \mathrm{Vec}\,n \to \mathbb{R}$ of
`centeredMaximal q`, and a threshold $\Lambda > 0$ such that $U_\Lambda = \{x \mid g(x) < \Lambda\}$
is nonempty, there exist a $1$-periodic Lipschitz function $\zeta : \mathrm{Vec}\,n \to \mathbb{R}$
and a $1$-periodic vector field $D : \mathrm{Vec}\,n \to \mathrm{Vec}\,n$ such that:
1. `HasWeakGradientOn Set.univ ζ D`,
2. `∀ x, |ζ x| ≤ M_u + 2 ^ (n + 1) * Λ` (globally bounded),
3. `∀ x i, |D x i| ≤ 2 ^ (n + 1) * Λ` (globally bounded slope), and
4. `∀ x, g x < Λ → ∀ i, D x i = fderiv ℝ u x (basisVec i)` (exact gradient agreement on $U_\Lambda$). -/
theorem exists_truncated_periodic_sobolev {n : ℕ} {u : Vec n → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hu_per : IsPeriodicOnSupercell 1 u)
    (hu_wk : HasWeakGradientOn Set.univ u (fun x i => fderiv ℝ u x (basisVec i)))
    {g : Vec n → ℝ} (hg_cont : Continuous g) (hg_per : IsPeriodicOnSupercell 1 g)
    (hq_le_g : ∀ x, centeredMaximal
      (fun z => ∑ i : Fin n, |fderiv ℝ u z (Pi.single i (1 : ℝ))|) x ≤ g x)
    {Λ : ℝ} (hΛ : 0 < Λ) (hU_ne : {x : Vec n | g x < Λ}.Nonempty) :
    ∃ (ζ : Vec n → ℝ) (D : Vec n → Vec n) (M_ζ : ℝ),
      IsPeriodicOnSupercell 1 ζ ∧
      (∀ i, IsPeriodicOnSupercell 1 (fun x => D x i)) ∧
      AEStronglyMeasurable ζ (volume.restrict (cube n 1)) ∧
      (∀ i, AEStronglyMeasurable (fun x => D x i) (volume.restrict (cube n 1))) ∧
      HasWeakGradientOn Set.univ ζ D ∧
      (∀ x, |ζ x| ≤ M_ζ) ∧
      (∀ x y, |ζ x - ζ y| ≤ 2 ^ (n + 1) * Λ * ‖x - y‖) ∧
      (∀ x i, |D x i| ≤ 2 ^ (n + 1) * Λ) ∧
      (∀ x, g x < Λ → ∀ i, D x i = fderiv ℝ u x (basisVec i)) := by
  classical
  let q : Vec n → ℝ := fun z => ∑ i : Fin n, |fderiv ℝ u z (Pi.single i (1 : ℝ))|
  have hq_cont : Continuous q :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).abs
  have hq_per : IsPeriodicOnSupercell 1 q := by
    intro w j
    dsimp [q]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := isPeriodicOnSupercell_fderiv_apply hu hu_per (Pi.single i (1 : ℝ)) w j
    dsimp only at h
    rw [h]
  obtain ⟨B_q, hBq0, hBq⟩ := exists_abs_le_of_continuous_periodic hq_cont hq_per
  have hq_le_Bq : ∀ z, q z ≤ B_q := fun z => (le_abs_self _).trans (hBq z)
  obtain ⟨M_u, hMu0, hMu⟩ := exists_abs_le_of_continuous_periodic hu.continuous hu_per
  let G : Set (Vec n) := {x : Vec n | g x ≤ Λ}
  let U : Set (Vec n) := {x : Vec n | g x < Λ}
  have hU_open : IsOpen U := isOpen_lt hg_cont continuous_const
  have hU_sub_G : U ⊆ G := fun x hx => le_of_lt (show g x < Λ from hx)
  have hG_ne : Nonempty G := by
    rcases hU_ne with ⟨x₀, hx₀⟩
    exact ⟨⟨x₀, hU_sub_G hx₀⟩⟩
  let K : ℝ := (2 : ℝ) ^ (n + 1) * Λ
  have hK_pos : 0 < K := by positivity
  let K_nn : ℝ≥0 := ⟨K, hK_pos.le⟩
  -- Define the McShane extension `ζ` from `G`
  let ζ : Vec n → ℝ := fun x => ⨅ y : G, (u y.1 + K * ‖x - y.1‖)
  have hbdd_ζ : ∀ x : Vec n, BddBelow (Set.range fun y : G => u y.1 + K * ‖x - y.1‖) := by
    intro x
    refine ⟨-M_u, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 : -M_u ≤ u y.1 := (abs_le.mp (hMu y.1)).1
    have h2 : 0 ≤ K * ‖x - y.1‖ := mul_nonneg hK_pos.le (norm_nonneg _)
    linarith
  -- 1. `ζ` agrees with `u` on `G`
  have hζ_eq_u : ∀ x ∈ G, ζ x = u x := by
    intro x hx
    apply le_antisymm
    · have hle := ciInf_le (hbdd_ζ x) ⟨x, hx⟩
      simpa using hle
    · refine le_ciInf fun (y : G) => ?_
      have hls := lusin_sobolev_torus hu hu_per hBq0 hq_le_Bq x y.1
      have hg_x : centeredMaximal q x ≤ Λ := (hq_le_g x).trans hx
      have hg_y : centeredMaximal q y.1 ≤ Λ := (hq_le_g y.1).trans y.2
      have hdiff : |u x - u y.1| ≤ K * ‖x - y.1‖ := by
        calc
          |u x - u y.1| ≤ 2 ^ n * ‖x - y.1‖ * (centeredMaximal q x + centeredMaximal q y.1) := hls
          _ ≤ 2 ^ n * ‖x - y.1‖ * (Λ + Λ) :=
            mul_le_mul_of_nonneg_left (add_le_add hg_x hg_y) (by positivity)
          _ = K * ‖x - y.1‖ := by dsimp [K]; ring
      linarith [(abs_le.mp hdiff).2]
  -- 2. `ζ` is `K`-Lipschitz on `Vec n`
  have hζ_lip : LipschitzWith K_nn ζ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    change dist (ζ x₁) (ζ x₂) ≤ K * dist x₁ x₂
    rw [Real.dist_eq, abs_le]
    have hsub : ∀ a b : Vec n, ζ a - ζ b ≤ K * dist a b := by
      intro a b
      have hb_le : ζ a - K * dist a b ≤ ζ b := by
        refine le_ciInf fun (y : G) => ?_
        have h1 : ζ a ≤ u y.1 + K * ‖a - y.1‖ := ciInf_le (hbdd_ζ a) y
        have htri : ‖a - y.1‖ ≤ ‖b - y.1‖ + dist a b := by
          rw [dist_eq_norm]
          simpa using norm_add_le (b - y.1) (a - b)
        have h2 : ζ a ≤ (u y.1 + K * ‖b - y.1‖) + K * dist a b := by
          have hmul := mul_le_mul_of_nonneg_left htri hK_pos.le
          linarith
        linarith
      linarith
    constructor
    · have h := hsub x₂ x₁
      rw [dist_comm] at h
      linarith
    · exact hsub x₁ x₂
  -- 3. `ζ` is `1`-periodic on `Vec n`
  have hζ_per : IsPeriodicOnSupercell 1 ζ := by
    intro x i
    apply le_antisymm
    · refine le_ciInf fun y => ?_
      have hy_shift : y.1 + Pi.single i ((1 : ℕ) : ℝ) ∈ G := by
        change g (y.1 + Pi.single i ((1 : ℕ) : ℝ)) ≤ Λ
        rw [hg_per y.1 i]
        exact y.2
      have hle := ciInf_le (hbdd_ζ (x + Pi.single i ((1 : ℕ) : ℝ)))
        ⟨y.1 + Pi.single i ((1 : ℕ) : ℝ), hy_shift⟩
      dsimp only at hle
      have hsub_eq : (x + Pi.single i ((1 : ℕ) : ℝ)) - (y.1 + Pi.single i ((1 : ℕ) : ℝ)) =
          x - y.1 := by abel
      rw [hu_per y.1 i, hsub_eq] at hle
      exact hle
    · refine le_ciInf fun y => ?_
      let m : Fin n → ℤ := -Pi.single i 1
      have hm_eq : intShiftVecN 1 m = -Pi.single i ((1 : ℕ) : ℝ) := by
        ext j; by_cases hj : j = i <;> simp [intShiftVecN, m, hj]
      have hy_shift : y.1 + intShiftVecN 1 m ∈ G := by
        change g (y.1 + intShiftVecN 1 m) ≤ Λ
        rw [_root_.GClosure.Foundations.IsPeriodicOnSupercell.add_intShiftVecN hg_per y.1 m]
        exact y.2
      have hle := ciInf_le (hbdd_ζ x) ⟨y.1 + intShiftVecN 1 m, hy_shift⟩
      dsimp only at hle
      have hsub_eq : x - (y.1 + intShiftVecN 1 m) =
          (x + Pi.single i ((1 : ℕ) : ℝ)) - y.1 := by
        rw [hm_eq]; abel
      rw [_root_.GClosure.Foundations.IsPeriodicOnSupercell.add_intShiftVecN hu_per y.1 m,
        hsub_eq] at hle
      exact hle
  -- 4. `ζ` is globally bounded
  obtain ⟨M_ζ, hMζ0, hMζ⟩ := exists_abs_le_of_continuous_periodic hζ_lip.continuous hζ_per
  -- 5. Mollify `ζ` to construct its weak gradient `D`
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  let ρ : ℕ → ContDiffBump (0 : Vec n) := fun j => EllipticPdes.mollifier hδ j
  have hζ_loc : LocallyIntegrable ζ volume := hζ_lip.continuous.locallyIntegrable
  have hu_loc : LocallyIntegrable u volume := hu.continuous.locallyIntegrable
  let ζSeq : ℕ → Vec n → ℝ :=
    fun j => (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ
  let DSeq : ℕ → Fin n → Vec n → ℝ :=
    fun j i x => fderiv ℝ (ζSeq j) x (basisVec i)
  have hζSeq_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ζSeq j) :=
    fun j => HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ j).hasCompactSupport_normed (ρ j).contDiff_normed hζ_loc
  have hζSeq_per : ∀ j, IsPeriodicOnSupercell 1 (ζSeq j) := by
    intro j x i
    dsimp [ζSeq]
    rw [convolution_def, convolution_def]
    congr 1 with t
    have hshift : x + Pi.single i ((1 : ℕ) : ℝ) - t = (x - t) + Pi.single i ((1 : ℕ) : ℝ) := by abel
    rw [hshift, hζ_per (x - t) i]
  have hDSeq_per : ∀ j i, IsPeriodicOnSupercell 1 (DSeq j i) :=
    fun j i => isPeriodicOnSupercell_fderiv_apply (hζSeq_smooth j) (hζSeq_per j) (basisVec i)
  have hDSeq_cont : ∀ j i, Continuous (DSeq j i) :=
    fun j i => ((hζSeq_smooth j).continuous_fderiv (by simp)).clm_apply continuous_const
  -- `ζSeq j` is `K`-Lipschitz, so `|DSeq j i x| ≤ K` everywhere
  have hζSeq_lip : ∀ j, LipschitzWith K_nn (ζSeq j) := by
    intro j
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (ζSeq j x) (ζSeq j y) ≤ K * dist x y
    rw [Real.dist_eq]
    have hconv_x : ConvolutionExistsAt ((ρ j).normed volume) ζ x
        (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      (ρ j).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (ρ j).continuous_normed hζ_loc x
    have hconv_y : ConvolutionExistsAt ((ρ j).normed volume) ζ y
        (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      (ρ j).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (ρ j).continuous_normed hζ_loc y
    have hconv_x_int : Integrable (fun t => (ρ j).normed volume t * ζ (x - t)) volume :=
      hconv_x.integrable
    have hconv_y_int : Integrable (fun t => (ρ j).normed volume t * ζ (y - t)) volume :=
      hconv_y.integrable
    have hint_ρ : Integrable ((ρ j).normed volume) volume :=
      (ρ j).continuous_normed.integrable_of_hasCompactSupport (ρ j).hasCompactSupport_normed
    dsimp [ζSeq]
    rw [convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub hconv_x_int hconv_y_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle := integral_mono (hconv_x_int.sub hconv_y_int).norm
      (hint_ρ.mul_const (K * dist x y)) fun t => by
        dsimp only [Pi.sub_apply]
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρ j).nonneg_normed t)]
        have hd := lipschitzWith_iff_dist_le_mul.mp hζ_lip (x - t) (y - t)
        rw [Real.dist_eq, dist_sub_right] at hd
        exact mul_le_mul_of_nonneg_left hd ((ρ j).nonneg_normed t)
    rw [integral_mul_const, (ρ j).integral_normed, one_mul] at hle
    exact hle
  have hDSeq_bound : ∀ j i x, |DSeq j i x| ≤ K := by
    intro j i x
    have hfnorm : ‖fderiv ℝ (ζSeq j) x‖ ≤ K :=
      norm_fderiv_le_of_lipschitz ℝ (hζSeq_lip j)
    have hbi : ‖basisVec (d := n) i‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro l
      by_cases hl : l = i <;> simp [basisVec, hl]
    rw [← Real.norm_eq_abs]
    calc
      ‖fderiv ℝ (ζSeq j) x (basisVec i)‖ ≤ ‖fderiv ℝ (ζSeq j) x‖ * ‖basisVec i‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * 1 := mul_le_mul hfnorm hbi (norm_nonneg _) hK_pos.le
      _ = K := mul_one K
  -- Pointwise convergence `DSeq j i x → fderiv ℝ u x (basisVec i)` on `U`
  have hDSeq_pt_on_U : ∀ i x, x ∈ U →
      Tendsto (fun j => DSeq j i x) atTop (𝓝 (fderiv ℝ u x (basisVec i))) := by
    intro i x hx
    let du_i : Vec n → ℝ := fun z => fderiv ℝ u z (basisVec i)
    have hdu_smooth : ContDiff ℝ (⊤ : ℕ∞) du_i :=
      ((hu.fderiv_right le_rfl).clm_apply contDiff_const)
    have hdu_per : IsPeriodicOnSupercell 1 du_i :=
      isPeriodicOnSupercell_fderiv_apply hu hu_per (basisVec i)
    obtain ⟨L_du, hL_du⟩ := exists_lipschitzWith_of_contDiff_periodic hdu_smooth hdu_per
    have hdu_loc : LocallyIntegrable du_i volume := hdu_smooth.continuous.locallyIntegrable
    obtain ⟨δ_x, hδ_x, hball_U⟩ := Metric.isOpen_iff.mp hU_open x hx
    -- For `(ρ j).rOut < δ_x / 2`, `DSeq j i x = ((ρ j).normed volume ⋆ du_i) x`
    have hrOut_tendsto : Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0) :=
      EllipticPdes.tendsto_rOut_mollifier hδ
    have hev_rOut : ∀ᶠ j in atTop, (ρ j).rOut < δ_x / 2 :=
      hrOut_tendsto.eventually (gt_mem_nhds (half_pos hδ_x))
    have hev_eq : (fun j => (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] du_i) x))
        =ᶠ[atTop] (fun j => DSeq j i x) := by
      filter_upwards [hev_rOut] with j hj
      symm
      let uSeq_j : Vec n → ℝ := (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
      have heq_ball : ∀ z ∈ ball x (δ_x / 2), ζSeq j z = uSeq_j z := by
        intro z hz
        dsimp [ζSeq, uSeq_j]
        rw [convolution_def, convolution_def]
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : (ρ j).normed volume t = 0
        · simp [ht]
        · have ht_ball : t ∈ ball (0 : Vec n) (ρ j).rOut := by
            have ht_supp : t ∈ Function.support ((ρ j).normed volume) := Function.mem_support.mpr ht
            rwa [(ρ j).support_normed_eq] at ht_supp
          have hzt_U : z - t ∈ U := by
            apply hball_U
            rw [mem_ball, dist_eq_norm] at hz ht_ball ⊢
            rw [sub_zero] at ht_ball
            have hdecomp : z - t - x = (z - x) - t := by abel
            rw [hdecomp]
            calc
              ‖(z - x) - t‖ ≤ ‖z - x‖ + ‖t‖ := norm_sub_le _ _
              _ < δ_x / 2 + (ρ j).rOut := add_lt_add hz ht_ball
              _ < δ_x / 2 + δ_x / 2 := add_lt_add_right hj (δ_x / 2)
              _ = δ_x := add_halves δ_x
          simp [hζ_eq_u (z - t) (hU_sub_G hzt_U)]
      have heq_nhds : ζSeq j =ᶠ[𝓝 x] uSeq_j :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ_x))) heq_ball
      dsimp [DSeq]
      rw [heq_nhds.fderiv_eq]
      -- Now identify `fderiv ℝ uSeq_j x (basisVec i)` with `((ρ j).normed volume ⋆ du_i) x`
      have hρd : ∀ k : ℕ∞, ContDiff ℝ k ((ρ j).normed volume) := fun _ => (ρ j).contDiff_normed
      have hρ_supp : HasCompactSupport ((ρ j).normed volume) := (ρ j).hasCompactSupport_normed
      let L₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
      have hderiv : HasFDerivAt uSeq_j
          (convolution (fderiv ℝ ((ρ j).normed volume)) u (L₀.precompL (Vec n)) volume x) x :=
        hρ_supp.hasFDerivAt_convolution_left L₀ (hρd 1) hu_loc x
      rw [hderiv.fderiv]
      have hdρ_supp : HasCompactSupport (fderiv ℝ ((ρ j).normed volume)) := hρ_supp.fderiv ℝ
      have hdρ_cont : Continuous (fderiv ℝ ((ρ j).normed volume)) :=
        (hρd 1).continuous_fderiv one_ne_zero
      have hconv_ex : ConvolutionExistsAt (fderiv ℝ ((ρ j).normed volume)) u x
          (L₀.precompL (Vec n)) volume :=
        hdρ_supp.convolutionExists_left (L₀.precompL (Vec n)) hdρ_cont hu_loc x
      rw [convolution_def, ContinuousLinearMap.integral_apply hconv_ex.integrable]
      simp only [ContinuousLinearMap.precompL_apply, L₀, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hself := integral_sub_left_eq_self
        (fun t => (fderiv ℝ ((ρ j).normed volume) t) (basisVec i) * u (x - t)) volume x
      simp only [sub_sub_cancel] at hself
      rw [← hself]
      let ψ : Vec n → ℝ := fun t => (ρ j).normed volume (x - t)
      have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := (hρd ⊤).comp (contDiff_const.sub contDiff_id)
      have hψ_supp : HasCompactSupport ψ :=
        (isCompact_closedBall x (ρ j).rOut).of_isClosed_subset (isClosed_tsupport ψ)
          (EllipticPdes.tsupport_normed_sub_subset (ρ j) x)
      have hψ_d : ∀ t, (fderiv ℝ ψ t) (basisVec i) =
          -(fderiv ℝ ((ρ j).normed volume) (x - t)) (basisVec i) := by
        intro t
        have h : HasFDerivAt ψ
            ((fderiv ℝ ((ρ j).normed volume) (x - t)).comp (-ContinuousLinearMap.id ℝ (Vec n))) t :=
          ((hρd 1).differentiable one_ne_zero (x - t)).hasFDerivAt.comp t
            ((hasFDerivAt_id t).const_sub x)
        rw [h.fderiv]
        simp
      have hR : (∫ t, (fderiv ℝ ((ρ j).normed volume) (x - t)) (basisVec i) * u t) =
          -∫ t, u t * (fderiv ℝ ψ t) (basisVec i) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [hψ_d t]; ring
      have hL_eq : (((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] du_i) x) =
          ∫ t, du_i t * ψ t := by
        rw [convolution_def]
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        have hselfD := integral_sub_left_eq_self
          (fun t => (ρ j).normed volume t * du_i (x - t)) volume x
        simp only [sub_sub_cancel] at hselfD
        rw [← hselfD]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [ψ]; ring
      have hwk := hu_wk i ψ hψ_smooth hψ_supp (Set.subset_univ _)
      rw [setIntegral_univ, setIntegral_univ] at hwk
      rw [hR, hL_eq, hwk, neg_neg]
    refine Tendsto.congr' hev_eq ?_
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa using hrOut_tendsto.const_mul (L_du : ℝ))
    rw [Real.norm_eq_abs]
    refine abs_normed_convolution_sub_le hdu_loc (ρ j) x
      (mul_nonneg L_du.2 (ρ j).rOut_pos.le) (fun t ht => ?_)
    have hd := lipschitzWith_iff_dist_le_mul.mp hL_du (x - t) x
    rw [Real.dist_eq, dist_eq_norm, show x - t - x = -t by abel, norm_neg] at hd
    have ht_lt : ‖t‖ < (ρ j).rOut := by simpa [mem_ball, dist_zero_right] using ht
    exact hd.trans (mul_le_mul_of_nonneg_left ht_lt.le L_du.2)
  -- 6. Weak-L² compactness for each coordinate `i : Fin n`
  let μ := volume.restrict (cube n 1)
  have hfin_cube : volume (cube n 1) ≠ ⊤ := by
    simpa using finite_volume_cube n 1
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin_cube
  have hDSeq_lp2 : ∀ i j, MemLp (DSeq j i) 2 μ := fun i j =>
    MemLp.of_bound (hDSeq_cont j i).aestronglyMeasurable K (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hDSeq_bound j i x)
  have hDSeq_sq_le : ∀ i j, ∫ x, (DSeq j i x) ^ 2 ∂μ ≤ K ^ 2 := by
    intro i j
    have hsq_int : Integrable (fun x => (DSeq j i x) ^ 2) μ := by
      have hmul : Integrable (fun x => DSeq j i x * DSeq j i x) μ :=
        (hDSeq_lp2 i j).integrable_mul (hDSeq_lp2 i j)
      exact hmul.congr (Eventually.of_forall fun x => (sq (DSeq j i x)).symm)
    have hle := integral_mono hsq_int (integrable_const (K ^ 2)) fun x => by
      dsimp only
      exact sq_le_sq.mpr (by rw [abs_of_pos hK_pos]; exact hDSeq_bound j i x)
    have hvol : (μ Set.univ).toReal = 1 := by
      change (volume.restrict (cube n 1) Set.univ).toReal = 1
      rw [Measure.restrict_apply_univ]
      have h1 : volume (cube n (1 : ℝ)) = 1 := by
        simpa using volume_supercellOpen n (zero_le_one : (0 : ℝ) ≤ 1)
      rw [h1, ENNReal.toReal_one]
    rw [integral_const, smul_eq_mul, Measure.real, hvol, one_mul] at hle
    exact hle
  have hζSeq_lp2 : ∀ j, MemLp (ζSeq j) 2 μ := by
    intro j
    obtain ⟨M_j, _, hMj⟩ := exists_abs_le_of_continuous_periodic (hζSeq_smooth j).continuous (hζSeq_per j)
    exact MemLp.of_bound (hζSeq_smooth j).continuous.aestronglyMeasurable M_j
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hMj x)
  have hζ_lp2 : MemLp ζ 2 μ :=
    MemLp.of_bound hζ_lip.continuous.aestronglyMeasurable M_ζ
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hMζ x)
  have hζSeq_unif : ∀ j x, |ζSeq j x - ζ x| ≤ K * (ρ j).rOut := by
    intro j x
    refine abs_normed_convolution_sub_le hζ_loc (ρ j) x
      (mul_nonneg hK_pos.le (ρ j).rOut_pos.le) (fun t ht => ?_)
    have hd := lipschitzWith_iff_dist_le_mul.mp hζ_lip (x - t) x
    rw [Real.dist_eq, dist_eq_norm, show x - t - x = -t by abel, norm_neg] at hd
    have ht_lt : ‖t‖ < (ρ j).rOut := by simpa [mem_ball, dist_zero_right] using ht
    exact hd.trans (mul_le_mul_of_nonneg_left ht_lt.le hK_pos.le)
  have hζSeq_weak : GClosure.Compactness.TendstoWeaklyL2On μ ζSeq ζ := by
    intro w hw
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hw_int : Integrable w μ := hw.integrable one_le_two
    have hrOut_tendsto : Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0) :=
      EllipticPdes.tendsto_rOut_mollifier hδ
    have hrOut_lim : Tendsto (fun j => (K * (ρ j).rOut) * ∫ x, ‖w x‖ ∂μ) atTop (𝓝 0) := by
      simpa using (hrOut_tendsto.const_mul K).mul_const (∫ x, ‖w x‖ ∂μ)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hrOut_lim
    have h1 : Integrable (fun x => ζSeq j x * w x) μ := (hζSeq_lp2 j).integrable_mul hw
    have h2 : Integrable (fun x => ζ x * w x) μ := hζ_lp2.integrable_mul hw
    rw [← integral_sub h1 h2]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (h1.sub h2).norm
      (hw_int.norm.const_mul (K * (ρ j).rOut)) fun x => ?_
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hζSeq_unif j x) (norm_nonneg _)
  have hex_i : ∀ i : Fin n, ∃ (Di : Vec n → ℝ),
      IsPeriodicOnSupercell 1 Di ∧
      AEStronglyMeasurable Di μ ∧
      (∀ x, |Di x| ≤ K) ∧
      (∀ x ∈ U, Di x = fderiv ℝ u x (basisVec i)) ∧
      HasWeakPartialDerivOn Set.univ i ζ Di := by
    intro i
    let du_i : Vec n → ℝ := fun z => fderiv ℝ u z (basisVec i)
    have hdu_i_cont : Continuous du_i :=
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hdu_i_per : IsPeriodicOnSupercell 1 du_i :=
      isPeriodicOnSupercell_fderiv_apply hu hu_per (basisVec i)
    obtain ⟨B_du, _, hB_du⟩ := exists_abs_le_of_continuous_periodic hdu_i_cont hdu_i_per
    have hdu_i_lp2 : MemLp du_i 2 μ :=
      MemLp.of_bound hdu_i_cont.aestronglyMeasurable B_du
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB_du x)
    have hdu_i_bound_U : ∀ x ∈ U, |du_i x| ≤ K := fun x hx =>
      le_of_tendsto ((hDSeq_pt_on_U i x hx).abs)
        (Eventually.of_forall fun j => hDSeq_bound j i x)
    obtain ⟨σ, DLim_raw, hσ_mono, hDLim_lp2, _, hweak⟩ :=
      GClosure.Compactness.exists_weakL2_subseq_of_bounded μ
        (fun j => hDSeq_lp2 i j) (sq_nonneg K) (fun j => hDSeq_sq_le i j)
    let D_cell : Vec n → ℝ := fun x =>
      if x ∈ U then du_i x else max (-K) (min K (DLim_raw x))
    have hD_cell_ae : D_cell =ᵐ[μ] DLim_raw :=
      ae_eq_clamped_of_tendstoWeaklyL2OnN hK_pos.le hU_open.measurableSet
        (fun j => (hDSeq_cont (σ j) i).aestronglyMeasurable)
        (fun j x => hDSeq_bound (σ j) i x) hDLim_lp2 hdu_i_lp2 hweak
        (fun x hx => (hDSeq_pt_on_U i x hx).comp hσ_mono.tendsto_atTop)
    have hD_cell_bound : ∀ x, |D_cell x| ≤ K := by
      intro x
      dsimp [D_cell]
      split_ifs with hx
      · exact hdu_i_bound_U x hx
      · rw [abs_le]
        exact ⟨le_max_left (-K) _, max_le (by linarith) (min_le_left K _)⟩
    let Di : Vec n → ℝ := periodizeSupercellN n 1 D_cell
    have hDi_per : IsPeriodicOnSupercell 1 Di :=
      isPeriodicOnSupercell_periodizeSupercellN (le_refl 1) D_cell
    have hDi_ae_cell : Di =ᵐ[μ] D_cell := by
      filter_upwards [(ae_restrict_iff' (measurableSet_supercellOpen n 1)).mpr
        (Eventually.of_forall fun x hx => hx)] with x hx
      have hmod : modSupercellN n 1 x = x := by
        ext l
        have hxl : x l ∈ Set.Ico (0 : ℝ) ((1 : ℕ) : ℝ) := by
          simpa using (⟨(hx l).1.le, (hx l).2⟩ : x l ∈ Set.Ico (0 : ℝ) 1)
        exact modPeriod1D_eq_self hxl
      dsimp [Di, periodizeSupercellN]
      rw [hmod]
    have hDi_ae_raw : Di =ᵐ[μ] DLim_raw := hDi_ae_cell.trans hD_cell_ae
    have hDi_meas : AEStronglyMeasurable Di μ :=
      hDLim_lp2.aestronglyMeasurable.congr hDi_ae_raw.symm
    have hDi_lp2 : MemLp Di 2 μ := hDLim_lp2.ae_eq hDi_ae_raw.symm
    have hDi_bound : ∀ x, |Di x| ≤ K := fun x => hD_cell_bound (modSupercellN n 1 x)
    have hDi_eq_on_U : ∀ x ∈ U, Di x = du_i x := by
      intro x hx
      let m : Fin n → ℤ := fun l => -⌊x l⌋
      have hmod_eq : modSupercellN n 1 x = x + intShiftVecN 1 m := by
        ext l
        dsimp [modSupercellN, modPeriod1D, intShiftVecN, m]
        push_cast
        ring_nf
      have hmod_U : modSupercellN n 1 x ∈ U := by
        change g (modSupercellN n 1 x) < Λ
        rw [hmod_eq,
          _root_.GClosure.Foundations.IsPeriodicOnSupercell.add_intShiftVecN hg_per x m]
        exact hx
      dsimp [Di, periodizeSupercellN, D_cell]
      simp only [hmod_U, ↓reduceIte]
      rw [hmod_eq,
        _root_.GClosure.Foundations.IsPeriodicOnSupercell.add_intShiftVecN hdu_i_per x m]
    have hDi_weak : GClosure.Compactness.TendstoWeaklyL2On μ (fun j => DSeq (σ j) i) Di := by
      intro w hw
      have hcongr : (∫ x, DLim_raw x * w x ∂μ) = ∫ x, Di x * w x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hDi_ae_raw] with x hx
        rw [hx]
      rw [← hcongr]
      exact hweak w hw
    -- Prove `HasWeakPartialDerivOn Set.univ i ζ Di` via periodic folding
    have hDi_wk : HasWeakPartialDerivOn Set.univ i ζ Di := by
      intro φ hφ hφc _
      rw [setIntegral_univ, setIntegral_univ]
      obtain ⟨N, hN⟩ := exists_subset_periodicBoxN_of_isCompact (le_refl 1) hφc.isCompact
      have hdφ_cont : Continuous (fun x => (fderiv ℝ φ x) (basisVec i)) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hdφ_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) (basisVec i)) :=
        hφc.fderiv_apply (𝕜 := ℝ) (basisVec i)
      have hdφ_sub : tsupport (fun x => (fderiv ℝ φ x) (basisVec i)) ⊆ periodicBoxN n 1 N :=
        (tsupport_fderiv_apply_subset ℝ (basisVec i)).trans hN
      let Ψ : Vec n → ℝ := fun y => ∑ m ∈ cellIndexFinsetN n N, φ (y + intShiftVecN 1 m)
      let Ψi : Vec n → ℝ := fun y =>
        ∑ m ∈ cellIndexFinsetN n N, (fderiv ℝ φ (y + intShiftVecN 1 m)) (basisVec i)
      have hΨ_cont : Continuous Ψ :=
        continuous_finsetSum _ fun m _ => hφ.continuous.comp (continuous_id.add continuous_const)
      have hΨi_cont : Continuous Ψi :=
        continuous_finsetSum _ fun m _ => hdφ_cont.comp (continuous_id.add continuous_const)
      obtain ⟨C_Ψ, hC_Ψ⟩ := (isCompact_Icc (a := (0 : Vec n)) (b := fun _ => (1 : ℝ)) |>.image hΨ_cont).isBounded.exists_norm_le
      obtain ⟨C_Ψi, hC_Ψi⟩ := (isCompact_Icc (a := (0 : Vec n)) (b := fun _ => (1 : ℝ)) |>.image hΨi_cont).isBounded.exists_norm_le
      have hcell_sub : cube n 1 ⊆ Set.Icc (0 : Vec n) (fun _ => (1 : ℝ)) :=
        fun y hy => ⟨fun l => (hy l).1.le, fun l => (hy l).2.le⟩
      have hΨ_lp : MemLp Ψ 2 μ :=
        MemLp.of_bound hΨ_cont.aestronglyMeasurable.restrict C_Ψ
          ((ae_restrict_iff' (measurableSet_supercellOpen n 1)).mpr
            (Eventually.of_forall fun y hy => hC_Ψ (Ψ y) ⟨y, hcell_sub hy, rfl⟩))
      have hΨi_lp : MemLp Ψi 2 μ :=
        MemLp.of_bound hΨi_cont.aestronglyMeasurable.restrict C_Ψi
          ((ae_restrict_iff' (measurableSet_supercellOpen n 1)).mpr
            (Eventually.of_forall fun y hy => hC_Ψi (Ψi y) ⟨y, hcell_sub hy, rfl⟩))
      have hcube1_eq : cube n ((1 : ℕ) : ℝ) = cube n 1 := by simp
      have hk_id : ∀ k : ℕ,
          (∫ y in cube n 1, ζSeq (σ k) y * Ψi y) =
            -(∫ y in cube n 1, DSeq (σ k) i y * Ψ y) := by
        intro k
        have hζk_int : IntegrableOn (ζSeq (σ k)) (cube n (1 : ℕ)) volume := by
          rw [hcube1_eq]
          exact (hζSeq_lp2 (σ k)).integrable one_le_two
        have hDk_int : IntegrableOn (DSeq (σ k) i) (cube n (1 : ℕ)) volume := by
          rw [hcube1_eq]
          exact (hDSeq_lp2 i (σ k)).integrable one_le_two
        have hlhs := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN (le_refl 1) N
          hζk_int (hζSeq_per (σ k)) hdφ_cont hdφ_supp hdφ_sub
        have hrhs := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN (le_refl 1) N
          hDk_int (hDSeq_per (σ k) i) hφ.continuous hφc hN
        rw [hcube1_eq] at hlhs hrhs
        have hwk := HasWeakGradientOn.of_contDiff (U := Set.univ)
          ((hζSeq_smooth (σ k)).of_le (by simp)) i φ hφ hφc (Set.subset_univ _)
        rw [setIntegral_univ, setIntegral_univ] at hwk
        change (∫ y in cube n 1, ζSeq (σ k) y *
            (∑ m ∈ cellIndexFinsetN n N, (fderiv ℝ φ (y + intShiftVecN 1 m)) (basisVec i))) =
          -(∫ y in cube n 1, DSeq (σ k) i y *
            (∑ m ∈ cellIndexFinsetN n N, φ (y + intShiftVecN 1 m)))
        rw [← hlhs, ← hrhs]
        exact hwk
      have hlhs_lim : Tendsto (fun k => ∫ y in cube n 1, ζSeq (σ k) y * Ψi y)
          atTop (𝓝 (∫ y in cube n 1, ζ y * Ψi y)) :=
        (hζSeq_weak Ψi hΨi_lp).comp hσ_mono.tendsto_atTop
      have hrhs_lim : Tendsto (fun k => -(∫ y in cube n 1, DSeq (σ k) i y * Ψ y))
          atTop (𝓝 (-(∫ y in cube n 1, Di y * Ψ y))) :=
        (hDi_weak Ψ hΨ_lp).neg
      have hcell_eq : (∫ y in cube n 1, ζ y * Ψi y) = -(∫ y in cube n 1, Di y * Ψ y) :=
        tendsto_nhds_unique (by simpa only [hk_id] using hlhs_lim) hrhs_lim
      have hζ_int : IntegrableOn ζ (cube n (1 : ℕ)) volume := by
        rw [hcube1_eq]
        exact hζ_lp2.integrable one_le_two
      have hDi_int : IntegrableOn Di (cube n (1 : ℕ)) volume := by
        rw [hcube1_eq]
        exact hDi_lp2.integrable one_le_two
      have hlhs_inf := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN (le_refl 1) N
        hζ_int hζ_per hdφ_cont hdφ_supp hdφ_sub
      have hrhs_inf := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN (le_refl 1) N
        hDi_int hDi_per hφ.continuous hφc hN
      rw [hcube1_eq] at hlhs_inf hrhs_inf
      rw [hlhs_inf, hrhs_inf]
      exact hcell_eq
    exact ⟨Di, hDi_per, hDi_meas, hDi_bound, hDi_eq_on_U, hDi_wk⟩
  choose D_coord hD_per hD_meas hD_bound hD_eq_on_U hD_wk using hex_i
  have hζ_lip_norm : ∀ x y, |ζ x - ζ y| ≤ 2 ^ (n + 1) * Λ * ‖x - y‖ := by
    intro x y
    have hd := lipschitzWith_iff_dist_le_mul.mp hζ_lip x y
    rwa [Real.dist_eq, dist_eq_norm] at hd
  refine ⟨ζ, fun x i => D_coord i x, M_ζ, hζ_per, hD_per,
    hζ_lip.continuous.aestronglyMeasurable.restrict, hD_meas,
    hD_wk, hMζ, hζ_lip_norm, fun x i => hD_bound i x, fun x hx i => hD_eq_on_U i x hx⟩

/-! ## 4. Vector-Valued Truncation and Three-Level Weak-Type Tail Bound -/

/-- **Vector-Valued Torus Lipschitz Truncation (`exists_truncated_periodic_corrector`)**:
Given a smooth $1$-periodic corrector $\Psi \in W^{1, p}_{\mathrm{per}}(Q; \mathbb{R}^m)$ with
$\nabla \Psi_{a, i}(x) = \mathrm{fderiv}\,\mathbb{R}\,\Psi_a\,x\,(\mathrm{basisVec}\,i)$, set
$$q_\Psi(z) := \sum_{a : \mathrm{Fin}\,m} \sum_{i : \mathrm{Fin}\,n}
  |\mathrm{fderiv}\,\mathbb{R}\,(\mathrm{fun}\,y \Rightarrow \Psi.\mathrm{value}\,y\,a)\,z\,(\mathrm{Pi.single}\,i\,1)|$$
and $g(x) := \mathrm{centeredMaximal}\,q_\Psi\,x$. Then $g$ is continuous and $1$-periodic, and for
any $\Lambda > 0$ such that $U_\Lambda = \{x \in \mathrm{Vec}\,n \mid g(x) < \Lambda\}$ is nonempty,
there exists a $1$-periodic corrector $\Psi_\Lambda \in W^{1, p}_{\mathrm{per}}(Q; \mathbb{R}^m)$
such that:
1. `∀ x a i, |Ψ_Λ.gradient x a i| ≤ 2 ^ (n + 1) * Λ` (globally bounded slope), and
2. `∀ x, centeredMaximal q_Ψ x < Λ → Ψ_Λ.gradient x = Ψ.gradient x` (exact gradient agreement on $U_\Lambda$). -/
theorem exists_truncated_periodic_corrector {m n : ℕ} {p : ℝ≥0∞}
    (Ψ : PeriodicCorrector m n p 1)
    (hsmooth : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun y => Ψ.value y a))
    (hfderiv : ∀ a i x, Ψ.gradient x a i =
      (fderiv ℝ (fun y => Ψ.value y a) x) (basisVec i))
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hU_ne : {x : Vec n | centeredMaximal
      (fun z => ∑ a : Fin m, ∑ i : Fin n,
        |fderiv ℝ (fun y => Ψ.value y a) z (Pi.single i (1 : ℝ))|) x < Λ}.Nonempty) :
    ∃ Ψ_Λ : PeriodicCorrector m n p 1,
      (∀ x y a, |Ψ_Λ.value x a - Ψ_Λ.value y a| ≤ 2 ^ (n + 1) * Λ * ‖x - y‖) ∧
      (∀ x a i, |Ψ_Λ.gradient x a i| ≤ 2 ^ (n + 1) * Λ) ∧
      Continuous (centeredMaximal
        (fun z => ∑ a : Fin m, ∑ i : Fin n,
          |fderiv ℝ (fun y => Ψ.value y a) z (Pi.single i (1 : ℝ))|)) ∧
      (∀ x, centeredMaximal
        (fun z => ∑ a : Fin m, ∑ i : Fin n,
          |fderiv ℝ (fun y => Ψ.value y a) z (Pi.single i (1 : ℝ))|) x < Λ →
        Ψ_Λ.gradient x = Ψ.gradient x) := by
  let q_a : Fin m → Vec n → ℝ := fun a z =>
    ∑ i : Fin n, |fderiv ℝ (fun y => Ψ.value y a) z (Pi.single i (1 : ℝ))|
  let q : Vec n → ℝ := fun z => ∑ a : Fin m, q_a a z
  have hqa_cont : ∀ a, Continuous (q_a a) := fun a =>
    continuous_finsetSum Finset.univ fun i _ =>
      (((hsmooth a).continuous_fderiv (by simp)).clm_apply continuous_const).abs
  have hqa_per : ∀ a, IsPeriodicOnSupercell 1 (q_a a) := by
    intro a w j
    dsimp [q_a]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hper_a : IsPeriodicOnSupercell 1 (fun y => Ψ.value y a) :=
      fun x l => congrFun (Ψ.periodic_value x l) a
    have h := isPeriodicOnSupercell_fderiv_apply (hsmooth a) hper_a (Pi.single i (1 : ℝ)) w j
    dsimp only at h
    rw [h]
  have hq_cont : Continuous q := continuous_finsetSum Finset.univ fun a _ => hqa_cont a
  have hq_per : IsPeriodicOnSupercell 1 q := by
    intro w j
    dsimp [q]
    exact Finset.sum_congr rfl fun a _ => hqa_per a w j
  obtain ⟨B_q, hBq0, hBq⟩ := exists_abs_le_of_continuous_periodic hq_cont hq_per
  have hq_le_Bq : ∀ z, q z ≤ B_q := fun z => (le_abs_self _).trans (hBq z)
  -- Show `q` is Lipschitz so `g := centeredMaximal q` is continuous
  have hq_lip : ∃ L_q : ℝ≥0, LipschitzWith L_q q := by
    have hlip_term : ∀ (a : Fin m) (i : Fin n),
        ∃ L_ai : ℝ≥0, LipschitzWith L_ai
          (fun z => |fderiv ℝ (fun y => Ψ.value y a) z (Pi.single i (1 : ℝ))|) := by
      intro a i
      have hd_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun z => fderiv ℝ (fun y => Ψ.value y a) z (Pi.single i (1 : ℝ))) :=
        (((hsmooth a).fderiv_right le_rfl).clm_apply contDiff_const)
      have hper_a : IsPeriodicOnSupercell 1 (fun y => Ψ.value y a) :=
        fun x l => congrFun (Ψ.periodic_value x l) a
      have hd_per : IsPeriodicOnSupercell 1
          (fun z => fderiv ℝ (fun y => Ψ.value y a) z (Pi.single i (1 : ℝ))) :=
        isPeriodicOnSupercell_fderiv_apply (hsmooth a) hper_a (Pi.single i (1 : ℝ))
      obtain ⟨L_ai, hL_ai⟩ := exists_lipschitzWith_of_contDiff_periodic hd_smooth hd_per
      refine ⟨L_ai, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [Real.dist_eq]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans
        (by simpa [Real.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hL_ai x y)
    choose L_ai hL_ai using hlip_term
    refine ⟨∑ a : Fin m, ∑ i : Fin n, L_ai a i, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq]
    push_cast
    rw [Finset.sum_mul]
    dsimp [q, q_a]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hd := lipschitzWith_iff_dist_le_mul.mp (hL_ai a i) x y
    rwa [Real.dist_eq] at hd
  obtain ⟨L_q, hL_q⟩ := hq_lip
  let g : Vec n → ℝ := centeredMaximal q
  have hg_cont : Continuous g :=
    (lipschitzWith_centeredMaximal hBq0 hq_le_Bq hL_q).continuous
  have hg_per : IsPeriodicOnSupercell 1 g := isPeriodicOnSupercell_centeredMaximal hq_per
  have hqa_le_q : ∀ (a : Fin m) (z : Vec n), q_a a z ≤ q z := by
    intro a z
    have hqa_nn : ∀ b : Fin m, 0 ≤ q_a b z :=
      fun b => Finset.sum_nonneg fun i _ => abs_nonneg _
    exact Finset.single_le_sum (fun b _ => hqa_nn b) (Finset.mem_univ a)
  have hqa_max_le_g : ∀ (a : Fin m) (x : Vec n), centeredMaximal (q_a a) x ≤ g x :=
    fun a x => centeredMaximal_mono hBq0 (hqa_cont a) hq_cont hq_le_Bq (hqa_le_q a) x
  have hex_a : ∀ a : Fin m, ∃ (ζ : Vec n → ℝ) (D : Vec n → Vec n) (M_ζ : ℝ),
      IsPeriodicOnSupercell 1 ζ ∧
      (∀ i, IsPeriodicOnSupercell 1 (fun x => D x i)) ∧
      AEStronglyMeasurable ζ (volume.restrict (cube n 1)) ∧
      (∀ i, AEStronglyMeasurable (fun x => D x i) (volume.restrict (cube n 1))) ∧
      HasWeakGradientOn Set.univ ζ D ∧
      (∀ x, |ζ x| ≤ M_ζ) ∧
      (∀ x y, |ζ x - ζ y| ≤ 2 ^ (n + 1) * Λ * ‖x - y‖) ∧
      (∀ x i, |D x i| ≤ 2 ^ (n + 1) * Λ) ∧
      (∀ x, g x < Λ → ∀ i, D x i = fderiv ℝ (fun y => Ψ.value y a) x (basisVec i)) := by
    intro a
    have hper_a : IsPeriodicOnSupercell 1 (fun y => Ψ.value y a) :=
      fun x l => congrFun (Ψ.periodic_value x l) a
    have hwk_a : HasWeakGradientOn Set.univ (fun y => Ψ.value y a)
        (fun x i => fderiv ℝ (fun y => Ψ.value y a) x (basisVec i)) :=
      HasWeakGradientOn.of_contDiff ((hsmooth a).of_le (by simp))
    exact exists_truncated_periodic_sobolev (hsmooth a) hper_a hwk_a hg_cont hg_per
      (hqa_max_le_g a) hΛ hU_ne
  choose ζ D M_ζ hζ_per hD_per hζ_meas hD_meas hwk hζ_bound hζ_lip hD_bound hD_eq using hex_a
  have hcube1 : cube n (1 : ℕ) = cube n 1 := by simp [cube]
  let : IsFiniteMeasure (volume.restrict (cube n (1 : ℕ))) :=
    isFiniteMeasure_restrict.mpr (finite_volume_cube n 1)
  let Ψ_Λ : PeriodicCorrector m n p 1 :=
    PeriodicCorrector.ofCellMemLp (le_refl 1)
      (fun x a => ζ a x)
      (fun x a i => D a x i)
      (fun x l => by ext a; exact hζ_per a x l)
      (fun x l => by ext a i; exact hD_per a i x l)
      (fun a => MemLp.of_bound (hcube1 ▸ hζ_meas a) (M_ζ a)
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hζ_bound a x))
      (fun a i => MemLp.of_bound (hcube1 ▸ hD_meas a i) (2 ^ (n + 1) * Λ)
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hD_bound a x i))
      hwk
  refine ⟨Ψ_Λ, fun x y a => hζ_lip a x y, fun x a i => hD_bound a x i, hg_cont, fun x hx => ?_⟩
  ext a i
  change D a x i = Ψ.gradient x a i
  rw [hD_eq a x hx i, hfderiv a i x]

/-- **Pointwise Three-Level Split Inequality**:
For any $t \ge 0$, $R > 0$, $k > 0$, and $p > 1$, setting $a = t^p$ and $b = \min(a, k)$, we have
$$t \le (2R)^{1/p} + (2R)^{\frac{1 - p}{p}} \mathbf{1}_{\{2R < b\}} b + k^{\frac{1 - p}{p}} a.$$ -/
lemma pointwise_three_level_split {t R k p : ℝ} (ht : 0 ≤ t) (hR : 0 < R) (hk : 0 < k)
    (hp : 1 < p) :
    let a := t ^ p
    let b := min a k
    t ≤ (2 * R) ^ (1 / p) +
      (2 * R) ^ ((1 - p) / p) * (if 2 * R < b then b else 0) +
      k ^ ((1 - p) / p) * a := by
  intro a b
  have hp0 : 0 < p := by linarith
  have h2R : 0 < 2 * R := by positivity
  have ha_nn : 0 ≤ a := Real.rpow_nonneg ht p
  have hb_nn : 0 ≤ b := le_min ha_nn hk.le
  have ht2_nn : 0 ≤ (2 * R) ^ ((1 - p) / p) * (if 2 * R < b then b else 0) := by
    refine mul_nonneg (Real.rpow_nonneg h2R.le _) ?_
    split_ifs <;> linarith
  have ht3_nn : 0 ≤ k ^ ((1 - p) / p) * a :=
    mul_nonneg (Real.rpow_nonneg hk.le _) ha_nn
  have ht1_nn : 0 ≤ (2 * R) ^ (1 / p) := Real.rpow_nonneg h2R.le _
  by_cases h1 : a ≤ 2 * R
  · -- Region 1: `t^p ≤ 2R`
    have ht_le : t ≤ (2 * R) ^ (1 / p) := by
      have htp : (t ^ p) ^ (1 / p) = t := by
        rw [← Real.rpow_mul ht, mul_one_div_cancel hp0.ne', Real.rpow_one]
      rw [← htp]
      exact Real.rpow_le_rpow ha_nn h1 (by positivity)
    linarith
  · push Not at h1
    by_cases h2 : a ≤ k
    · -- Region 2: `2R < t^p ≤ k`
      have hb_eq : b = a := min_eq_left h2
      have h2R_lt_b : 2 * R < b := by linarith
      simp only [h2R_lt_b, ↓reduceIte]
      have h_rpow : (2 * R) ^ ((1 - p) / p) * a ≥ t := by
        have hbase : 2 * R ≤ t ^ p := h1.le
        have hexp : (1 - p) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le
        have hle_pow : (t ^ p) ^ ((1 - p) / p) ≤ (2 * R) ^ ((1 - p) / p) :=
          Real.rpow_le_rpow_of_nonpos h2R hbase hexp
        have hmul := mul_le_mul_of_nonneg_right hle_pow ha_nn
        have hprod : (t ^ p) ^ ((1 - p) / p) * a = t := by
          dsimp [a]
          rw [← Real.rpow_mul ht, mul_div_cancel₀ (1 - p) hp0.ne']
          by_cases ht0 : t = 0
          · subst ht0
            rw [Real.zero_rpow hp0.ne', mul_zero]
          · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
            rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
        linarith [hmul, hprod]
      rw [hb_eq]
      linarith
    · -- Region 3: `k < t^p`
      push Not at h2
      have h_rpow : k ^ ((1 - p) / p) * a ≥ t := by
        have hbase : k ≤ t ^ p := h2.le
        have hexp : (1 - p) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le
        have hle_pow : (t ^ p) ^ ((1 - p) / p) ≤ k ^ ((1 - p) / p) :=
          Real.rpow_le_rpow_of_nonpos hk hbase hexp
        have hmul := mul_le_mul_of_nonneg_right hle_pow ha_nn
        have hprod : (t ^ p) ^ ((1 - p) / p) * a = t := by
          dsimp [a]
          rw [← Real.rpow_mul ht, mul_div_cancel₀ (1 - p) hp0.ne']
          by_cases ht0 : t = 0
          · subst ht0
            rw [Real.zero_rpow hp0.ne', mul_zero]
          · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
            rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
        linarith [hmul, hprod]
      linarith

/-- Cardinality of `cellIndexFinsetN n 1` $= \{-1, 0, 1\}^n$ is $3^n$. -/
lemma card_cellIndexFinsetN_one (n : ℕ) :
    (cellIndexFinsetN n 1).card = 3 ^ n := by
  unfold cellIndexFinsetN
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- **Three-Level Weak-Type Tail Bound on the Unit Cube**:
Let $q : \mathrm{Vec}\,n \to \mathbb{R}$ be continuous, nonnegative, and $1$-periodic, and let
$p > 1$, $R \ge 1$, and $k \ge 1$. Set $a(z) = q(z)^p$ and $b(z) = \min(a(z), k)$. Then on the
unit cube $Q = \mathrm{cube}\,n\,1$, the superlevel set
$$E_{R} := \bigl\{x \in Q \;\big|\; 4 \cdot (2R)^{1/p} \le \mathrm{centeredMaximal}\,q\,x\bigr\}$$
satisfies
$$(2R) \cdot (\mathrm{volume}\,E_R).\text{toReal}
  \le 12^n \int_{z \in Q \cap \{z \mid 2R < b(z)\}} b(z)\,dz
    + 12^n \Bigl(\frac{2R}{k}\Bigr)^{\frac{p - 1}{p}} \int_{z \in Q} a(z)\,dz.$$ -/
theorem measure_centeredMaximal_ge_le {n : ℕ} {q : Vec n → ℝ}
    (hq_cont : Continuous q) (hq_nn : ∀ z, 0 ≤ q z) (hq_per : IsPeriodicOnSupercell 1 q)
    {p R k : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (hk : 1 ≤ k) :
    let a : Vec n → ℝ := fun z => q z ^ p
    let b : Vec n → ℝ := fun z => min (a z) k
    (2 * R) * (volume {x ∈ cube n 1 | 4 * (2 * R) ^ (1 / p) ≤ centeredMaximal q x}).toReal ≤
      (12 : ℝ) ^ n * (∫ z in cube n 1 ∩ {z | 2 * R < b z}, b z) +
      (12 : ℝ) ^ n * ((2 * R) / k) ^ ((p - 1) / p) * (∫ z in cube n 1, a z) := by
  intro a b
  have hp0 : 0 < p := by linarith
  have hR0 : 0 < R := by linarith
  have h2R0 : 0 < 2 * R := by positivity
  have hk0 : 0 < k := by linarith
  have ha_cont : Continuous a := hq_cont.rpow_const fun _ => Or.inr hp0.le
  have ha_nn : ∀ z, 0 ≤ a z := fun z => Real.rpow_nonneg (hq_nn z) p
  have ha_per : IsPeriodicOnSupercell 1 a := fun z i => by dsimp [a]; rw [hq_per z i]
  have hb_cont : Continuous b := ha_cont.min continuous_const
  have hb_nn : ∀ z, 0 ≤ b z := fun z => le_min (ha_nn z) hk0.le
  have hb_per : IsPeriodicOnSupercell 1 b := fun z i => by dsimp [b]; rw [ha_per z i]
  let S_b : Set (Vec n) := {z : Vec n | 2 * R < b z}
  let b_tail : Vec n → ℝ := S_b.indicator b
  have hbt_meas : Measurable b_tail :=
    hb_cont.measurable.indicator (measurableSet_lt measurable_const hb_cont.measurable)
  have hbt_nn : ∀ z, 0 ≤ b_tail z := fun z => Set.indicator_nonneg (fun y _ => hb_nn y) z
  have hbt_per : IsPeriodicOnSupercell 1 b_tail := by
    intro z i
    dsimp [b_tail]
    by_cases hz : z ∈ S_b
    · have hzi : z + Pi.single i ((1 : ℕ) : ℝ) ∈ S_b := by
        change 2 * R < b (z + Pi.single i ((1 : ℕ) : ℝ))
        rw [hb_per z i]
        exact hz
      rw [Set.indicator_of_mem hzi, Set.indicator_of_mem hz, hb_per z i]
    · have hzi : z + Pi.single i ((1 : ℕ) : ℝ) ∉ S_b := by
        change ¬ 2 * R < b (z + Pi.single i ((1 : ℕ) : ℝ))
        rw [hb_per z i]
        exact hz
      rw [Set.indicator_of_notMem hzi, Set.indicator_of_notMem hz]
  let h : Vec n → ℝ := fun z =>
    (2 * R) ^ ((1 - p) / p) * b_tail z + k ^ ((1 - p) / p) * a z
  have hh_meas : Measurable h :=
    (hbt_meas.const_mul _).add (ha_cont.measurable.const_mul _)
  have hh_nn : ∀ z, 0 ≤ h z := fun z =>
    add_nonneg (mul_nonneg (Real.rpow_nonneg h2R0.le _) (hbt_nn z))
      (mul_nonneg (Real.rpow_nonneg hk0.le _) (ha_nn z))
  have hh_per : IsPeriodicOnSupercell 1 h := fun z i => by
    dsimp [h]; rw [hbt_per z i, ha_per z i]
  -- Bound `q` by `B_q` so `h` is also bounded
  obtain ⟨B_q, hBq0, hBq⟩ := exists_abs_le_of_continuous_periodic hq_cont hq_per
  have hq_le_Bq : ∀ z, q z ≤ B_q := fun z => (le_abs_self _).trans (hBq z)
  have ha_le : ∀ z, a z ≤ B_q ^ p :=
    fun z => Real.rpow_le_rpow (hq_nn z) (hq_le_Bq z) hp0.le
  have hb_le : ∀ z, b z ≤ k := fun z => min_le_right _ _
  have hbt_le : ∀ z, b_tail z ≤ k := fun z => by
    dsimp [b_tail]
    by_cases hz : z ∈ S_b
    · rw [Set.indicator_of_mem hz]; exact hb_le z
    · rw [Set.indicator_of_notMem hz]; exact hk0.le
  let B_h : ℝ := (2 * R) ^ ((1 - p) / p) * k + k ^ ((1 - p) / p) * B_q ^ p
  have hBh0 : 0 ≤ B_h := by
    dsimp [B_h]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg h2R0.le _) hk0.le)
      (mul_nonneg (Real.rpow_nonneg hk0.le _) (Real.rpow_nonneg hBq0 p))
  have hh_le_Bh : ∀ z, h z ≤ B_h := fun z =>
    add_le_add (mul_le_mul_of_nonneg_left (hbt_le z) (Real.rpow_nonneg h2R0.le _))
      (mul_le_mul_of_nonneg_left (ha_le z) (Real.rpow_nonneg hk0.le _))
  -- Define the supported density `F : Vec n → ℝ` on `periodicBoxN n 1 1`
  let F : Vec n → ℝ := (periodicBoxN n 1 1).indicator h
  let F_enn : Vec n → ℝ≥0∞ := fun z => ENNReal.ofReal (F z)
  have hF_meas : Measurable F := hh_meas.indicator (measurableSet_periodicBoxN n 1 1)
  have hF_nn : ∀ z, 0 ≤ F z := fun z => Set.indicator_nonneg (fun y _ => hh_nn y) z
  have hcube1_eq : cube n (1 : ℕ) = cube n 1 := by simp [cube]
  have hh_int_cube : IntegrableOn h (cube n (1 : ℕ)) volume := by
    let : IsFiniteMeasure (volume.restrict (cube n (1 : ℕ))) :=
      isFiniteMeasure_restrict.mpr (finite_volume_cube n 1)
    exact (MemLp.of_bound hh_meas.aestronglyMeasurable.restrict B_h
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn z)]; exact hh_le_Bh z)).integrable le_rfl
  have hh_box := integrableOn_and_setIntegral_periodicBoxN (le_refl 1) 1 hh_int_cube hh_per
  have hF_int : Integrable F volume :=
    (integrable_indicator_iff (measurableSet_periodicBoxN n 1 1)).mpr hh_box.1
  -- Pointwise inequality on `periodicBoxN n 1 1`: `q z ≤ (2R)^(1/p) + F z`
  have hq_le_F_on_box : ∀ z ∈ periodicBoxN n 1 1,
      q z ≤ (2 * R) ^ (1 / p) + F z := by
    intro z hz
    dsimp [F]
    rw [Set.indicator_of_mem hz]
    have hsplit := pointwise_three_level_split (hq_nn z) hR0 hk0 hp
    dsimp only at hsplit
    have hbt_eq : b_tail z = (if 2 * R < b z then b z else 0) := by
      dsimp [b_tail, S_b]
      by_cases hzb : 2 * R < b z
      · simp [hzb]
      · simp [hzb]
    dsimp [h]
    rw [hbt_eq]
    linarith
  -- Key inclusion: every `x ∈ E_R` satisfies `(2 * R) ^ (1 / p) < maximalDensity volume F_enn x`
  let t₀ : ℝ := (2 * R) ^ (1 / p)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos h2R0 (1 / p)
  let E_R : Set (Vec n) := {x ∈ cube n 1 | 4 * t₀ ≤ centeredMaximal q x}
  have hE_sub : E_R ⊆ {x : Vec n | ENNReal.ofReal t₀ < maximalDensity volume F_enn x} := by
    intro x ⟨hx_cube, hx_max⟩
    have hlt_max : 3 * t₀ < centeredMaximal q x := by linarith
    unfold centeredMaximal at hlt_max
    obtain ⟨r, hr⟩ := lt_ciSup_iff (bddAbove_range_centeredBallAvg hBq0 hq_le_Bq x) |>.mp hlt_max
    have hr0 : 0 < r.1 := r.2.1
    have hr1 : r.1 ≤ 1 := r.2.2
    have havg_gt : 3 * t₀ < centeredBallAvg q r.1 x := by
      rcases max_choice 0 (centeredBallAvg q r.1 x) with h0 | h1
      · rw [h0] at hr; linarith
      · rwa [h1] at hr
    unfold centeredBallAvg at havg_gt
    rw [setIntegral_ball_zero_add] at havg_gt
    -- Integrate `q z ≤ t₀ + F z` over `ball x r.1 ⊆ periodicBoxN n 1 1`
    have hball_sub : ball x r.1 ⊆ periodicBoxN n 1 1 :=
      fun z hz => ball_subset_periodicBoxN_one hx_cube hr1 hz
    have hq_int_ball : IntegrableOn q (ball x r.1) volume :=
      integrableOn_ball_vec hq_cont x r.1
    have ht₀_int_ball : IntegrableOn (fun _ : Vec n => t₀) (ball x r.1) volume :=
      integrableOn_const_ball x hr0 t₀
    have hF_int_ball : IntegrableOn F (ball x r.1) volume := hF_int.integrableOn
    have hint_le : (∫ z in ball x r.1, q z) ≤
        ((2 * r.1) ^ n) * t₀ + ∫ z in ball x r.1, F z := by
      have hmono : (∫ z in ball x r.1, q z) ≤ ∫ z in ball x r.1, (t₀ + F z) := by
        rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
        refine integral_mono (hq_int_ball.integrable_indicator measurableSet_ball)
          ((ht₀_int_ball.add hF_int_ball).integrable_indicator measurableSet_ball) fun z => ?_
        by_cases hz : z ∈ ball x r.1
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          exact hq_le_F_on_box z (hball_sub hz)
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
      rw [integral_add ht₀_int_ball hF_int_ball, setIntegral_const, smul_eq_mul,
        Measure.real, volume_ball_vec_toReal x hr0] at hmono
      exact hmono
    have havg_F : 2 * t₀ < ((2 * r.1) ^ n)⁻¹ * ∫ z in ball x r.1, F z := by
      have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity : 0 ≤ (2 * r.1) ^ n))
      rw [mul_add, inv_mul_cancel_left₀ (by positivity)] at hmul
      linarith
    have hlt_t₀ : t₀ < ((2 * r.1) ^ n)⁻¹ * ∫ z in ball x r.1, F z := by linarith
    have hF_ball_pos : 0 < ((2 * r.1) ^ n)⁻¹ * ∫ z in ball x r.1, F z :=
      lt_trans ht₀_pos hlt_t₀
    -- Convert to `ENNReal.ofReal t₀ < maximalDensity volume F_enn x`
    have hx_mem_ball : x ∈ ball x r.1 := mem_ball_self hr0
    have hlavg_le : (⨍⁻ z in ball x r.1, F_enn z ∂volume) ≤ maximalDensity volume F_enn x :=
      laverage_le_maximalDensity F_enn hx_mem_ball
    refine lt_of_lt_of_le ?_ hlavg_le
    rw [setLAverage_eq, volume_ball_vec x hr0,
      ← ofReal_integral_eq_lintegral_ofReal hF_int_ball (Eventually.of_forall hF_nn),
      ← ENNReal.ofReal_div_of_pos (by positivity), div_eq_inv_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff hF_ball_pos).mpr hlt_t₀
  -- Apply `maximalDensity_vec_weak` at threshold `ENNReal.ofReal t₀`
  have hweak := maximalDensity_vec_weak F_enn (ENNReal.ofReal t₀)
  have hvol_le : volume E_R ≤ volume {x : Vec n | ENNReal.ofReal t₀ < maximalDensity volume F_enn x} :=
    measure_mono hE_sub
  have hlint_eq : (∫⁻ z, F_enn z) = ENNReal.ofReal (∫ z, F z) :=
    (ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall hF_nn)).symm
  have hweak_E : ENNReal.ofReal t₀ * volume E_R ≤ (4 : ℝ≥0∞) ^ n * ENNReal.ofReal (∫ z, F z) := by
    rw [← hlint_eq]
    exact (mul_le_mul_right hvol_le (ENNReal.ofReal t₀)).trans hweak
  have hvol_ER_fin : volume E_R ≠ ⊤ :=
    ne_top_of_le_ne_top (finite_volume_unitCube n) (measure_mono fun x hx => hx.1)
  have hF_int_nn : 0 ≤ ∫ z, F z := integral_nonneg hF_nn
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) ENNReal.ofReal_ne_top) hweak_E
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht₀_pos.le,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hF_int_nn] at htoReal
  -- Compute `∫ z, F z = 3 ^ n * ∫ z in cube n 1, h z`
  have hF_integral_eq : (∫ z, F z) = (3 : ℝ) ^ n * ∫ z in cube n 1, h z := by
    dsimp [F]
    rw [integral_indicator (measurableSet_periodicBoxN n 1 1), hh_box.2,
      card_cellIndexFinsetN_one n, hcube1_eq]
    push_cast
    rfl
  rw [hF_integral_eq] at htoReal
  -- Split `∫ z in cube n 1, h z` into the `b_tail` term and the `a` term
  have hbt_int_cube : IntegrableOn b_tail (cube n 1) volume := by
    let : IsFiniteMeasure (volume.restrict (cube n 1)) :=
      isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
    exact (MemLp.of_bound hbt_meas.aestronglyMeasurable.restrict k
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbt_nn z)]; exact hbt_le z)).integrable le_rfl
  have ha_int_cube : IntegrableOn a (cube n 1) volume := by
    let : IsFiniteMeasure (volume.restrict (cube n 1)) :=
      isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
    exact (MemLp.of_bound ha_cont.aestronglyMeasurable.restrict (B_q ^ p)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ha_nn z)]; exact ha_le z)).integrable le_rfl
  have hh_split : (∫ z in cube n 1, h z) =
      (2 * R) ^ ((1 - p) / p) * (∫ z in cube n 1 ∩ {z | 2 * R < b z}, b z) +
      k ^ ((1 - p) / p) * (∫ z in cube n 1, a z) := by
    dsimp [h]
    rw [integral_add (hbt_int_cube.const_mul _) (ha_int_cube.const_mul _),
      integral_const_mul, integral_const_mul]
    congr 2
    dsimp [b_tail]
    rw [setIntegral_indicator (measurableSet_lt measurable_const hb_cont.measurable)]
  rw [hh_split] at htoReal
  -- Multiply `htoReal` by `(2 * R) ^ ((p - 1) / p)`
  have hmul_toReal := mul_le_mul_of_nonneg_left htoReal (Real.rpow_nonneg h2R0.le ((p - 1) / p))
  have hlhs_eq : (2 * R) ^ ((p - 1) / p) * (t₀ * (volume E_R).toReal) =
      (2 * R) * (volume E_R).toReal := by
    rw [← mul_assoc]
    congr 1
    dsimp [t₀]
    rw [← Real.rpow_add h2R0]
    have hexp : (p - 1) / p + 1 / p = 1 := by
      rw [← add_div, sub_add_cancel, div_self hp0.ne']
    rw [hexp, Real.rpow_one]
  have h12 : (4 : ℝ) ^ n * (3 : ℝ) ^ n = (12 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have hrhs_eq :
      (2 * R) ^ ((p - 1) / p) *
        ((4 : ℝ) ^ n * ((3 : ℝ) ^ n *
          ((2 * R) ^ ((1 - p) / p) * (∫ z in cube n 1 ∩ {z | 2 * R < b z}, b z) +
           k ^ ((1 - p) / p) * (∫ z in cube n 1, a z)))) =
      (12 : ℝ) ^ n * (∫ z in cube n 1 ∩ {z | 2 * R < b z}, b z) +
      (12 : ℝ) ^ n * ((2 * R) / k) ^ ((p - 1) / p) * (∫ z in cube n 1, a z) := by
    have hprod1 : (2 * R) ^ ((p - 1) / p) * (2 * R) ^ ((1 - p) / p) = 1 := by
      rw [← Real.rpow_add h2R0]
      have hexp : (p - 1) / p + (1 - p) / p = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hprod2 : (2 * R) ^ ((p - 1) / p) * k ^ ((1 - p) / p) = ((2 * R) / k) ^ ((p - 1) / p) := by
      have hk_inv : k ^ ((1 - p) / p) = (k ^ ((p - 1) / p))⁻¹ := by
        rw [← Real.rpow_neg hk0.le]
        congr 1; ring
      rw [hk_inv, ← div_eq_mul_inv, Real.div_rpow h2R0.le hk0.le]
    calc
      (2 * R) ^ ((p - 1) / p) *
          ((4 : ℝ) ^ n * ((3 : ℝ) ^ n *
            ((2 * R) ^ ((1 - p) / p) * (∫ z in cube n 1 ∩ {z | 2 * R < b z}, b z) +
             k ^ ((1 - p) / p) * (∫ z in cube n 1, a z)))) =
        ((4 : ℝ) ^ n * (3 : ℝ) ^ n) *
          (((2 * R) ^ ((p - 1) / p) * (2 * R) ^ ((1 - p) / p)) *
            (∫ z in cube n 1 ∩ {z | 2 * R < b z}, b z) +
           ((2 * R) ^ ((p - 1) / p) * k ^ ((1 - p) / p)) * (∫ z in cube n 1, a z)) := by ring
      _ = (12 : ℝ) ^ n * (∫ z in cube n 1 ∩ {z | 2 * R < b z}, b z) +
          (12 : ℝ) ^ n * ((2 * R) / k) ^ ((p - 1) / p) * (∫ z in cube n 1, a z) := by
        rw [h12, hprod1, hprod2]; ring
  rw [hlhs_eq, hrhs_eq] at hmul_toReal
  exact hmul_toReal

/-! ## 5. Concrete Bounded-Slope Replacement (Lemma 3.1) -/

/-- Entrywise $\ell^1$ matrix norm $\sum_{a, i} |A_{a, i}|$ is bounded by $(m \cdot n) \cdot \mathrm{frobeniusNorm}\,A$. -/
lemma sum_abs_le_mul_frobeniusNorm {m n : ℕ} (A : Mat m n) :
    (∑ a : Fin m, ∑ i : Fin n, |A a i|) ≤ (m : ℝ) * (n : ℝ) * frobeniusNorm A := by
  have hentry : ∀ (a : Fin m) (i : Fin n), |A a i| ≤ frobeniusNorm A := by
    intro a i
    unfold frobeniusNorm
    rw [← Real.sqrt_sq (abs_nonneg (A a i)), sq_abs]
    apply Real.sqrt_le_sqrt
    have h1 : (A a i) ^ 2 ≤ ∑ j : Fin n, (A a j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans (Finset.single_le_sum (fun b _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a))
  calc
    (∑ a : Fin m, ∑ i : Fin n, |A a i|) ≤
        ∑ _a : Fin m, ∑ _i : Fin n, frobeniusNorm A :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hentry a i
    _ = (m : ℝ) * (n : ℝ) * frobeniusNorm A := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Elementary inequality $(u + v)^p \le 2^p (u^p + v^p)$ for $u, v \ge 0$ and $p \ge 0$. -/
lemma add_rpow_le_two_rpow_mul_add {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) :
    (u + v) ^ p ≤ (2 : ℝ) ^ p * (u ^ p + v ^ p) := by
  have hmax_nn : 0 ≤ max u v := le_trans hu (le_max_left u v)
  have hle : u + v ≤ 2 * max u v := by
    have h1 := le_max_left u v
    have h2 := le_max_right u v
    linarith
  have hpow : (u + v) ^ p ≤ (2 * max u v) ^ p :=
    Real.rpow_le_rpow (add_nonneg hu hv) hle hp
  rw [Real.mul_rpow zero_le_two hmax_nn] at hpow
  have hmax_pow : (max u v) ^ p ≤ u ^ p + v ^ p := by
    rcases max_choice u v with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.rpow_nonneg hv p)
    · exact le_add_of_nonneg_left (Real.rpow_nonneg hu p)
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax_pow (Real.rpow_nonneg zero_le_two p))

/-- Under `HasPGrowth f p α₁ α₂ α₃` and bounded rescaled energy
$\int_Q f(L \cdot y, \xi + \nabla\Psi(y))\,dy \le E$, the $\ell^1$ gradient norm
$q(y) := \sum_{a, i} |\nabla\Psi_{a, i}(y)|$ satisfies an explicit uniform $L^p(Q)$ bound. -/
lemma integral_sum_abs_rpow_le_of_hasPGrowth {m n L : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) (hL : 1 ≤ L)
    {f : PeriodicDensity m n} {α₁ α₂ α₃ : ℝ} (hf : HasPGrowth f p α₁ α₂ α₃)
    (ξ : Mat m n) (Ψ : PeriodicCorrector m n p 1)
    {E : ℝ} (hE : (∫ y in cube n 1, f.toFun ((L : ℝ) • y) (ξ + Ψ.gradient y)) ≤ E) :
    (∫ y in cube n 1, (∑ a : Fin m, ∑ i : Fin n, |Ψ.gradient y a i|) ^ p.toReal) ≤
      (2 : ℝ) ^ p.toReal * ((m : ℝ) * (n : ℝ)) ^ p.toReal *
        ((E + α₂) / α₁ + frobeniusNorm ξ ^ p.toReal) := by
  let μ := volume.restrict (cube n 1)
  have hcube1 : cube n (1 : ℕ) = cube n 1 := by simp [cube]
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  have hs_Q : Measure.QuasiMeasurePreserving (fun y : Vec n => (L : ℝ) • y) μ volume :=
    (quasiMeasurePreserving_smul_of_pos n hLpos).comp (quasiMeasurePreserving_restrict_volume (cube n 1))
  let q : Vec n → ℝ := fun y => ∑ a : Fin m, ∑ i : Fin n, |Ψ.gradient y a i|
  have hq_lp : MemLp q p μ :=
    memLp_finsetSum Finset.univ fun a _ =>
      memLp_finsetSum Finset.univ fun i _ =>
        (hcube1 ▸ Ψ.gradient_memLp_cube a i).norm
  have hqp_int : Integrable (fun y => q y ^ p.toReal) μ := by
    have h := hq_lp.integrable_norm_rpow hp0 hp_top
    refine h.congr (Eventually.of_forall fun y => ?_)
    have hq_nn : 0 ≤ q y := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg hq_nn]
  have hf_int : Integrable (fun y => f.toFun ((L : ℝ) • y) (ξ + Ψ.gradient y)) μ :=
    f.integrableOn_comp_of_memLp hp1 hp_top hf.upper
      (quasiMeasurePreserving_smul_of_pos n hLpos) (finite_volume_unitCube n)
      (fun a i => (memLp_const (ξ a i)).add (hcube1 ▸ Ψ.gradient_memLp_cube a i))
  let C₁ : ℝ := (2 : ℝ) ^ p.toReal * ((m : ℝ) * (n : ℝ)) ^ p.toReal
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hα₁_pos : 0 < α₁ := hf.alpha1_pos
  let f_term : Vec n → ℝ := fun y => (f.toFun ((L : ℝ) • y) (ξ + Ψ.gradient y) + α₂) / α₁
  have hft_int : Integrable f_term μ := (hf_int.add (integrable_const α₂)).div_const α₁
  let dom : Vec n → ℝ := fun y => C₁ * (f_term y + frobeniusNorm ξ ^ p.toReal)
  have hdom_int : Integrable dom μ :=
    (hft_int.add (integrable_const (frobeniusNorm ξ ^ p.toReal))).const_mul C₁
  have hle_int : (∫ y, q y ^ p.toReal ∂μ) ≤ ∫ y, dom y ∂μ := by
    refine integral_mono_ae hqp_int hdom_int ?_
    filter_upwards [hs_Q.ae hf.lower] with y hlow
    have hq_nn : 0 ≤ q y := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _
    have htri : q y ≤ (m : ℝ) * (n : ℝ) * (frobeniusNorm (ξ + Ψ.gradient y) + frobeniusNorm ξ) := by
      have h1 : q y ≤ (∑ a : Fin m, ∑ i : Fin n, |(ξ + Ψ.gradient y) a i|) +
          (∑ a : Fin m, ∑ i : Fin n, |ξ a i|) := by
        dsimp [q]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h_eq : |Ψ.gradient y a i| = |(ξ + Ψ.gradient y) a i - ξ a i| := by
          congr 1; simp
        rw [h_eq]
        exact abs_sub (ξ a i + Ψ.gradient y a i) (ξ a i)
      have h2 := sum_abs_le_mul_frobeniusNorm (ξ + Ψ.gradient y)
      have h3 := sum_abs_le_mul_frobeniusNorm ξ
      linarith
    have hmn_nn : 0 ≤ (m : ℝ) * (n : ℝ) := by positivity
    have hfrob_sum_nn : 0 ≤ frobeniusNorm (ξ + Ψ.gradient y) + frobeniusNorm ξ :=
      add_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)
    have hqp_le : q y ^ p.toReal ≤
        C₁ * (frobeniusNorm (ξ + Ψ.gradient y) ^ p.toReal + frobeniusNorm ξ ^ p.toReal) := by
      calc
        q y ^ p.toReal ≤
            ((m : ℝ) * (n : ℝ) * (frobeniusNorm (ξ + Ψ.gradient y) + frobeniusNorm ξ)) ^ p.toReal :=
          Real.rpow_le_rpow hq_nn htri hp_pos.le
        _ = ((m : ℝ) * (n : ℝ)) ^ p.toReal *
            (frobeniusNorm (ξ + Ψ.gradient y) + frobeniusNorm ξ) ^ p.toReal :=
          Real.mul_rpow hmn_nn hfrob_sum_nn
        _ ≤ ((m : ℝ) * (n : ℝ)) ^ p.toReal *
            ((2 : ℝ) ^ p.toReal *
              (frobeniusNorm (ξ + Ψ.gradient y) ^ p.toReal + frobeniusNorm ξ ^ p.toReal)) :=
          mul_le_mul_of_nonneg_left
            (add_rpow_le_two_rpow_mul_add (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _) hp_pos.le)
            (Real.rpow_nonneg hmn_nn _)
        _ = C₁ * (frobeniusNorm (ξ + Ψ.gradient y) ^ p.toReal + frobeniusNorm ξ ^ p.toReal) := by
          dsimp [C₁]; ring
    have hfrob_le : frobeniusNorm (ξ + Ψ.gradient y) ^ p.toReal ≤ f_term y := by
      dsimp [f_term]
      rw [le_div_iff₀ hα₁_pos]
      have hl := hlow (ξ + Ψ.gradient y)
      linarith
    calc
      q y ^ p.toReal ≤
          C₁ * (frobeniusNorm (ξ + Ψ.gradient y) ^ p.toReal + frobeniusNorm ξ ^ p.toReal) := hqp_le
      _ ≤ C₁ * (f_term y + frobeniusNorm ξ ^ p.toReal) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hfrob_le _) hC₁_nn
  have hvol : (μ Set.univ).toReal = 1 := by
    change (volume.restrict (cube n 1) Set.univ).toReal = 1
    rw [Measure.restrict_apply_univ]
    have h1 : volume (cube n (1 : ℝ)) = 1 := by
      simpa using volume_supercellOpen n (zero_le_one : (0 : ℝ) ≤ 1)
    rw [h1, ENNReal.toReal_one]
  have hft_eval : (∫ y, f_term y ∂μ) =
      ((∫ y, f.toFun ((L : ℝ) • y) (ξ + Ψ.gradient y) ∂μ) + α₂) / α₁ := by
    dsimp [f_term]
    rw [integral_div, integral_add hf_int (integrable_const α₂),
      integral_const, smul_eq_mul, Measure.real, hvol, one_mul]
  have hdom_eval : (∫ y, dom y ∂μ) =
      C₁ * (((∫ y, f.toFun ((L : ℝ) • y) (ξ + Ψ.gradient y) ∂μ) + α₂) / α₁ +
        frobeniusNorm ξ ^ p.toReal) := by
    dsimp [dom]
    rw [integral_const_mul, integral_add hft_int (integrable_const _),
      hft_eval, integral_const, smul_eq_mul, Measure.real, hvol, one_mul]
  rw [hdom_eval] at hle_int
  refine hle_int.trans (mul_le_mul_of_nonneg_left ?_ hC₁_nn)
  have hdiv : ((∫ y, f.toFun ((L : ℝ) • y) (ξ + Ψ.gradient y) ∂μ) + α₂) / α₁ ≤
      (E + α₂) / α₁ := div_le_div_of_nonneg_right (by linarith) hα₁_pos.le
  linarith

set_option maxHeartbeats 800000 in
/-- **Lemma 3.1 (`exists_bounded_slope_replacement`, `lem:replacement` in `G_closure.tex`)**, in
sequential form, for a fixed period:
Let $1 < p < \infty$, $L \ge 1$, $\varepsilon > 0$, $\xi \in \mathrm{Mat}\,m\,n$, let
$(f_k)_{k \in \mathbb{N}}$ be a sequence of periodic densities satisfying
`HasPGrowth (fSeq k) p α₁ α₂ α₃`, and let $\varphi_k \in W^{1, p}_{\mathrm{per}}(L Q; \mathbb{R}^m)$
be a sequence of $L$-periodic correctors with uniformly bounded supercell energy
$$\mathrm{supercellEnergy}\,(f_k)\,L\,\xi\,\varphi_k \le \mathrm{ENNReal.ofReal}\,E_0 \quad (E_0 \ge 0).$$
Then there exist a strictly increasing subsequence $\tau : \mathbb{N} \to \mathbb{N}$, a slope bound
$M > 0$, and a sequence of $L$-periodic correctors
$\tilde\varphi_k \in W^{1, p}_{\mathrm{per}}(L Q; \mathbb{R}^m)$ such that for every $k \in \mathbb{N}$:
1. `∀ x a i, |(tilde_φ k).gradient x a i| ≤ M` (uniformly bounded slope on $\mathbb{R}^n$), and
2. `supercellEnergy (fSeq (τ k)) L ξ (tilde_φ k) ≤ supercellEnergy (fSeq (τ k)) L ξ (φSeq (τ k)) + ENNReal.ofReal ε`. -/
theorem exists_bounded_slope_replacement {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {L : ℕ} (hL : 1 ≤ L)
    {fSeq : ℕ → PeriodicDensity m n} {α₁ α₂ α₃ : ℝ}
    (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃)
    (ξ : Mat m n) (φSeq : ℕ → PeriodicCorrector m n p L)
    {E₀ : ℝ} (hE₀_nn : 0 ≤ E₀)
    (hE₀ : ∀ k, supercellEnergy (fSeq k) L ξ (φSeq k) ≤ ENNReal.ofReal E₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : ℕ → ℕ) (M : ℝ) (φ_tilde : ℕ → PeriodicCorrector m n p L),
      StrictMono τ ∧ 0 < M ∧
      (∀ k x y a, |(φ_tilde k).value x a - (φ_tilde k).value y a| ≤ M * ‖x - y‖) ∧
      (∀ k x a i, |(φ_tilde k).gradient x a i| ≤ M) ∧
      (∀ k, supercellEnergy (fSeq (τ k)) L ξ (φ_tilde k) ≤
        supercellEnergy (fSeq (τ k)) L ξ (φSeq (τ k)) + ENNReal.ofReal ε) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hp_pos : 0 < p.toReal := by linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  have hcube1 : cube n (1 : ℕ) = cube n 1 := by simp [cube]
  let μ := volume.restrict (cube n 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
  -- Step 1: Rescale `φSeq k` to `Ψ_init k : PeriodicCorrector m n p 1` and mollify with `δ = ε / 2`
  have hε2 : 0 < ε / 2 := half_pos hε
  have hex_smooth : ∀ k : ℕ, ∃ Ψ : PeriodicCorrector m n p 1,
      (∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun y => Ψ.value y a)) ∧
      (∀ a i x, Ψ.gradient x a i = (fderiv ℝ (fun y => Ψ.value y a) x) (basisVec i)) ∧
      (∫ y in cube n 1, (fSeq k).toFun ((L : ℝ) • y) (ξ + Ψ.gradient y)) ≤
        (∫ y in cube n 1, (fSeq k).toFun ((L : ℝ) • y)
          (ξ + ((φSeq k).rescaleToUnit hL).gradient y)) + ε / 2 :=
    fun k => PeriodicCorrector.exists_smooth_unit_approx hp_top (fSeq k) (hf k).upper
      hL ξ ((φSeq k).rescaleToUnit hL) hε2
  choose Ψ hΨ_smooth hΨ_fderiv hΨ_energy using hex_smooth
  -- Identify `supercellEnergy (fSeq k) L ξ (φSeq k)` with the unit-cube Bochner integral
  have hφ_int : ∀ k, IntegrableOn
      (fun y => (fSeq k).toFun ((L : ℝ) • y) (ξ + ((φSeq k).rescaleToUnit hL).gradient y))
      (cube n 1) volume := fun k =>
    (fSeq k).integrableOn_comp_of_memLp hp1 hp_top (hf k).upper
      (quasiMeasurePreserving_smul_of_pos n hLpos) (finite_volume_unitCube n)
      (fun a i => (memLp_const (ξ a i)).add
        (hcube1 ▸ ((φSeq k).rescaleToUnit hL).gradient_memLp_cube a i))
  have hs_Q : Measure.QuasiMeasurePreserving (fun y : Vec n => (L : ℝ) • y) μ volume :=
    (quasiMeasurePreserving_smul_of_pos n hLpos).comp (quasiMeasurePreserving_restrict_volume (cube n 1))
  have hφ_energy_eq : ∀ k,
      supercellEnergy (fSeq k) L ξ (φSeq k) =
        ENNReal.ofReal (∫ y in cube n 1,
          (fSeq k).toFun ((L : ℝ) • y) (ξ + ((φSeq k).rescaleToUnit hL).gradient y)) := by
    intro k
    rw [supercellEnergy_eq_unit_lintegral (fSeq k) hL ξ (φSeq k)]
    symm
    refine ofReal_integral_eq_lintegral_ofReal (hφ_int k) ?_
    filter_upwards [hs_Q.ae (fSeq k).nonneg] with y hy
    exact hy _
  have hφ_int_le_E₀ : ∀ k,
      (∫ y in cube n 1,
        (fSeq k).toFun ((L : ℝ) • y) (ξ + ((φSeq k).rescaleToUnit hL).gradient y)) ≤ E₀ := by
    intro k
    have hle := hE₀ k
    rw [hφ_energy_eq k] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hE₀_nn).mp hle
  have hΨ_int_le : ∀ k,
      (∫ y in cube n 1, (fSeq k).toFun ((L : ℝ) • y) (ξ + (Ψ k).gradient y)) ≤ E₀ + ε / 2 :=
    fun k => (hΨ_energy k).trans (add_le_add_left (hφ_int_le_E₀ k) _)
  -- Step 2: Uniform $L^p(Q)$ bound on `q_k` and diagonal cap selection (`diagonal_cap_selection`)
  let q : ℕ → Vec n → ℝ := fun k z =>
    ∑ a : Fin m, ∑ i : Fin n, |fderiv ℝ (fun y => (Ψ k).value y a) z (Pi.single i (1 : ℝ))|
  have hq_eq_grad : ∀ k z, q k z = ∑ a : Fin m, ∑ i : Fin n, |(Ψ k).gradient z a i| := by
    intro k z
    dsimp [q]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hΨ_fderiv k a i z]
    rfl
  have hq_cont : ∀ k, Continuous (q k) := fun k =>
    continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun i _ =>
        ((((hΨ_smooth k a).continuous_fderiv (by simp)).clm_apply continuous_const).abs)
  have hq_nn : ∀ k z, 0 ≤ q k z := fun k z =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hq_per : ∀ k, IsPeriodicOnSupercell 1 (q k) := by
    intro k z j
    simp only [hq_eq_grad]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    have hper := congrFun (congrFun ((Ψ k).periodic_gradient z j) a) i
    rw [hper]
  let a : ℕ → Vec n → ℝ := fun k z => (q k z) ^ p.toReal
  have ha_cont : ∀ k, Continuous (a k) := fun k =>
    (hq_cont k).rpow_const fun _ => Or.inr hp_pos.le
  have ha_meas : ∀ k, Measurable (a k) := fun k => (ha_cont k).measurable
  have ha_nn : ∀ k z, 0 ≤ a k z := fun k z => Real.rpow_nonneg (hq_nn k z) p.toReal
  have ha_int : ∀ k, Integrable (a k) μ := by
    intro k
    obtain ⟨B_k, _, hBk⟩ := exists_abs_le_of_continuous_periodic (ha_cont k)
      (fun z j => by dsimp [a]; rw [hq_per k z j])
    exact (MemLp.of_bound (ha_cont k).aestronglyMeasurable.restrict B_k
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hBk z)).integrable le_rfl
  let M_a : ℝ := (2 : ℝ) ^ p.toReal * ((m : ℝ) * (n : ℝ)) ^ p.toReal *
    ((E₀ + ε / 2 + α₂) / α₁ + frobeniusNorm ξ ^ p.toReal)
  have ha_bound : ∀ k, ∫ z, a k z ∂μ ≤ M_a := by
    intro k
    have heq : a k = fun z => (∑ a : Fin m, ∑ i : Fin n, |(Ψ k).gradient z a i|) ^ p.toReal := by
      funext z; dsimp [a]; rw [hq_eq_grad k z]
    rw [heq]
    exact integral_sum_abs_rpow_le_of_hasPGrowth hp1 hp_top hL (hf k) ξ (Ψ k) (hΨ_int_le k)
  have hMa_nn : 0 ≤ M_a := le_trans (integral_nonneg (ha_nn 0)) (ha_bound 0)
  obtain ⟨ψ, hψ_mono, h_tail⟩ :=
    diagonal_cap_selection μ a hMa_nn ha_meas ha_int ha_nn ha_bound
  -- Step 3: Choose `R ≥ 1` and `N₀ ≥ R` using the three-level weak-type tail bound
  have hα₃_pos : 0 < α₃ := (hf 0).alpha3_pos
  let C_bad : ℝ := α₃ * (1 + (2 : ℝ) ^ p.toReal *
    (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
      ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal))
  have hC_bad_pos : 0 < C_bad := by
    dsimp [C_bad]
    have h1 : 0 ≤ ((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal :=
      Real.rpow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n))
        (frobeniusNorm_nonneg ξ)) _
    have h2 : 0 ≤ ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal :=
      Real.rpow_nonneg (by positivity) _
    positivity
  let η : ℝ := min (ε / (4 * C_bad * (12 : ℝ) ^ n)) (1 / (4 * (12 : ℝ) ^ n))
  have hη_pos : 0 < η := by positivity
  obtain ⟨R, hR_ge_one, hR_tail⟩ := h_tail η hη_pos
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hR_ge_one)
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  -- Since `((2R) / k) ^ ((p - 1) / p) → 0` as `k → ∞`, choose `N₀ ≥ R` so the second term is `≤ (12^n) * η`
  have hexp_pos : 0 < (p.toReal - 1) / p.toReal := div_pos (by linarith) hp_pos
  have hlim_zero : Tendsto (fun k : ℕ =>
      (12 : ℝ) ^ n * ((2 * (R : ℝ)) / (k : ℝ)) ^ ((p.toReal - 1) / p.toReal) * M_a)
      atTop (𝓝 0) := by
    have hdiv_zero : Tendsto (fun k : ℕ => (2 * (R : ℝ)) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrpow_zero : Tendsto (fun k : ℕ =>
        ((2 * (R : ℝ)) / (k : ℝ)) ^ ((p.toReal - 1) / p.toReal)) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hexp_pos.ne'] using
        (hdiv_zero.rpow tendsto_const_nhds (Or.inr hexp_pos))
    simpa using (hrpow_zero.const_mul ((12 : ℝ) ^ n)).mul_const M_a
  have hev_small := (tendsto_order.mp hlim_zero).2 ((12 : ℝ) ^ n * η) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_small
  let N₀ : ℕ := max R N₁
  let τ : ℕ → ℕ := fun k => ψ (k + N₀)
  have hτ_mono : StrictMono τ := hψ_mono.comp (fun k₁ k₂ hlt => Nat.add_lt_add_right hlt N₀)
  -- Step 4: Set `Λ = 4 * (2R) ^ (1 / p.toReal)` and `M = 2 ^ (n + 1) * Λ`
  let Λ : ℝ := 4 * (2 * (R : ℝ)) ^ (1 / p.toReal)
  have hΛ_pos : 0 < Λ := by
    dsimp [Λ]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos h2R_pos _)
  have hΛ_ge_one : 1 ≤ Λ := by
    dsimp [Λ]
    have h1 : 1 ≤ (2 * (R : ℝ)) ^ (1 / p.toReal) :=
      Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR_ge_one]) (by positivity)
    linarith
  let M : ℝ := (2 : ℝ) ^ (n + 1) * Λ
  have hM_pos : 0 < M := by positivity
  -- Prove the bad-set measure bound for every `k : ℕ` at index `K = k + N₀`
  have hbad_vol : ∀ k : ℕ,
      let K := k + N₀
      (2 * (R : ℝ)) *
        (volume {x ∈ cube n 1 | Λ ≤ centeredMaximal (q (ψ K)) x}).toReal ≤
        2 * (12 : ℝ) ^ n * η := by
    intro k K
    have hK_ge_R : R ≤ K := le_trans (le_max_left R N₁) (Nat.le_add_left N₀ k)
    have hK_ge_N₁ : N₁ ≤ K := le_trans (le_max_right R N₁) (Nat.le_add_left N₀ k)
    have hK_ge_one : (1 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (le_trans hR_ge_one hK_ge_R)
    have hR_ge_one_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_one
    have hmeas_bound := measure_centeredMaximal_ge_le (hq_cont (ψ K)) (hq_nn (ψ K))
      (hq_per (ψ K)) hp_real hR_ge_one_real hK_ge_one
    dsimp only at hmeas_bound
    have htail_K := hR_tail K hK_ge_R
    have hset_eq :
        (∫ z in cube n 1 ∩ {z | 2 * (R : ℝ) < min (a (ψ K) z) (K : ℝ)},
          min (a (ψ K) z) (K : ℝ)) =
        ∫ z in {z | 2 * (R : ℝ) < min (a (ψ K) z) (K : ℝ)},
          min (a (ψ K) z) (K : ℝ) ∂μ := by
      rw [Measure.restrict_restrict
        (measurableSet_lt measurable_const ((ha_meas (ψ K)).min measurable_const)),
        Set.inter_comm]
    rw [hset_eq] at hmeas_bound
    have hterm1 : (12 : ℝ) ^ n *
        (∫ z in {z | 2 * (R : ℝ) < min (a (ψ K) z) (K : ℝ)},
          min (a (ψ K) z) (K : ℝ) ∂μ) ≤ (12 : ℝ) ^ n * η :=
      mul_le_mul_of_nonneg_left htail_K (by positivity)
    have hterm2 : (12 : ℝ) ^ n * ((2 * (R : ℝ)) / (K : ℝ)) ^ ((p.toReal - 1) / p.toReal) *
        (∫ z in cube n 1, a (ψ K) z) ≤ (12 : ℝ) ^ n * η := by
      have ha_K : (∫ z in cube n 1, a (ψ K) z) ≤ M_a := ha_bound (ψ K)
      have hle_Ma : (12 : ℝ) ^ n * ((2 * (R : ℝ)) / (K : ℝ)) ^ ((p.toReal - 1) / p.toReal) *
          (∫ z in cube n 1, a (ψ K) z) ≤
          (12 : ℝ) ^ n * ((2 * (R : ℝ)) / (K : ℝ)) ^ ((p.toReal - 1) / p.toReal) * M_a :=
        mul_le_mul_of_nonneg_left ha_K (by positivity)
      exact hle_Ma.trans (le_of_lt (hN₁ K hK_ge_N₁))
    linarith
  -- Step 5: Show `{x | centeredMaximal (q (τ k)) x < Λ}.Nonempty` and construct `Ψ_Λ k`
  have hU_ne : ∀ k : ℕ, {x : Vec n | centeredMaximal (q (τ k)) x < Λ}.Nonempty := by
    intro k
    let E_k : Set (Vec n) := {x ∈ cube n 1 | Λ ≤ centeredMaximal (q (τ k)) x}
    have hvol_Ek : (volume E_k).toReal ≤ 1 / 2 := by
      have hb := hbad_vol k
      dsimp only at hb
      have h2R_ge_2 : (2 : ℝ) ≤ 2 * (R : ℝ) := by
        have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_one
        linarith
      have hη_le : η ≤ 1 / (4 * (12 : ℝ) ^ n) := min_le_right _ _
      have h1 : 2 * (volume E_k).toReal ≤ (2 * (R : ℝ)) * (volume E_k).toReal :=
        mul_le_mul_of_nonneg_right h2R_ge_2 ENNReal.toReal_nonneg
      have h2 : 2 * (12 : ℝ) ^ n * η ≤ 2 * (12 : ℝ) ^ n * (1 / (4 * (12 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left hη_le (by positivity)
      have h3 : 2 * (12 : ℝ) ^ n * (1 / (4 * (12 : ℝ) ^ n)) = 1 / 2 := by
        field_simp
        ring
      linarith
    -- Since `volume (cube n 1) = 1 > 1 / 2`, `cube n 1` cannot be contained in `E_k`
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hcube_sub : cube n 1 ⊆ E_k := by
      intro x hx
      refine ⟨hx, ?_⟩
      by_contra hlt
      push Not at hlt
      have hx_mem : x ∈ {x : Vec n | centeredMaximal (q (τ k)) x < Λ} := hlt
      rw [h_empty] at hx_mem
      exact hx_mem
    have h1_le : (1 : ℝ) ≤ (volume E_k).toReal := by
      have hvol1 : (volume (cube n 1)).toReal = 1 := by
        have h1 : volume (cube n (1 : ℝ)) = 1 := by
          simpa using volume_supercellOpen n (zero_le_one : (0 : ℝ) ≤ 1)
        rw [h1, ENNReal.toReal_one]
      rw [← hvol1]
      exact ENNReal.toReal_mono
        (ne_top_of_le_ne_top (finite_volume_unitCube n) (measure_mono fun x hx => hx.1))
        (measure_mono hcube_sub)
    linarith
  have hex_trunc : ∀ k : ℕ, ∃ Ψ_Λ : PeriodicCorrector m n p 1,
      (∀ x y a, |Ψ_Λ.value x a - Ψ_Λ.value y a| ≤ M * ‖x - y‖) ∧
      (∀ x a i, |Ψ_Λ.gradient x a i| ≤ M) ∧
      Continuous (centeredMaximal (q (τ k))) ∧
      (∀ x, centeredMaximal (q (τ k)) x < Λ → Ψ_Λ.gradient x = (Ψ (τ k)).gradient x) :=
    fun k => exists_truncated_periodic_corrector (Ψ (τ k)) (hΨ_smooth (τ k))
      (hΨ_fderiv (τ k)) hΛ_pos (hU_ne k)
  choose Ψ_Λ hΨ_Λ_lip hΨ_Λ_bound hMq_cont hΨ_Λ_eq using hex_trunc
  -- Step 6: Unscale `Ψ_Λ k` to `φ_tilde k := (Ψ_Λ k).unscaleFromUnit hL` and bound its energy
  let φ_tilde : ℕ → PeriodicCorrector m n p L := fun k => (Ψ_Λ k).unscaleFromUnit hL
  have hφ_tilde_lip : ∀ k x y a,
      |(φ_tilde k).value x a - (φ_tilde k).value y a| ≤ M * ‖x - y‖ := by
    intro k x y a
    dsimp [φ_tilde, PeriodicCorrector.unscaleFromUnit, PeriodicCorrector.ofCellMemLp]
    rw [← mul_sub, abs_mul, abs_of_pos hLpos]
    have h1 := hΨ_Λ_lip k ((L : ℝ)⁻¹ • x) ((L : ℝ)⁻¹ • y) a
    have h2 : ‖(L : ℝ)⁻¹ • x - (L : ℝ)⁻¹ • y‖ = (L : ℝ)⁻¹ * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hLpos]
    rw [h2] at h1
    calc
      (L : ℝ) * |(Ψ_Λ k).value ((L : ℝ)⁻¹ • x) a - (Ψ_Λ k).value ((L : ℝ)⁻¹ • y) a| ≤
          (L : ℝ) * (M * ((L : ℝ)⁻¹ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left h1 hLpos.le
      _ = M * ‖x - y‖ := by
        have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
        field_simp
  refine ⟨τ, M, φ_tilde, hτ_mono, hM_pos, hφ_tilde_lip,
    fun k x a i => hΨ_Λ_bound k ((L : ℝ)⁻¹ • x) a i, ?_⟩
  intro k
  -- Bound the unit-cube integral of `(fSeq (τ k)).toFun (L • y) (ξ + (Ψ_Λ k).gradient y)`
  let fk := fSeq (τ k)
  have hfk_new_int : IntegrableOn
      (fun y => fk.toFun ((L : ℝ) • y) (ξ + (Ψ_Λ k).gradient y)) (cube n 1) volume :=
    fk.integrableOn_comp_of_memLp hp1 hp_top (hf (τ k)).upper
      (quasiMeasurePreserving_smul_of_pos n hLpos) (finite_volume_unitCube n)
      (fun a i => (memLp_const (ξ a i)).add (hcube1 ▸ (Ψ_Λ k).gradient_memLp_cube a i))
  have hfk_old_int : IntegrableOn
      (fun y => fk.toFun ((L : ℝ) • y) (ξ + (Ψ (τ k)).gradient y)) (cube n 1) volume :=
    fk.integrableOn_comp_of_memLp hp1 hp_top (hf (τ k)).upper
      (quasiMeasurePreserving_smul_of_pos n hLpos) (finite_volume_unitCube n)
      (fun a i => (memLp_const (ξ a i)).add (hcube1 ▸ (Ψ (τ k)).gradient_memLp_cube a i))
  let E_k : Set (Vec n) := {y ∈ cube n 1 | Λ ≤ centeredMaximal (q (τ k)) y}
  have hEk_meas : MeasurableSet E_k :=
    (measurableSet_supercellOpen n 1).inter
      (measurableSet_le measurable_const (hMq_cont k).measurable)
  -- Pointwise upper bound on `frobeniusNorm (ξ + (Ψ_Λ k).gradient y)`
  have hsum_frob : ∀ y : Vec n,
      frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ≤
        (m : ℝ) * (n : ℝ) * frobeniusNorm ξ + (m : ℝ) * (n : ℝ) * M := by
    intro y
    refine (frobeniusNorm_le_sum_abs _).trans ?_
    have hsplit : (∑ a : Fin m, ∑ i : Fin n, |(ξ + (Ψ_Λ k).gradient y) a i|) ≤
        (∑ a : Fin m, ∑ i : Fin n, |ξ a i|) +
        (∑ a : Fin m, ∑ i : Fin n, |(Ψ_Λ k).gradient y a i|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_add_le (ξ a i) ((Ψ_Λ k).gradient y a i)
    refine hsplit.trans (add_le_add (sum_abs_le_mul_frobeniusNorm ξ) ?_)
    calc
      (∑ a : Fin m, ∑ i : Fin n, |(Ψ_Λ k).gradient y a i|) ≤
          ∑ _a : Fin m, ∑ _i : Fin n, M :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hΨ_Λ_bound k y a i
      _ = (m : ℝ) * (n : ℝ) * M := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have h_rpow_bound : ∀ y : Vec n,
      α₃ * (1 + frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ^ p.toReal) ≤
        C_bad * (2 * (R : ℝ)) := by
    intro y
    have hA_nn : 0 ≤ (m : ℝ) * (n : ℝ) * frobeniusNorm ξ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) (frobeniusNorm_nonneg ξ)
    have hB_nn : 0 ≤ (m : ℝ) * (n : ℝ) * M :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) hM_pos.le
    have hrpow1 : frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ^ p.toReal ≤
        ((m : ℝ) * (n : ℝ) * frobeniusNorm ξ + (m : ℝ) * (n : ℝ) * M) ^ p.toReal :=
      Real.rpow_le_rpow (frobeniusNorm_nonneg _) (hsum_frob y) hp_pos.le
    have hrpow2 : ((m : ℝ) * (n : ℝ) * frobeniusNorm ξ + (m : ℝ) * (n : ℝ) * M) ^ p.toReal ≤
        (2 : ℝ) ^ p.toReal *
          (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
            ((m : ℝ) * (n : ℝ) * M) ^ p.toReal) :=
      add_rpow_le_two_rpow_mul_add hA_nn hB_nn hp_pos.le
    have hM_eq : (m : ℝ) * (n : ℝ) * M =
        ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) * (2 * (R : ℝ)) ^ (1 / p.toReal) := by
      dsimp [M, Λ]
      ring
    have hBM_rpow : ((m : ℝ) * (n : ℝ) * M) ^ p.toReal =
        ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal * (2 * (R : ℝ)) := by
      rw [hM_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg h2R_pos.le _),
        one_div, Real.rpow_inv_rpow h2R_pos.le hp_pos.ne']
    have h2R_ge_one : (1 : ℝ) ≤ 2 * (R : ℝ) := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_one
      linarith
    have hA_rpow_le : ((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal ≤
        ((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal * (2 * (R : ℝ)) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hA_nn _) h2R_ge_one
    have h_inner : 1 + frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ^ p.toReal ≤
        (1 + (2 : ℝ) ^ p.toReal *
          (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
            ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal)) * (2 * (R : ℝ)) := by
      have h2p_nn : 0 ≤ (2 : ℝ) ^ p.toReal := by positivity
      calc
        1 + frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ^ p.toReal ≤
            1 + (2 : ℝ) ^ p.toReal *
              (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
                ((m : ℝ) * (n : ℝ) * M) ^ p.toReal) := by
          linarith [hrpow1.trans hrpow2]
        _ ≤ (2 * (R : ℝ)) + (2 : ℝ) ^ p.toReal *
              (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal * (2 * (R : ℝ)) +
                ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal * (2 * (R : ℝ))) := by
          rw [hBM_rpow]
          exact add_le_add h2R_ge_one (mul_le_mul_of_nonneg_left
            (add_le_add_left hA_rpow_le _) h2p_nn)
        _ = (1 + (2 : ℝ) ^ p.toReal *
              (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
                ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal)) * (2 * (R : ℝ)) := by
          ring
    calc
      α₃ * (1 + frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ^ p.toReal) ≤
          α₃ * ((1 + (2 : ℝ) ^ p.toReal *
            (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
              ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal)) * (2 * (R : ℝ))) :=
        mul_le_mul_of_nonneg_left h_inner hα₃_pos.le
      _ = C_bad * (2 * (R : ℝ)) := by
        dsimp [C_bad]
        ring
  -- Pointwise a.e. inequality on `cube n 1`
  have hae_le : ∀ᵐ y ∂μ,
      fk.toFun ((L : ℝ) • y) (ξ + (Ψ_Λ k).gradient y) ≤
        fk.toFun ((L : ℝ) • y) (ξ + (Ψ (τ k)).gradient y) +
          E_k.indicator (fun _ => C_bad * (2 * (R : ℝ))) y := by
    have hae_cube : ∀ᵐ y ∂μ, y ∈ cube n 1 := ae_restrict_mem (measurableSet_supercellOpen n 1)
    filter_upwards [hae_cube, hs_Q.ae (hf (τ k)).upper, hs_Q.ae fk.nonneg]
      with y hy_cube hy_up hy_nn
    by_cases hy_bad : Λ ≤ centeredMaximal (q (τ k)) y
    · have hy_Ek : y ∈ E_k := ⟨hy_cube, hy_bad⟩
      rw [Set.indicator_of_mem hy_Ek]
      have h1 : fk.toFun ((L : ℝ) • y) (ξ + (Ψ_Λ k).gradient y) ≤ C_bad * (2 * (R : ℝ)) :=
        (hy_up (ξ + (Ψ_Λ k).gradient y)).trans (h_rpow_bound y)
      have h2 : 0 ≤ fk.toFun ((L : ℝ) • y) (ξ + (Ψ (τ k)).gradient y) :=
        hy_nn (ξ + (Ψ (τ k)).gradient y)
      linarith
    · have hy_not_Ek : y ∉ E_k := fun h => hy_bad h.2
      rw [Set.indicator_of_notMem hy_not_Ek, add_zero]
      push Not at hy_bad
      rw [hΨ_Λ_eq k y hy_bad]
  have hind_int : Integrable (E_k.indicator (fun _ => C_bad * (2 * (R : ℝ)))) μ :=
    (integrable_const (C_bad * (2 * (R : ℝ)))).indicator hEk_meas
  have hint_le :
      (∫ y in cube n 1, fk.toFun ((L : ℝ) • y) (ξ + (Ψ_Λ k).gradient y)) ≤
        (∫ y in cube n 1, fk.toFun ((L : ℝ) • y) (ξ + (Ψ (τ k)).gradient y)) +
          C_bad * ((2 * (R : ℝ)) * (volume E_k).toReal) := by
    have h1 : (∫ y, fk.toFun ((L : ℝ) • y) (ξ + (Ψ_Λ k).gradient y) ∂μ) ≤
        ∫ y, (fk.toFun ((L : ℝ) • y) (ξ + (Ψ (τ k)).gradient y) +
          E_k.indicator (fun _ => C_bad * (2 * (R : ℝ))) y) ∂μ :=
      integral_mono_ae hfk_new_int (hfk_old_int.add hind_int) hae_le
    rw [integral_add hfk_old_int hind_int, integral_indicator hEk_meas,
      setIntegral_const, smul_eq_mul, Measure.real, Measure.restrict_apply hEk_meas,
      Set.inter_eq_self_of_subset_left (fun y hy => hy.1)] at h1
    linarith
  have hbad_energy_le : C_bad * ((2 * (R : ℝ)) * (volume E_k).toReal) ≤ ε / 2 := by
    have hb := hbad_vol k
    dsimp only at hb
    have hη_le : η ≤ ε / (4 * C_bad * (12 : ℝ) ^ n) := min_le_left _ _
    have h1 : C_bad * ((2 * (R : ℝ)) * (volume E_k).toReal) ≤
        C_bad * (2 * (12 : ℝ) ^ n * η) :=
      mul_le_mul_of_nonneg_left hb hC_bad_pos.le
    have h2 : C_bad * (2 * (12 : ℝ) ^ n * η) ≤
        C_bad * (2 * (12 : ℝ) ^ n * (ε / (4 * C_bad * (12 : ℝ) ^ n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_le (by positivity)) hC_bad_pos.le
    have h3 : C_bad * (2 * (12 : ℝ) ^ n * (ε / (4 * C_bad * (12 : ℝ) ^ n))) = ε / 2 := by
      have hC_ne : C_bad ≠ 0 := hC_bad_pos.ne'
      field_simp
      ring
    linarith
  have htotal_int_le :
      (∫ y in cube n 1, fk.toFun ((L : ℝ) • y) (ξ + (Ψ_Λ k).gradient y)) ≤
        (∫ y in cube n 1,
          fk.toFun ((L : ℝ) • y) (ξ + ((φSeq (τ k)).rescaleToUnit hL).gradient y)) + ε := by
    have hΨ_τ := hΨ_energy (τ k)
    linarith
  -- Convert back to `supercellEnergy` via `supercellEnergy_unscaleFromUnit`
  have h_unscale : supercellEnergy fk L ξ (φ_tilde k) =
      ENNReal.ofReal (∫ y in cube n 1, fk.toFun ((L : ℝ) • y) (ξ + (Ψ_Λ k).gradient y)) := by
    dsimp [φ_tilde]
    rw [supercellEnergy_unscaleFromUnit fk hL ξ (Ψ_Λ k)]
    symm
    refine ofReal_integral_eq_lintegral_ofReal hfk_new_int ?_
    filter_upwards [hs_Q.ae fk.nonneg] with y hy
    exact hy _
  rw [h_unscale, hφ_energy_eq (τ k)]
  have h_ofReal_le :
      ENNReal.ofReal (∫ y in cube n 1, fk.toFun ((L : ℝ) • y) (ξ + (Ψ_Λ k).gradient y)) ≤
        ENNReal.ofReal ((∫ y in cube n 1,
          fk.toFun ((L : ℝ) • y) (ξ + ((φSeq (τ k)).rescaleToUnit hL).gradient y)) + ε) :=
    ENNReal.ofReal_le_ofReal htotal_int_le
  have h_old_nn : 0 ≤ ∫ y in cube n 1,
      fk.toFun ((L : ℝ) • y) (ξ + ((φSeq (τ k)).rescaleToUnit hL).gradient y) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hs_Q.ae fk.nonneg] with y hy
    exact hy _
  exact h_ofReal_le.trans (by rw [ENNReal.ofReal_add h_old_nn hε.le])

end GClosure.Homogenization.Variational
