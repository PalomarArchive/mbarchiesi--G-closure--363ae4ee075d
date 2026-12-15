module

public import GClosure.Analysis.Rigidity.LayerSummation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! # From a local derivative estimate to a uniform bound on convex domains -/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace GClosure.Analysis.Rigidity.Layers

variable {V A : Set ℂ} {o x y : ℂ} {R M C s t : ℝ} {f : ℂ → ℂ}

def osc (f : ℂ → ℂ) (o x : ℂ) := ‖f x - f o‖^2
def defect (f : ℂ → ℂ) (x : ℂ) := (‖f x‖-1)^2

structure Domain (V : Set ℂ) (o : ℂ) (R M : ℝ) : Prop where
  op : IsOpen V
  conv : Convex ℝ V
  inner : ball o R ⊆ V
  outer : V ⊆ ball o M
  rp : 0 < R
  mp : 0 < M

structure Estimate (V : Set ℂ) (f : ℂ → ℂ) (C : ℝ) : Prop where
  hol : DifferentiableOn ℂ f V
  cp : 0 < C
  bound : ∀ (z : ℂ) (r : ℝ), 0 < r → ball z (2*r) ⊆ V →
    r^4 * ‖deriv f z‖^2 ≤ C * ∫ w in ball z r, defect f w
  intF : ∀ o, IntegrableOn (osc f o) V
  intG : IntegrableOn (defect f) V

theorem segment_bound (hV : IsOpen V) (h : Estimate V f C) (hA : A ⊆ V)
    {r : ℝ} (hr : 0 < r) (hb : ∀ z ∈ segment ℝ x y, ball z (2*r) ⊆ V ∧ ball z r ⊆ A) :
    r^4 * ‖f x - f y‖^2 ≤ C * (∫ w in A, defect f w) * ‖x - y‖^2 := by
  let T := C * ∫ w in A, defect f w
  have hn : 0 ≤ T := mul_nonneg h.cp.le (integral_nonneg fun _ => sq_nonneg _)
  have he (z) (hz : z ∈ segment ℝ x y) : DifferentiableAt ℂ f z :=
    h.hol.differentiableAt (hV.mem_nhds ((hb z hz).1 (mem_ball_self (by positivity))))
  have hd (z) (hz : z ∈ segment ℝ x y) : ‖deriv f z‖ ≤ Real.sqrt (T/r^4) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity : 0 < r^4), mul_comm]
    exact (h.bound _ r hr (hb z hz).1).trans (mul_le_mul_of_nonneg_left
      (mono (h.intG.mono_set hA) (fun _ => sq_nonneg _) (hb z hz).2) h.cp.le)
  have hi := Convex.norm_image_sub_le_of_norm_deriv_le he hd (convex_segment x y)
    (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  calc
    _ ≤ r^4 * (T/r^4 * ‖x-y‖^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : r^4 ≠ 0)]

private theorem tri (f : ℂ → ℂ) (o x y : ℂ) :
    osc f o x ≤ 3 * ‖f x - f y‖^2 + (3/2)*osc f o y := by
  unfold osc
  have hi := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
    (f x) (f y) (f o)) 2
  nlinarith only [hi, sq_nonneg (2*‖f x - f y‖ - ‖f y - f o‖)]

def band (V : Set ℂ) (o : ℂ) (s : ℝ) := inside V o (s/2) \ inside V o (16*s)
def coeff (C M R : ℝ) := 3 * C * (6*M)^2 / (R/4)^4
def cost (C M R : ℝ) := coeff C M R * ((6*M+R)^2 * Real.pi)

theorem shift_bound (d : Domain V o R M) (h : Estimate V f C)
    (hs : 0 < s) (hs' : s ≤ 1/128) (ht : 0 ≤ t) (ht' : t ≤ 6*s) (hx : x ∈ layer V o s) :
    osc f o x ≤ coeff C M R / s^2 * localMass (band V o s) (defect f) (s*(6*M+R)) x +
      (3/2)*osc f o (shrink o t x) := by
  have hr := d.rp
  have him := inside_sub d.conv d.inner d.rp (by linarith : 0 ≤ s/2) (by linarith)
  have he := segment_bound d.op h (x := x) (y := shrink o t x)
    (A := band V o s ∩ ball x (s*(6*M+R))) (fun _ hz => him hz.1.1)
    (by positivity : 0 < s*(R/4))
    (fun _ hy => local_balls d.conv d.inner d.rp d.outer hs hs' ht ht' hx hy)
  have hd := segment_move d.outer (inside_sub d.conv d.inner d.rp hs.le (by linarith) hx.1) ht ht'
  have hn := mul_nonneg h.cp.le (integral_nonneg (μ := volume.restrict
    (band V o s ∩ ball x (s*(6*M+R)))) (f := defect f) fun _ => sq_nonneg _)
  have he' := he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hn)
  refine (tri f o x (shrink o t x)).trans (add_le_add_left ?_ _)
  unfold coeff localMass
  field_simp
  apply (mul_le_mul_iff_right₀ (show 0 < s^2 by positivity)).mp
  linarith only [he']

theorem shifted_integral (d : Domain V o R M) (h : Estimate V f C)
    (hs : 0 < s) (hs' : s ≤ 1/128) (ht : 0 ≤ t) (ht' : t ≤ 6*s) :
    (∫ x in layer V o s, osc f o x) ≤ cost C M R * (∫ z in band V o s, defect f z) +
      (9/5) * ∫ z in inside V o t \ inside V o (t+2*s), osc f o z := by
  have hr := d.rp
  have hm := d.mp
  have hc := h.cp
  have hg : IntegrableOn (defect f) (band V o s) := h.intG.mono_set
    (sdiff_subset.trans (inside_sub d.conv d.inner d.rp (by linarith : 0 ≤ s/2) (by linarith)))
  have hb : IntegrableOn (osc f o) (inside V o t \ inside V o (t+2*s)) :=
    (h.intF o).mono_set (sdiff_subset.trans (inside_sub d.conv d.inner d.rp ht (by linarith)))
  have hsV : layer V o s ⊆ V :=
    sdiff_subset.trans (inside_sub d.conv d.inner d.rp hs.le (by linarith))
  have hsM := layer_meas d.op o (by linarith : 2*s < 1)
  have he := shift_layer d.conv d.inner hr hs hs' ht ht'
  obtain ⟨hi, hi'⟩ := shrink_integral (by linarith : t < 1) hsM (hb.mono_set he)
  obtain ⟨hL, hL'⟩ := mass_integral hg (by positivity : 0 ≤ s*(6*M+R))
  have hl := setIntegral_le_integral (s := layer V o s) hL (ae_of_all _ fun _ =>
    integral_nonneg (fun _ => sq_nonneg _))
  rw [hL'] at hl
  have hK : 0 ≤ coeff C M R / s^2 := by unfold coeff; positivity
  have ht1 : ((1-t)^2)⁻¹ ≤ 6/5 := by
    rw [inv_le_iff_one_le_mul₀ (by nlinarith : 0 < (1-t)^2)]
    nlinarith [sq_nonneg t]
  have hB := mul_le_mul ht1 (mono hb (fun _ => sq_nonneg _) he)
    (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)
  have hp := setIntegral_mono_on ((h.intF o).mono_set hsV)
    ((hL.integrableOn.const_mul (coeff C M R / s^2)).add (hi.const_mul (3/2))) hsM
    (fun x hx => shift_bound d h hs hs' ht ht' hx)
  simp only [Pi.add_apply] at hp
  rw [integral_add (hL.integrableOn.const_mul _) (hi.const_mul _),
    integral_const_mul, integral_const_mul, hi'] at hp
  refine hp.trans (add_le_add ((mul_le_mul_of_nonneg_left hl hK).trans_eq ?_) ?_)
  · unfold cost
    field_simp
  · linarith only [hB]

theorem step (d : Domain V o R M) (h : Estimate V f C)
    (hs : 0 < s) (hs' : s ≤ 1/128) :
    (∫ x in layer V o s, osc f o x) ≤ (9/10)*(∫ x in layer V o (4*s), osc f o x) +
      cost C M R * ∫ x in band V o s, defect f x := by
  have h₄ := shifted_integral d h hs hs' (by linarith : 0 ≤ 4*s) (by linarith)
  have h₆ := shifted_integral d h hs hs' (by linarith : 0 ≤ 6*s) (by linarith)
  have hm (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :=
    setIntegral_sdiff (inside_open d.op o hb).measurableSet
      ((h.intF o).mono_set (inside_sub d.conv d.inner d.rp ha (by linarith)))
      (nested d.conv d.inner d.rp ha hab hb.le)
  rw [show 4*s+2*s=6*s by ring, hm (4*s) (6*s) (by linarith) (by linarith) (by linarith)] at h₄
  rw [show 6*s+2*s=8*s by ring, hm (6*s) (8*s) (by linarith) (by linarith) (by linarith)] at h₆
  conv_rhs => unfold layer
  rw [ show 2*(4*s)=8*s by ring,
    hm (4*s) (8*s) (by linarith) (by linarith) (by linarith)]
  linarith only [h₄, h₆]

def coreCost (V : Set ℂ) (o : ℂ) (C M R : ℝ) :=
  volume.real (inside V o (1/128)) * (C * M^2 / (R/512)^4)

theorem core (d : Domain V o R M) (h : Estimate V f C) :
    (∫ x in inside V o (1/128), osc f o x) ≤ coreCost V o C M R * ∫ z in V, defect f z := by
  have hr := d.rp
  have hv := inside_sub d.conv d.inner d.rp (by norm_num : (0:ℝ) ≤ 1/128) (by norm_num)
  have hfin : volume (inside V o (1/128)) ≠ ⊤ :=
    (measure_mono (hv.trans d.outer) |>.trans_lt measure_ball_lt_top).ne
  let B := C * M^2 / (R/512)^4 * ∫ z in V, defect f z
  have hB (x) (hx : x ∈ inside V o (1/128)) : osc f o x ≤ B := by
    have he := segment_bound d.op h (x := x) (y := o) (A := V) Subset.rfl
      (by positivity : 0 < R/512) (by
        intro z hz
        have hI := segment_inside d.conv d.inner hr (by norm_num : (0:ℝ) ≤ 1/128)
          (by norm_num) hx hz
        have hb := buffer d.conv d.inner (le_refl 0) (by norm_num : (0:ℝ) < 1/128)
          (by norm_num) hI
        rw [inside_zero] at hb
        exact ⟨(ball_subset_ball (by linarith)).trans hb, (ball_subset_ball (by linarith)).trans hb⟩)
    have hd := mem_ball.mp (d.outer (hv hx))
    rw [dist_eq_norm] at hd
    have hp := he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd.le 2)
      (mul_nonneg h.cp.le (integral_nonneg (fun _ => sq_nonneg _))))
    unfold osc B
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (R/512)^4)]
    linarith only [hp]
  have hp := setIntegral_mono_on ((h.intF o).mono_set hv)
    (integrableOn_const (C := B) hfin)
    (inside_open d.op o (by norm_num : (1:ℝ)/128 < 1)).measurableSet hB
  rw [setIntegral_const, smul_eq_mul] at hp
  exact hp.trans_eq (by unfold coreCost B; ring)

theorem oscillation_bound (hV : IsOpen V) (hc : Convex ℝ V) (hb : Bornology.IsBounded V)
    (hne : V.Nonempty) (hp : 0 < C) :
    ∃ (K : ℝ) (o : ℂ), 0 < K ∧ ∀ f : ℂ → ℂ, Estimate V f C →
      (∫ x in V, osc f o x) ≤ K * ∫ x in V, defect f x := by
  obtain ⟨o, ho⟩ := hne
  obtain ⟨R, hr, hi⟩ := isOpen_iff.mp hV o ho
  obtain ⟨M, hm⟩ := (isBounded_iff_subset_ball o).mp hb
  have hM : 0 < M := dist_nonneg.trans_lt (mem_ball.mp (hm ho))
  have d : Domain V o R M := ⟨hV, hc, hi, hm, hr, hM⟩
  have hk : 0 < cost C M R := by unfold cost coeff; positivity
  have hd : 0 ≤ coreCost V o C M R := mul_nonneg measureReal_nonneg (by positivity)
  refine ⟨10*(coreCost V o C M R + 5*cost C M R), o, by positivity, fun f h => ?_⟩
  exact sum_layers hV hc hi hr (h.intF o) h.intG (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) hk.le (core d h) (fun _ => step d h)

private theorem nearest_unit (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ ‖z-c‖ = |‖z‖-1| := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  let c := ‖z‖⁻¹ • z
  have hn := norm_pos_iff.mpr hz
  have hc : ‖c‖ = 1 := by
    rw [show c = ‖z‖⁻¹ • z from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  refine ⟨c, hc, ?_⟩
  have he : z-c = (‖z‖-1) • c := by
    rw [sub_smul, one_smul, show ‖z‖ • c = z by exact smul_inv_smul₀ hn.ne' z]
  rw [he, norm_smul, hc, mul_one, Real.norm_eq_abs]

private theorem unit_bound {z c : ℂ} (hc : ‖z-c‖ = |‖z‖-1|) (w : ℂ) :
    ‖w-c‖^2 ≤ 8*‖w-z‖^2 + 2*(‖w‖-1)^2 := by
  have he := norm_sub_le_norm_sub_add_norm_sub w z c
  rw [hc] at he
  have hu : ‖w-c‖ ≤ 2*‖w-z‖ + |‖w‖-1| := by
    have hu := abs_sub_le ‖z‖ ‖w‖ 1
    rw [abs_sub_comm ‖z‖ ‖w‖] at hu
    linarith only [he, hu, abs_norm_sub_norm_le w z]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, sq_abs (‖w‖-1),
    sq_nonneg (2*‖w-z‖ - |‖w‖-1|)]

/-- The constant is chosen before the holomorphic map. It may depend on the
domain, but the boundary of the domain needs no regularity beyond convexity. -/
theorem exists_unit_bound (hV : IsOpen V) (hc : Convex ℝ V) (hb : Bornology.IsBounded V)
    (hne : V.Nonempty) (hp : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V →
      MemLp f 2 (volume.restrict V) →
      (∀ (z : ℂ) (r : ℝ), 0 < r → ball z (2*r) ⊆ V →
        r^4 * ‖deriv f z‖^2 ≤ C * ∫ w in ball z r, (‖f w‖ - 1)^2) →
      ∃ c : ℂ, ‖c‖ = 1 ∧
        (∫ x in V, ‖f x - c‖^2) ≤ K * ∫ x in V, (‖f x‖ - 1)^2 := by
  obtain ⟨K, o, hK, H⟩ := oscillation_bound hV hc hb hne hp
  refine ⟨8*K+2, by positivity, ?_⟩
  intro f hf hf₂ hd
  let : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hI (c : ℂ) : IntegrableOn (fun x => ‖f x-c‖^2) V :=
    (hf₂.sub (memLp_const c)).norm.integrable_sq
  have hg : IntegrableOn (defect f) V := (hf₂.norm.sub (memLp_const (1:ℝ))).integrable_sq
  have he := H f ⟨hf, hp, hd, fun _ => hI _, hg⟩
  obtain ⟨c, hc', hc''⟩ := nearest_unit (f o)
  refine ⟨c, hc', ?_⟩
  have ht := integral_mono (hI c) (((hI (f o)).const_mul 8).add (hg.const_mul 2))
    (fun x => unit_bound hc'' (f x))
  simp only [Pi.add_apply, integral_add ((hI (f o)).const_mul 8) (hg.const_mul 2),
    integral_const_mul] at ht
  unfold osc defect at he
  unfold defect at ht
  linarith only [ht, he]

end GClosure.Analysis.Rigidity.Layers

