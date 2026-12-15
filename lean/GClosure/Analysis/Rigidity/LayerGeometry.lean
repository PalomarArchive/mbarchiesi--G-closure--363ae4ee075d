module

public import GClosure.Analysis.Rigidity.WeylLocal
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.Module
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! # Homothetic layers of a convex open set -/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace GClosure.Analysis.Rigidity.Layers

def shrink (o : ℂ) (s : ℝ) (x : ℂ) := (1 - s) • x + s • o

def inside (V : Set ℂ) (o : ℂ) (s : ℝ) := shrink o s '' V

def layer (V : Set ℂ) (o : ℂ) (s : ℝ) := inside V o s \ inside V o (2*s)

variable {V : Set ℂ} {o x : ℂ} {R M s t : ℝ}

@[simp] theorem inside_zero (V : Set ℂ) (o : ℂ) : inside V o 0 = V := by
  unfold inside shrink
  simp

theorem shrink_inj (o : ℂ) (ht : t < 1) : Function.Injective (shrink o t) := by
  intro x y h
  exact smul_right_injective ℂ (sub_pos.mpr ht).ne' (add_right_cancel h)

theorem inside_open (hV : IsOpen V) (o : ℂ) (hs : s < 1) : IsOpen (inside V o s) := by
  exact ((Homeomorph.addRight (s • o)).isOpenMap.comp
    (isOpenMap_smul₀ (sub_pos.mpr hs).ne')) V hV

theorem layer_meas (hV : IsOpen V) (o : ℂ) (hs : 2*s < 1) :
    MeasurableSet (layer V o s) :=
  (inside_open hV o (show s < 1 by linarith)).measurableSet.diff
    (inside_open hV o hs).measurableSet

theorem shrink_comp (o x : ℂ) (s t : ℝ) :
    shrink o t (shrink o s x) = shrink o (s+t*(1-s)) x := by
  unfold shrink
  module

theorem dist_shrink (o x : ℂ) (ht : 0 ≤ t) :
    dist (shrink o t x) x = t * dist x o := by
  rw [dist_eq_norm, show shrink o t x - x = t • (o - x) by unfold shrink; module,
    norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm, dist_comm]

/-- Every layer gains an interior ball proportional to the change in scale. -/
theorem buffer (hc : Convex ℝ V) (hi : ball o R ⊆ V)
    (_hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hx : x ∈ inside V o t) :
    ball x ((t-s)*R) ⊆ inside V o s := by
  obtain ⟨u, hu, rfl⟩ := hx
  intro z hz
  let v := o + (t-s)⁻¹ • (z - shrink o t u)
  have hp := sub_pos.mpr hst
  have hq : 0 < 1-s := by linarith
  have hv : v ∈ V := by
    apply hi
    rw [mem_ball, dist_eq_norm, show v - o = (t-s)⁻¹ • (z - shrink o t u) by
      simp [v], norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (t-s)⁻¹),
      ← dist_eq_norm, inv_mul_lt_iff₀ hp]
    exact hz
  refine ⟨_, hc hu hv (div_nonneg (sub_nonneg.mpr ht) hq.le) (div_nonneg hp.le hq.le)
    (by rw [← add_div, show 1 - t + (t-s) = 1-s by ring, div_self hq.ne']), ?_⟩
  rw [shrink, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hq.ne',
    mul_div_cancel₀ _ hq.ne', show (t-s) • v = (t-s) • o + (z - shrink o t u) by
      rw [show v = _ from rfl, smul_add, smul_inv_smul₀ hp.ne']]
  unfold shrink
  module

variable (hc : Convex ℝ V) (hi : ball o R ⊆ V) (hr : 0 < R)
include hc hi hr

theorem nested (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    inside V o t ⊆ inside V o s := by
  rcases hst.eq_or_lt with rfl | h
  · exact Subset.rfl
  intro x hx
  exact buffer hc hi hs h ht hx (mem_ball_self (mul_pos (sub_pos.mpr h) hr))

theorem inside_sub (hs : 0 ≤ s) (hs' : s ≤ 1) : inside V o s ⊆ V :=
  by simpa using nested hc hi hr le_rfl hs hs'

theorem beyond (hs : 0 ≤ s) (ht : t < 1) (ht' : 0 ≤ t) (hs' : s ≤ 1)
    {b : ℝ} (hb : s+t*(1-s) ≤ b) (hb' : b ≤ 1) (hx : x ∉ inside V o s) :
    shrink o t x ∉ inside V o b := by
  intro h
  obtain ⟨y, hy, he⟩ := nested hc hi hr
    (add_nonneg hs (mul_nonneg ht' (sub_nonneg.mpr hs'))) hb hb' h
  exact hx ⟨y, hy, shrink_inj o ht ((shrink_comp o y s t).trans he)⟩

theorem shift_layer (hs : 0 < s) (hs' : s ≤ 1/128) (ht : 0 ≤ t) (ht' : t ≤ 6*s) :
    shrink o t '' layer V o s ⊆ inside V o t \ inside V o (t+2*s) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, inside_sub hc hi hr hs.le (by linarith) hx.1, rfl⟩,
    beyond hc hi hr (by linarith) (by linarith) ht (by linarith)
      (by nlinarith) (by linarith) hx.2⟩

theorem shrink_inside (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x ∈ inside V o s) : shrink o t x ∈ inside V o s := by
  obtain ⟨u, hu, rfl⟩ := hx
  rw [shrink_comp]
  exact nested hc hi hr hs (show s ≤ s+t*(1-s) by nlinarith) (by nlinarith) ⟨u, hu, rfl⟩

theorem segment_inside (hs : 0 ≤ s) (hs' : s ≤ 1) (hx : x ∈ inside V o s) :
    segment ℝ x o ⊆ inside V o s := by
  rw [segment_eq_image]
  rintro _ ⟨a, ha, rfl⟩
  exact shrink_inside hc hi hr hs hs' ha.1 ha.2 hx

theorem local_balls (ho : V ⊆ ball o M) (hs : 0 < s) (hs' : s ≤ 1/128)
    (ht : 0 ≤ t) (ht' : t ≤ 6*s) (hx : x ∈ layer V o s)
    {y : ℂ} (hy : y ∈ segment ℝ x (shrink o t x)) :
    ball y (2*(s*(R/4))) ⊆ V ∧
    ball y (s*(R/4)) ⊆ (inside V o (s/2) \ inside V o (16*s)) ∩
      ball x (s*(6*M+R)) := by
  rw [segment_eq_image] at hy
  obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ := hy
  dsimp only
  rw [show (1-a) • x + a • shrink o t x = shrink o (a*t) x by unfold shrink; module]
  have hat := mul_nonneg ha ht
  have hat' : a*t ≤ 6*s := by nlinarith
  have hin := shrink_inside hc hi hr hs.le (by linarith : s ≤ 1) hat (by linarith) hx.1
  have hout := beyond hc hi hr (by linarith : 0 ≤ 2*s) (by linarith : a*t < 1)
    hat (by linarith) (show 2*s+a*t*(1-2*s) ≤ 8*s by nlinarith) (by linarith) hx.2
  have hxV := inside_sub hc hi hr hs.le (by linarith) hx.1
  constructor
  · have hb := buffer hc hi (le_refl 0) hs (by linarith) hin
    rw [inside_zero] at hb
    exact (ball_subset_ball (by nlinarith : 2*(s*(R/4)) ≤ (s-0)*R)).trans hb
  intro z hz
  rw [mem_ball] at hz
  refine ⟨⟨buffer hc hi (by linarith : 0 ≤ s/2) (by linarith) (by linarith) hin
    (mem_ball.mpr (by nlinarith)), ?_⟩, ?_⟩
  · intro h
    apply hout
    apply buffer hc hi (by linarith : 0 ≤ 8*s) (by linarith) (by linarith) h
    rw [mem_ball, dist_comm]
    nlinarith
  · have hd := mul_le_mul hat' (mem_ball.mp (ho hxV)).le dist_nonneg
      (by positivity : 0 ≤ 6*s)
    rw [mem_ball]
    refine (dist_triangle _ (shrink o (a*t) x) _).trans_lt ?_
    rw [dist_shrink o x hat]
    nlinarith

omit hc hi hr in
theorem segment_move (ho : V ⊆ ball o M) (hx : x ∈ V) (ht : 0 ≤ t) (ht' : t ≤ 6*s) :
    ‖x - shrink o t x‖ ≤ s*(6*M) := by
  rw [← dist_eq_norm, dist_comm, dist_shrink o x ht]
  exact (mul_le_mul ht' (mem_ball.mp (ho hx)).le dist_nonneg (ht.trans ht')).trans_eq (by ring)

def scale (k : ℕ) : ℝ := (1/128) * (1/2)^k

omit hc hi hr in
theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

omit hc hi hr in
theorem scale_le (k : ℕ) : scale k ≤ 1/128 :=
  mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

omit hc hi hr in
theorem twice_scale (k : ℕ) : 2 * scale (k+1) = scale k := by
  unfold scale
  rw [pow_succ]
  ring

theorem exhaust (hV : IsOpen V) : (⋃ k, inside V o (scale k)) = V := by
  refine Subset.antisymm (iUnion_subset fun k =>
    inside_sub hc hi hr (scale_pos k).le (by linarith [scale_le k])) ?_
  intro x hx
  have hlim : Tendsto scale atTop (𝓝 0) := by
    unfold scale
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul ((1:ℝ)/128)
  have hcvg : Tendsto (fun k => (1-scale k)⁻¹ • (x-scale k • o)) atTop (𝓝 x) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hlim).inv₀ (by norm_num)
      |>.smul ((tendsto_const_nhds (x := x)).sub (hlim.smul (tendsto_const_nhds (x := o))))
  obtain ⟨k, hk⟩ := (hcvg.eventually (hV.eventually_mem hx)).exists
  exact mem_iUnion.mpr ⟨k, _, hk, by
    dsimp only [shrink]
    rw [smul_inv_smul₀ (by linarith [scale_le k] : 1 - scale k ≠ 0), sub_add_cancel]⟩

end GClosure.Analysis.Rigidity.Layers

