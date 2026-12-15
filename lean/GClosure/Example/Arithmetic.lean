module

public import GClosure.Example.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Section 8: arithmetic of the rotation, the phase map, telescoping

Nothing here
uses Sobolev maps.

## Proof routes

* **Distance to the integers.** `distInt t = |t - round t|`. Mathlib has
  `round_le` (`|x - round x| ≤ |x - z|`) and `abs_sub_round` (`|x - round x| ≤ 1/2`).
  Positivity of `distInt (√2 L)` is `sqrt_two_mul_nat_ne_int`
  (`GClosure/Foundations/Quasiconvexity.lean`), or `irrational_sqrt_two`.
* **`|1 - e^{2πit}| = 2 sin(π dist(t,ℤ))`.** Write `t = round t + s`; then
  `e^{2πit} = e^{2πis}`, `|1 - e^{2πis}| = 2|sin(πs)|` and `π|s| ∈ [0, π/2]`.
  Jordan's inequality `2x/π ≤ sin x` on `[0, π/2]` (Mathlib: `Real.mul_le_sin`) gives
  `2 sin(πs) ≥ 4s`.
* **`zApprox`.** `z_L^L = e^{2πi k_L} = 1`. `|e^{ia} - e^{ib}| ≤ |a - b|`
  (Mathlib: `Complex.norm_exp_I_mul_ofReal_sub_one_le` or similar; search) with
  `a - b = 2π(k_L - √2 L)/L`.
* **Phase map.** `twoPhaseChi` is the indicator of
  `{x | 0 < fract (x 0) ∧ fract (x 0) < fract (x 1)}`; `Int.fract` is measurable
  (`measurable_fract`) and 1-periodic (`Int.fract_add_one`, `Int.fract_add_intCast`).
  On the triangle `triangle k h s` one has `fract (x 0) = x 0 - k`, `fract (x 1) = x 1 - h`
  (`Int.fract_eq_iff`).
* **Fractions.** `supercellOpen 2 1 ∩ twoPhaseChi ⁻¹' {1} = {x | 0 < x 0 < x 1 < 1}`, of
  area `1/2`: transport to `ℝ × ℝ` with `MeasureTheory.volume_preserving_finTwoArrow` and
  compute by Fubini (`Measure.prod_apply`), or use the symmetry `x ↦ (x 1, x 0)` and the
  fact that the diagonal is a null set.
* **Telescoping.** `ρ (2L) - ρ 0 = Σ_{i<2L} (ρ (i+1) - ρ i)` (`Finset.sum_range_sub`),
  the triangle inequality, and Cauchy-Schwarz `(Σ a_i)² ≤ 2L Σ a_i²`
  (`sq_sum_le_card_mul_sum_sq`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

/-! ## 1. Distance to the integers (A10) -/

theorem distInt_nonneg (t : ℝ) : 0 ≤ distInt t := by
  exact abs_nonneg _

theorem distInt_le_half (t : ℝ) : distInt t ≤ 1 / 2 := by
  exact abs_sub_round t

theorem distInt_le_abs_sub_int (t : ℝ) (k : ℤ) : distInt t ≤ |t - k| := by
  exact round_le t k

/-- $\sqrt{2}\,L \notin \mathbb{Z}$ for $L \ge 1$. -/
theorem distInt_sqrt_two_mul_pos {L : ℕ} (hL : 1 ≤ L) : 0 < distInt (Real.sqrt 2 * L) := by
  exact abs_pos.mpr (sub_ne_zero.mpr (sqrt_two_mul_nat_ne_int hL _))

theorem twoPhaseRate_pos {L : ℕ} (hL : 1 ≤ L) : 0 < twoPhaseRate L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  exact div_pos (pow_pos (distInt_sqrt_two_mul_pos hL) 2) (pow_pos hLpos 2)

theorem twoPhaseRate_le {L : ℕ} (hL : 1 ≤ L) : twoPhaseRate L ≤ 1 / (4 * (L : ℝ) ^ 2) := by
  unfold twoPhaseRate
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hd0 := distInt_nonneg (Real.sqrt 2 * L)
  have hd1 := distInt_le_half (Real.sqrt 2 * L)
  have hsq : distInt (Real.sqrt 2 * L) ^ 2 ≤ 1 / 4 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (L : ℝ))]

/-! ## 2. The unit complex number `zC` (A10) -/

theorem zC_norm : ‖zC‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem zC_pow_eq (L : ℕ) :
    zC ^ L = Complex.exp ((2 * Real.pi * (Real.sqrt 2 * L) : ℝ) * Complex.I) := by
  unfold zC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- $|1 - e^{2\pi i t}| = 2 \sin(\pi \operatorname{dist}(t, \mathbb{Z}))$. -/
theorem norm_one_sub_exp_two_pi (t : ℝ) :
    ‖1 - Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)‖ =
      2 * Real.sin (Real.pi * distInt t) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t - round t := ⟨_, rfl⟩
  have hdist : distInt t = |s| := by unfold distInt; rw [← hs]
  have hsle : |s| ≤ 1 / 2 := by rw [← hdist]; exact distInt_le_half t
  have he : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) =
      Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) := by
    have : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I =
        Complex.I * ((2 * Real.pi * s : ℝ) : ℂ) +
          ((round t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hs]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs2 : 2 * Real.pi * s / 2 = Real.pi * s := by ring
  rw [hs2, Real.norm_eq_abs, abs_mul, abs_two, hdist]
  congr 1
  have hπ := Real.pi_pos
  obtain ⟨hl, hu⟩ := abs_le.mp hsle
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_right hπ.le (by linarith)))]
  · have hneg : Real.sin (Real.pi * s) = - Real.sin (Real.pi * -s) := by
      rw [mul_neg, Real.sin_neg, neg_neg]
    rw [abs_of_nonpos h, hneg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hπ.le (by linarith)) (mul_le_of_le_one_right hπ.le (by linarith)))]

/-- $|1 - z^L| \ge 4 \operatorname{dist}(\sqrt{2}\,L, \mathbb{Z})$. -/
theorem four_mul_distInt_le_norm_one_sub_zC_pow (L : ℕ) :
    4 * distInt (Real.sqrt 2 * L) ≤ ‖1 - zC ^ L‖ := by
  rw [zC_pow_eq, norm_one_sub_exp_two_pi]
  have hd0 := distInt_nonneg (Real.sqrt 2 * L)
  have hd1 := distInt_le_half (Real.sqrt 2 * L)
  have hπ := Real.pi_pos
  have key := Real.mul_le_sin (x := Real.pi * distInt (Real.sqrt 2 * L)) (by positivity)
    (by nlinarith)
  have h2 : 2 / Real.pi * (Real.pi * distInt (Real.sqrt 2 * L)) =
      2 * distInt (Real.sqrt 2 * L) := by
    field_simp
  linarith

/-- The squared form used in the lower bound: $16 L^2 a_L \le |1 - z^L|^2$. -/
theorem sixteen_mul_sq_mul_twoPhaseRate_le {L : ℕ} (hL : 1 ≤ L) :
    16 * (L : ℝ) ^ 2 * twoPhaseRate L ≤ ‖1 - zC ^ L‖ ^ 2 := by
  have hL0 : (L : ℝ) ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    exact this.ne'
  have h1 : 16 * (L : ℝ) ^ 2 * twoPhaseRate L = (4 * distInt (Real.sqrt 2 * L)) ^ 2 := by
    unfold twoPhaseRate; field_simp; ring
  rw [h1]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (distInt_nonneg _))
    (four_mul_distInt_le_norm_one_sub_zC_pow L) 2

/-- $z^L \ne 1$ for $L \ge 1$. -/
theorem zC_pow_ne_one {L : ℕ} (hL : 1 ≤ L) : zC ^ L ≠ 1 := by
  intro h
  have h1 := four_mul_distInt_le_norm_one_sub_zC_pow L
  rw [h, sub_self, norm_zero] at h1
  have h2 := distInt_sqrt_two_mul_pos hL
  linarith

/-! ## 3. The approximating root of unity (A10) -/

theorem zApprox_norm (L : ℕ) : ‖zApprox L‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem zApprox_pow {L : ℕ} (hL : 1 ≤ L) : zApprox L ^ L = 1 := by
  unfold zApprox
  rw [← Complex.exp_nat_mul]
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : (L : ℂ) * (((2 * Real.pi * ((round (Real.sqrt 2 * L) : ℤ) : ℝ) / L : ℝ)) * Complex.I) =
      ((round (Real.sqrt 2 * L) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- $|z_L - z| \le 2\pi \operatorname{dist}(\sqrt{2}\,L, \mathbb{Z}) / L$. -/
theorem norm_zApprox_sub_zC_le {L : ℕ} (hL : 1 ≤ L) :
    ‖zApprox L - zC‖ ≤ 2 * Real.pi * distInt (Real.sqrt 2 * L) / L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : zApprox L - zC = zC * (Complex.exp (Complex.I *
      ((2 * Real.pi * (((round (Real.sqrt 2 * L) : ℤ) : ℝ) - Real.sqrt 2 * L) / L : ℝ) : ℂ)) - 1) := by
    unfold zApprox zC
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  rw [heq, norm_mul, zC_norm, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  have hπ := Real.pi_pos
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    abs_of_pos hLpos, abs_sub_comm]
  rfl

/-- $|z_L - z|^2 \le 4\pi^2 a_L$. -/
theorem norm_zApprox_sub_zC_sq_le {L : ℕ} (hL : 1 ≤ L) :
    ‖zApprox L - zC‖ ^ 2 ≤ 4 * Real.pi ^ 2 * twoPhaseRate L := by
  have hL0 : (L : ℝ) ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    exact this.ne'
  calc ‖zApprox L - zC‖ ^ 2 ≤ (2 * Real.pi * distInt (Real.sqrt 2 * L) / L) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_zApprox_sub_zC_le hL) 2
    _ = 4 * Real.pi ^ 2 * twoPhaseRate L := by
        unfold twoPhaseRate; field_simp; ring

/-! ## 4. The phase map and the triangles (A11, and the set part of K5) -/

private lemma twoPhaseChi_congr {x y : Vec 2} (h0 : Int.fract (y 0) = Int.fract (x 0))
    (h1 : Int.fract (y 1) = Int.fract (x 1)) : twoPhaseChi y = twoPhaseChi x := by
  unfold twoPhaseChi; rw [h0, h1]

theorem measurable_twoPhaseChi : Measurable twoPhaseChi := by
  have hf : ∀ i : Fin 2, Measurable fun x : Vec 2 => Int.fract (x i) :=
    fun i => measurable_fract.comp (measurable_pi_apply i)
  have hS : MeasurableSet {x : Vec 2 | 0 < Int.fract (x 0) ∧ Int.fract (x 0) < Int.fract (x 1)} :=
    (measurableSet_lt measurable_const (hf 0)).inter (measurableSet_lt (hf 0) (hf 1))
  exact Measurable.ite hS measurable_const measurable_const

theorem isPeriodicOnSupercell_twoPhaseChi : IsPeriodicOnSupercell 1 twoPhaseChi := by
  intro x i
  apply twoPhaseChi_congr <;> fin_cases i <;> simp [Int.fract_add_one]

/-- The phase map is invariant under integer translations. -/
theorem twoPhaseChi_add_int (x : Vec 2) (k h : ℤ) :
    twoPhaseChi (x + ![(k : ℝ), (h : ℝ)]) = twoPhaseChi x := by
  apply twoPhaseChi_congr <;> simp [Int.fract_add_intCast]

private lemma supercell_inter_one :
    supercellOpen 2 1 ∩ twoPhaseChi ⁻¹' {1} =
      MeasurableEquiv.finTwoArrow ⁻¹' regionBetween (fun x => x) (fun _ => (1 : ℝ)) (Ioo 0 1) := by
  ext x
  have hx : MeasurableEquiv.finTwoArrow x = (x 0, x 1) := rfl
  rw [mem_preimage (f := MeasurableEquiv.finTwoArrow), hx]
  simp only [regionBetween, mem_ofPred_eq, mem_Ioo, mem_inter_iff, supercellOpen, mem_preimage,
    mem_singleton_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨⟨a0, a1⟩, b0, b1⟩, hc⟩
    have f0 : Int.fract (x 0) = x 0 := Int.fract_eq_self.mpr ⟨a0.le, a1⟩
    have f1 : Int.fract (x 1) = x 1 := Int.fract_eq_self.mpr ⟨b0.le, b1⟩
    unfold twoPhaseChi at hc
    rw [f0, f1] at hc
    split_ifs at hc with hh
    · exact ⟨⟨a0, a1⟩, hh.2, b1⟩
    · exact absurd hc (by decide)
  · rintro ⟨⟨a0, a1⟩, b0, b1⟩
    have f0 : Int.fract (x 0) = x 0 := Int.fract_eq_self.mpr ⟨a0.le, a1⟩
    have f1 : Int.fract (x 1) = x 1 := Int.fract_eq_self.mpr ⟨by linarith, b1⟩
    refine ⟨⟨⟨a0, a1⟩, by linarith, b1⟩, ?_⟩
    unfold twoPhaseChi
    rw [f0, f1, ite_eq_left ⟨a0, b0⟩]

/-- Both phases have volume fraction $1/2$. -/
theorem phaseFraction_twoPhaseChi (s : Fin 2) : phaseFraction twoPhaseChi s = 1 / 2 := by
  have hQ : volume (supercellOpen 2 1) = 1 := by
    have : supercellOpen 2 1 = Set.pi univ (fun _ : Fin 2 => Ioo (0 : ℝ) 1) := by
      ext x; simp [supercellOpen]
    rw [this, Real.volume_pi_Ioo]; simp
  have hS1m : MeasurableSet (supercellOpen 2 1 ∩ twoPhaseChi ⁻¹' {1}) :=
    (measurableSet_supercellOpen 2 1).inter (measurable_twoPhaseChi (measurableSet_singleton 1))
  have h1 : volume (supercellOpen 2 1 ∩ twoPhaseChi ⁻¹' {1}) = ENNReal.ofReal (1 / 2) := by
    rw [supercell_inter_one, (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv,
      Measure.volume_eq_prod, volume_regionBetween_eq_integral (f := fun x => x) (g := fun _ => 1)
        (continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
        (fun x hx => hx.2.le)]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id, integral_id]
    norm_num
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · have key : ∀ v : Fin 2, v = 0 ↔ ¬ v = 1 := by decide
    have hset : supercellOpen 2 1 ∩ twoPhaseChi ⁻¹' {0} =
        supercellOpen 2 1 \ (supercellOpen 2 1 ∩ twoPhaseChi ⁻¹' {1}) := by
      ext x
      simp only [mem_inter_iff, Set.mem_sdiff, mem_preimage, mem_singleton_iff, key]
      tauto
    unfold phaseFraction
    rw [hset, measure_sdiff inter_subset_left hS1m.nullMeasurableSet
      (by rw [h1]; exact ENNReal.ofReal_ne_top), hQ, h1,
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr (by norm_num)) ENNReal.one_ne_top,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · unfold phaseFraction
    rw [h1, ENNReal.toReal_ofReal (by norm_num)]

private lemma bounds_of_mem_triangle {k h : ℤ} {s : Fin 2} {x : Vec 2}
    (hx : x ∈ triangle k h s) :
    (k : ℝ) < x 0 ∧ x 0 < k + 1 ∧ (h : ℝ) < x 1 ∧ x 1 < h + 1 := by
  unfold triangle at hx
  split_ifs at hx
  · obtain ⟨c1, c2, c3⟩ := hx
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨c1, c2, c3⟩ := hx
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma fract_floor_aux {t : ℝ} {k : ℤ} (h0 : (k : ℝ) < t) (h1 : t < k + 1) :
    ⌊t⌋ = k ∧ (⌊t⌋ : ℝ) = k :=
  have hf : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨h0.le, h1⟩
  ⟨hf, by rw [hf]⟩

/-- On the open triangle $(k,h) + T_s$ the phase is $s$. -/
theorem twoPhaseChi_eq_of_mem_triangle {k h : ℤ} {s : Fin 2} {x : Vec 2}
    (hx : x ∈ triangle k h s) : twoPhaseChi x = s := by
  have hb := bounds_of_mem_triangle hx
  have f0 : Int.fract (x 0) = x 0 - k := by
    rw [← Int.self_sub_floor, (fract_floor_aux hb.1 hb.2.1).1]
  have f1 : Int.fract (x 1) = x 1 - h := by
    rw [← Int.self_sub_floor, (fract_floor_aux hb.2.2.1 hb.2.2.2).1]
  unfold twoPhaseChi
  rw [f0, f1]
  unfold triangle at hx
  split_ifs at hx with hs
  · obtain ⟨c1, c2, c3⟩ := hx
    rw [ite_eq_right (by intro hc; linarith [hc.2]), hs]
  · obtain ⟨c1, c2, c3⟩ := hx
    rw [ite_eq_left ⟨c1, c2⟩]
    revert hs; fin_cases s <;> simp

/-- On the open triangle $(k,h) + T_s$ the integer parts are $k$ and $h$. -/
theorem floor_eq_of_mem_triangle {k h : ℤ} {s : Fin 2} {x : Vec 2}
    (hx : x ∈ triangle k h s) : ⌊x 0⌋ = k ∧ ⌊x 1⌋ = h := by
  have hb := bounds_of_mem_triangle hx
  exact ⟨(fract_floor_aux hb.1 hb.2.1).1, (fract_floor_aux hb.2.2.1 hb.2.2.2).1⟩

theorem isOpen_triangle (k h : ℤ) (s : Fin 2) : IsOpen (triangle k h s) := by
  unfold triangle
  split_ifs
  · simp only [ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  · simp only [ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))

theorem measurableSet_triangle (k h : ℤ) (s : Fin 2) : MeasurableSet (triangle k h s) := by
  exact (isOpen_triangle k h s).measurableSet

/-- The triangles with $0 \le k, h < L$ lie in $Q_L$. -/
theorem triangle_subset_supercellOpen {L : ℕ} {k h : ℤ} (hk0 : 0 ≤ k) (hkL : k < L)
    (hh0 : 0 ≤ h) (hhL : h < L) (s : Fin 2) : triangle k h s ⊆ supercellOpen 2 L := by
  intro x hx
  have hb := bounds_of_mem_triangle hx
  have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  have hh0' : (0 : ℝ) ≤ h := by exact_mod_cast hh0
  have hkL' : (k : ℝ) + 1 ≤ L := by
    have : k + 1 ≤ (L : ℤ) := hkL
    exact_mod_cast this
  have hhL' : (h : ℝ) + 1 ≤ L := by
    have : h + 1 ≤ (L : ℤ) := hhL
    exact_mod_cast this
  intro i
  fin_cases i
  · exact ⟨by simp; linarith, by simp; linarith⟩
  · exact ⟨by simp; linarith, by simp; linarith⟩

/-- Distinct triangles of the triangulation are disjoint. -/
theorem disjoint_triangle {k h k' h' : ℤ} {s s' : Fin 2}
    (hne : (k, h, s) ≠ (k', h', s')) : Disjoint (triangle k h s) (triangle k' h' s') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨a, b⟩ := floor_eq_of_mem_triangle hx
  obtain ⟨a', b'⟩ := floor_eq_of_mem_triangle hx'
  have hs := (twoPhaseChi_eq_of_mem_triangle hx).symm.trans (twoPhaseChi_eq_of_mem_triangle hx')
  apply hne
  rw [← a, ← b, ← a', ← b', hs]

/-- Translation of a triangle by an integer vector. -/
theorem mem_triangle_add_int {k h : ℤ} {s : Fin 2} {x : Vec 2} (a b : ℤ) :
    x + ![(a : ℝ), (b : ℝ)] ∈ triangle (k + a) (h + b) s ↔ x ∈ triangle k h s := by
  have e0 : x 0 + (a : ℝ) - ((k : ℝ) + a) = x 0 - k := by ring
  have e1 : x 1 + (b : ℝ) - ((h : ℝ) + b) = x 1 - h := by ring
  have ha0 : (x + ![(a : ℝ), (b : ℝ)]) 0 = x 0 + a := rfl
  have ha1 : (x + ![(a : ℝ), (b : ℝ)]) 1 = x 1 + b := rfl
  unfold triangle
  split_ifs <;> simp only [mem_ofPred_eq, ha0, ha1, Int.cast_add, e0, e1]

/-! ## 5. Telescoping (K4) -/

/-- If unit complex numbers $\rho_0, \dots, \rho_{2L}$ satisfy $\rho_{2L} = \rho_0 z^{-L}$, then
$|1 - z^L|^2 \le 2L \sum_{i < 2L} |\rho_{i+1} - \rho_i|^2$. -/
theorem norm_one_sub_zC_pow_sq_le_telescope (L : ℕ) (ρ : ℕ → ℂ) (hρ : ∀ i, ‖ρ i‖ = 1)
    (hend : ρ (2 * L) = ρ 0 * (zC ^ L)⁻¹) :
    ‖1 - zC ^ L‖ ^ 2 ≤ 2 * L * ∑ i ∈ Finset.range (2 * L), ‖ρ (i + 1) - ρ i‖ ^ 2 := by
  have hw : ‖zC ^ L‖ = 1 := by rw [norm_pow, zC_norm, one_pow]
  have hw0 : zC ^ L ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  have h1 : ‖1 - zC ^ L‖ = ‖ρ (2 * L) - ρ 0‖ := by
    rw [hend]
    have : ρ 0 * (zC ^ L)⁻¹ - ρ 0 = ρ 0 * (zC ^ L)⁻¹ * (1 - zC ^ L) := by
      rw [mul_assoc, mul_sub, mul_one, inv_mul_cancel₀ hw0, mul_sub, mul_one]
    rw [this, norm_mul, norm_mul, norm_inv, hρ 0, hw]
    simp
  have h2 : ρ (2 * L) - ρ 0 = ∑ i ∈ Finset.range (2 * L), (ρ (i + 1) - ρ i) :=
    (Finset.sum_range_sub ρ (2 * L)).symm
  have h3 : ‖1 - zC ^ L‖ ≤ ∑ i ∈ Finset.range (2 * L), ‖ρ (i + 1) - ρ i‖ := by
    rw [h1, h2]; exact norm_sum_le _ _
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 * L)) (fun _ => (1 : ℝ))
    (fun i => ‖ρ (i + 1) - ρ i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h4
  push_cast at h4
  calc ‖1 - zC ^ L‖ ^ 2 ≤ (∑ i ∈ Finset.range (2 * L), ‖ρ (i + 1) - ρ i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ ≤ _ := h4

end GClosure.Example
