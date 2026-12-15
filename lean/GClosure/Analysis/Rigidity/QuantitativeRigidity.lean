module

public import GClosure.Analysis.Rigidity.DbarEstimate
public import GClosure.Analysis.Rigidity.DistributionalWeyl
public import GClosure.Analysis.Rigidity.HolomorphicLocal
public import GClosure.Analysis.Rigidity.HolomorphicLayers

@[expose] public section

/-!
# A quantitative unit-direction estimate for planar weak gradients

The distributional Cauchy–Riemann defect controls the difference between the
x-partial and a holomorphic map. The modulus defect then controls the difference
between that map and a constant of modulus one.
-/

open Complex MeasureTheory Metric Set

namespace GClosure.Analysis.Rigidity

private theorem sq_le_two_sq_add {a b d : ℝ} (ha : 0 ≤ a) (h : a ≤ b + d) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * d ^ 2 := by
  have hsq := (sq_le_sq₀ ha (ha.trans h)).mpr h
  nlinarith only [hsq, sq_nonneg (b - d)]

private theorem integral_le_two_mul_add {μ : Measure ℂ} {a b d : ℂ → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hd : Integrable d μ)
    (h : ∀ z, a z ≤ 2 * b z + 2 * d z) :
    (∫ z, a z ∂μ) ≤ 2 * (∫ z, b z ∂μ) + 2 * ∫ z, d z ∂μ := by
  calc
    _ ≤ ∫ z, (2 * b z + 2 * d z) ∂μ :=
      integral_mono ha ((hb.const_mul 2).add (hd.const_mul 2)) h
    _ = _ := by
      rw [integral_add (hb.const_mul 2) (hd.const_mul 2), integral_const_mul, integral_const_mul]

/-- The weak x-partial is close in squared L² norm to a constant unit direction
when the Cauchy–Riemann and modulus defects are small. -/
theorem exists_gradient_unit_bound {V : Set ℂ} (hV : IsOpen V) (hc : Convex ℝ V)
    (hb : Bornology.IsBounded V) (hne : V.Nonempty) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u gx gy : ℂ → ℂ) (D : ℂ → ℝ),
      MemLp u 2 (volume.restrict V) →
      MemLp gx 2 (volume.restrict V) →
      MemLp gy 2 (volume.restrict V) →
      HasWeakGradient gx gy u V →
      IntegrableOn D V →
      (∀ z, ‖gx z + Complex.I * gy z‖ ^ 2 ≤ 4 * D z) →
      (∀ z, (‖gx z‖ - 1) ^ 2 ≤ D z) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ (∫ z in V, ‖gx z - c‖ ^ 2) ≤ K * ∫ z in V, D z := by
  obtain ⟨C, hC, hlocal⟩ := exists_local_deriv_bound
  obtain ⟨K, hK, hunit⟩ := Layers.exists_unit_bound hV hc hb hne hC
  refine ⟨8 + 20 * K, by positivity, ?_⟩
  intro u gx gy D hu hx hy hw hD hdefect hmodulus
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨f₀, hf₀, hweak, hdist₀⟩ := exists_dbar_approximation hV hu hx hy hw
  obtain ⟨f, hf, hae⟩ := exists_holomorphic_of_weak_dbar hV hf₀ hweak
  have hfp : MemLp f 2 (volume.restrict V) := (memLp_congr_ae hae).mp hf₀
  have hi₀ : IntegrableOn (fun z => ‖gx z - f₀ z‖ ^ 2) V :=
    (hx.sub hf₀).norm.integrable_sq
  have hi : IntegrableOn (fun z => ‖gx z - f z‖ ^ 2) V :=
    (hx.sub hfp).norm.integrable_sq
  have hj : IntegrableOn (fun z => ‖gx z + I * gy z‖ ^ 2) V :=
    (hx.add (hy.const_mul I)).norm.integrable_sq
  have heq : (∫ z in V, ‖gx z - f₀ z‖ ^ 2) = ∫ z in V, ‖gx z - f z‖ ^ 2 :=
    integral_congr_ae (hae.mono fun z hz => congrArg (fun w => ‖gx z - w‖ ^ 2) hz)
  rw [← ofReal_integral_eq_lintegral_ofReal hi₀ (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun _ => sq_nonneg _), heq]
    at hdist₀
  have hdist : (∫ z in V, ‖gx z - f z‖ ^ 2) ≤ 4 * ∫ z in V, D z := calc
    _ ≤ ∫ z in V, ‖gx z + I * gy z‖ ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => sq_nonneg _))).mp hdist₀
    _ ≤ ∫ z in V, 4 * D z := integral_mono hj (hD.const_mul 4) hdefect
    _ = _ := integral_const_mul 4 D
  have hm : IntegrableOn (fun z => (‖f z‖ - 1) ^ 2) V :=
    (hfp.norm.sub (memLp_const (1 : ℝ))).integrable_sq
  have hmf : (∫ z in V, (‖f z‖ - 1) ^ 2) ≤ 10 * ∫ z in V, D z := by
    have hsplit := integral_le_two_mul_add hm hi hD (fun z => by
      have hnorm := (abs_norm_sub_norm_le (f z) (gx z)).trans_eq (norm_sub_rev (f z) (gx z))
      have htriangle := (abs_sub_le ‖f z‖ ‖gx z‖ 1).trans (add_le_add_left hnorm _)
      have hsq := sq_le_two_sq_add (abs_nonneg _) htriangle
      rw [sq_abs, sq_abs] at hsq
      exact hsq.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hmodulus z) (by norm_num)) _))
    linarith only [hsplit, hdist]
  obtain ⟨c, hnormc, hfc⟩ := hunit f hf hfp
    (fun z r hr hsub => hlocal f z r hr (hf.mono hsub))
  have hic : IntegrableOn (fun z => ‖gx z - c‖ ^ 2) V :=
    (hx.sub (memLp_const c)).norm.integrable_sq
  have hifc : IntegrableOn (fun z => ‖f z - c‖ ^ 2) V :=
    (hfp.sub (memLp_const c)).norm.integrable_sq
  refine ⟨c, hnormc, ?_⟩
  calc
    _ ≤ 2 * (∫ z in V, ‖gx z - f z‖ ^ 2) + 2 * (∫ z in V, ‖f z - c‖ ^ 2) :=
      integral_le_two_mul_add hic hi hifc fun z =>
        sq_le_two_sq_add (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ 2 * (4 * ∫ z in V, D z) + 2 * (K * (10 * ∫ z in V, D z)) :=
      add_le_add (mul_le_mul_of_nonneg_left hdist (by norm_num))
        (mul_le_mul_of_nonneg_left
          (hfc.trans (mul_le_mul_of_nonneg_left hmf hK.le)) (by norm_num))
    _ = _ := by ring

end GClosure.Analysis.Rigidity
