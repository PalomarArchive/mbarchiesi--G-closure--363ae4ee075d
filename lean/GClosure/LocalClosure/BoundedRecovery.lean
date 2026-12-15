module

public import GClosure.LocalClosure.BoxRecoveryBound
public import GClosure.LocalClosure.UrysohnClass
public import GClosure.Homogenization.InteriorStrongConvergence
public import GClosure.Analysis.Compactness.EllipticPdes.Analysis.SmoothCutoff

@[expose] public section

/-!
# Uniform Sobolev bounds for recovery on boxes

Energy coercivity bounds the gradient. Interior strong convergence and the box value estimate
then bound the full Sobolev norm in terms of the limit norm and the energy bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization (W1pFunction)
open GClosure.Homogenization.Variational (abs_entry_le_frobeniusNorm integralMulCLM
  tendsto_eLpNorm_mul_cutoff_of_weak tendsto_toWeakSpace_iff)

variable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec n)}

omit [Fact (1 ≤ p)] in
private theorem eLpNorm_value_eq (v : SobolevPair m n U p) (a : Fin m) :
    eLpNorm (v.toSobolevMap a).toFun p (volume.restrict U) =
      ENNReal.ofReal ‖v.lpData.1 a‖ := by
  simp only [SobolevPair.toSobolevMap, SobolevPair.lpData, Lp.norm_toLp,
    ENNReal.ofReal_toReal (v.property.1 a).eLpNorm_ne_top]

omit [Fact (1 ≤ p)] in
private theorem eLpNorm_gradient_eq (v : SobolevPair m n U p) (a : Fin m) (i : Fin n) :
    eLpNorm (fun x => (v.toSobolevMap a).grad x i) p (volume.restrict U) =
      ENNReal.ofReal ‖v.lpData.2 a i‖ := by
  simp only [SobolevPair.toSobolevMap, SobolevPair.lpData, Lp.norm_toLp,
    ENNReal.ofReal_toReal (v.property.2.1 a i).eLpNorm_ne_top]

private theorem eLpNorm_value_le (v : SobolevPair m n U p) (a : Fin m) :
    eLpNorm (v.toSobolevMap a).toFun p (volume.restrict U) ≤ ENNReal.ofReal ‖v.lpData‖ := by
  rw [eLpNorm_value_eq]
  exact ENNReal.ofReal_le_ofReal ((norm_le_pi_norm _ a).trans (norm_fst_le _))

private theorem eLpNorm_gradient_le (v : SobolevPair m n U p) (a : Fin m) (i : Fin n) :
    eLpNorm (fun x => (v.toSobolevMap a).grad x i) p (volume.restrict U) ≤
      ENNReal.ofReal ‖v.lpData‖ := by
  rw [eLpNorm_gradient_eq]
  exact ENNReal.ofReal_le_ofReal
    ((norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ a).trans (norm_snd_le _)))

/-- Weak Sobolev convergence gives strong convergence of the values on an interior set. -/
private theorem tendsto_eLpNorm_value_sub_on_inner {v : ℕ → SobolevPair m n U p}
    {u : SobolevPair m n U p} (hpt : p ≠ ⊤) (hU : IsOpen U) (hUfin : volume U ≠ ⊤)
    {V K : Set (Vec n)} (hV : IsOpen V) (hK : IsCompact K) (hVK : V ⊆ K) (hKU : K ⊆ U)
    (hv : SobolevWeaklyConverges v u) (a : Fin m) :
    Tendsto (fun k => eLpNorm (((v k).toSobolevMap a).toFun - (u.toSobolevMap a).toFun)
      p (volume.restrict V)) atTop (𝓝 0) := by
  have hp : 1 ≤ p := Fact.out
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUfin
  let w (k : ℕ) := ((v k).toSobolevMap a).sub hp (u.toSobolevMap a)
  have hw (k : ℕ) : (w k).toFun = ((v k).toSobolevMap a).toFun - (u.toSobolevMap a).toFun :=
    funext fun x => W1pFunction.sub_toFun hp _ _ x
  have hwg (k : ℕ) (i : Fin n) : (fun x => (w k).grad x i) =
      (fun x => ((v k).toSobolevMap a).grad x i) - fun x => (u.toSobolevMap a).grad x i :=
    funext fun x => W1pFunction.sub_grad hp _ _ x i
  obtain ⟨D, hD⟩ := exists_norm_le_of_tendsto_weakSpace hv
  let A := ENNReal.ofReal D + ENNReal.ofReal ‖u.lpData‖
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hwA (k : ℕ) : eLpNorm (w k).toFun p (volume.restrict U) ≤ A := by
    rw [hw k]
    exact (eLpNorm_sub_le hp).trans (add_le_add
      ((eLpNorm_value_le (v k) a).trans (ENNReal.ofReal_le_ofReal (hD k))) (eLpNorm_value_le u a))
  have hwGA (k : ℕ) (i : Fin n) : eLpNorm (fun x => (w k).grad x i) p (volume.restrict U) ≤ A := by
    rw [hwg k i]
    exact (eLpNorm_sub_le hp).trans (add_le_add
      ((eLpNorm_gradient_le (v k) a i).trans (ENNReal.ofReal_le_ofReal (hD k)))
      (eLpNorm_gradient_le u a i))
  have hweak (φ : Vec n → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
      Tendsto (fun k => ∫ x in U, φ x * (w k).toFun x) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
    let T := integralMulCLM (volume.restrict U) p φ hφ.aestronglyMeasurable C
      (fun x => by simpa only [Real.norm_eq_abs] using hC x)
    let P : SobolevLpData m n U p →L[ℝ] Lp ℝ p (volume.restrict U) :=
      (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ _ _)
    have htest := (tendsto_toWeakSpace_iff.mp hv) (T.comp P)
    have he (k : ℕ) : (w k).memLp.toLp (w k).toFun = P (v k).lpData - P u.lpData := by
      have hvu := ((v k).toSobolevMap a).memLp.sub (u.toSobolevMap a).memLp
      exact ((w k).memLp.toLp_congr hvu (Eventually.of_forall (congrFun (hw k)))).trans
        (MemLp.toLp_sub ((v k).toSobolevMap a).memLp (u.toSobolevMap a).memLp)
    have hrep (k : ℕ) : ∫ x in U, φ x * (w k).toFun x =
        (T.comp P) (v k).lpData - (T.comp P) u.lpData := by
      change (∫ x in U, φ x * (w k).toFun x) = T (P (v k).lpData) - T (P u.lpData)
      rw [← map_sub, ← he k]
      change (∫ x in U, φ x * (w k).toFun x) =
        ∫ x in U, φ x * (w k).memLp.toLp (w k).toFun x
      refine integral_congr_ae ?_
      filter_upwards [(w k).memLp.coeFn_toLp] with x hx
      rw [hx]
    simp_rw [hrep]
    simpa only [sub_self] using htest.sub_const ((T.comp P) u.lpData)
  obtain ⟨χ, hχ, hχc, hχU, hχK, hχI⟩ := EllipticPdes.exists_contDiff_one_on_compact hK hU hKU
  have hχ1 (x : Vec n) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (hχI x).1]
    exact (hχI x).2
  obtain ⟨L, hL⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  have hL' (x : Vec n) (i : Fin n) : |fderiv ℝ χ x (basisVec i)| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ χ x).le_opNorm (basisVec i)).trans
      (by simpa [basisVec, Pi.norm_single] using hL x)
  have hlim := (tendsto_eLpNorm_mul_cutoff_of_weak hU.measurableSet hUfin hp hpt w hA
    hwA hwGA hweak hχ hχc hχU hχ1 hL').2
  have hle (k : ℕ) : eLpNorm (w k).toFun p (volume.restrict V) ≤
      eLpNorm (fun x => χ x * (w k).toFun x) p volume := by
    refine (eLpNorm_congr_ae ((ae_restrict_mem hV.measurableSet).mono fun x hx => ?_)).trans_le
      (eLpNorm_restrict_le _ _ _ _)
    simp only [hχK x (hVK hx), one_mul]
  simpa only [hw] using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hle

/-- A weakly convergent sequence with bounded energy on a box is eventually bounded in Sobolev
norm by a constant depending only on the norm bound of the limit and the energy bound. -/
theorem exists_box_recovery_bound {α₁ α₂ α₃ : ℝ} (hp : 1 < p) (hpt : p ≠ ⊤)
    (hU : IsOpenBox U) (B : ℝ) (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    ∃ R : ℝ, ∀ (f : ℕ → Vec n → Mat m n → ℝ) (v : ℕ → SobolevPair m n U p)
      (u : SobolevPair m n U p), (∀ k, InGrowthClassOn p α₁ α₂ α₃ U (f k)) →
      SobolevWeaklyConverges v u → ‖u.lpData‖ ≤ B →
      (∀ᶠ k in atTop, integralFunctional (f k) U (v k).val.2 ≤ C) →
      ∀ᶠ k in atTop, ‖(v k).lpData‖ ≤ R := by
  obtain ⟨V, K, A, L, hV, hK, hVK, hKU, hA, hL, hbound⟩ := exists_box_value_bound hpt hU
  let D := (max ((C.toReal + α₂ * (volume U).toReal) / α₁) 0) ^ (1 / p.toReal)
  have hD₀ : 0 ≤ D := Real.rpow_nonneg (le_max_right _ _) _
  let M := A * ((1 + ENNReal.ofReal B) + L * ∑ _ : Fin n, ENNReal.ofReal D)
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top hA (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top hL (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)⟩)
  refine ⟨max M.toReal D, fun f v u hf hv hu hE => ?_⟩
  have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpt
  have hgrad (k : ℕ) (hk : integralFunctional (f k) U (v k).val.2 ≤ C) (a : Fin m) (i : Fin n) :
      ‖(v k).lpData.2 a i‖ ≤ D := by
    have hk' : integralFunctional (f k) U (v k).val.2 ≤ ENNReal.ofReal C.toReal := by
      rwa [ENNReal.ofReal_toReal hC]
    have hg := lintegral_matNorm_rpow_le hU.volume_ne_top (hf k) (v k).val.2
      ENNReal.toReal_nonneg hk'
    refine norm_toLp_le_of_lintegral_le hpt ((v k).property.2.1 a i) (le_max_right _ _) ?_
    exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
      (abs_entry_le_frobeniusNorm ((v k).val.2 x) a i) hr.le)).trans hg
  have hinterior : ∀ᶠ k in atTop, ∀ a : Fin m,
      eLpNorm ((v k).toSobolevMap a).toFun p (volume.restrict V) ≤ 1 + ENNReal.ofReal B := by
    refine Filter.eventually_all.mpr fun a => ?_
    have hlim := tendsto_eLpNorm_value_sub_on_inner hpt hU.isOpen hU.volume_ne_top
      hV hK hVK hKU hv a
    have huV : eLpNorm (u.toSobolevMap a).toFun p (volume.restrict V) ≤ ENNReal.ofReal B :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono (hVK.trans hKU) le_rfl)).trans
        ((eLpNorm_value_le u a).trans (ENNReal.ofReal_le_ofReal hu))
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one))] with k hk
    have hadd := eLpNorm_add_le (f := ((v k).toSobolevMap a).toFun - (u.toSobolevMap a).toFun)
      (g := (u.toSobolevMap a).toFun) (μ := volume.restrict V) hp.le
    rw [sub_add_cancel] at hadd
    exact hadd.trans (add_le_add hk.le huV)
  filter_upwards [hE, hinterior] with k hkE hkV
  have hvalue (a : Fin m) : ‖(v k).lpData.1 a‖ ≤ M.toReal := by
    have hg (i : Fin n) : eLpNorm (fun x => ((v k).toSobolevMap a).grad x i)
        p (volume.restrict U) ≤ ENNReal.ofReal D := by
      rw [eLpNorm_gradient_eq]
      exact ENNReal.ofReal_le_ofReal (hgrad k hkE a i)
    have hnorm : eLpNorm ((v k).toSobolevMap a).toFun p (volume.restrict U) ≤ M :=
      (hbound ((v k).toSobolevMap a)).trans (mul_le_mul_right
        (add_le_add (hkV a) (mul_le_mul_right (Finset.sum_le_sum fun i _ => hg i) L)) A)
    rw [eLpNorm_value_eq] at hnorm
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hM hnorm
  rw [Prod.norm_def]
  refine max_le_max
    ((pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr hvalue)
    ((pi_norm_le_iff_of_nonneg hD₀).mpr fun a => ?_)
  exact (pi_norm_le_iff_of_nonneg hD₀).mpr (hgrad k hkE a)

end GClosure.Registry
