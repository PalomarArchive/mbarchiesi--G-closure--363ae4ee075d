module

public import GClosure.Foundations.LipschitzWeakGradient
public import GClosure.Homogenization.HomogeneousScaling
public import GClosure.LocalClosure.PhaseStability
public import GClosure.LocalClosure.QuasiconvexMidpoint

@[expose] public section

/-!
# Quasiconvexity with periodic Lipschitz tests

Rescale a corrector to have period `1 / N`, and clamp its centered values to a
radius that vanishes at the boundary. The clamping preserves the Lipschitz bound
and changes the gradient only in a collar of volume `O(1 / N)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization (innerClosedCube)
open GClosure.Homogenization.Variational hiding Vec Mat

private lemma lipschitzWith_of_rows {m n : ℕ} {u : Vec n → Vec m} {K : ℝ≥0}
    (hu : ∀ a, LipschitzWith K (fun x => u x a)) : LipschitzWith K u :=
  LipschitzWith.of_dist_le_mul fun x y =>
    (dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)).2 fun a => (hu a).dist_le_mul x y

private lemma unit_periodic_oscillation {m n : ℕ} {p : ℝ≥0∞}
    (Ψ : PeriodicCorrector m n p 1) {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ x y a, |Ψ.value x a - Ψ.value y a| ≤ M * ‖x - y‖) (x : Vec n) (a : Fin m) :
    |Ψ.value x a - Ψ.value 0 a| ≤ M := by
  let y := modSupercellN n 1 x
  have hy : dist y 0 ≤ 1 := by
    refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    have hi := modPeriod1D_mem_Ico (le_refl 1) (x i)
    change |modPeriod1D 1 (x i)| ≤ 1
    rw [abs_of_nonneg hi.1]
    simpa only [Nat.cast_one] using hi.2.le
  have hper : Ψ.value y = Ψ.value x := periodizeSupercellN_eq_self Ψ.periodic_value x
  rw [← hper]
  exact (hlip y 0 a).trans (by
    simpa only [dist_eq_norm, mul_one] using mul_le_mul_of_nonneg_left hy hM)

private lemma gradMatrix_corrector_ae_eq {m n : ℕ} {p : ℝ≥0∞}
    (Ψ : PeriodicCorrector m n p 1) {K : ℝ≥0}
    (hu : ∀ a, LipschitzWith K (fun x => Ψ.value x a))
    (hgrad : ∀ x a i, |Ψ.gradient x a i| ≤ K) :
    gradMatrix Ψ.value =ᵐ[volume.restrict (supercellOpen n 1)] Ψ.gradient := by
  let Q := supercellOpen n 1
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 (volume_supercellOpen_one_ne_top n)
  have hQ : IsOpen Q := isOpen_supercellOpen n 1
  have hentry (a : Fin m) (i : Fin n) :
      ∀ᵐ x ∂volume.restrict Q, gradMatrix Ψ.value x a i = Ψ.gradient x a i := by
    have hweak : HasWeakGradientOn univ (fun x => Ψ.value x a)
        (fun x j => gradMatrix Ψ.value x a j) := by
      refine (hasWeakGradientOn_univ_of_lipschitz (hu a)).congr_ae ?_
      rw [Measure.restrict_univ]
      filter_upwards [(hu a).ae_differentiableAt (μ := volume)] with x hx
      funext j
      exact hx.lineDeriv_eq_fderiv
    have hfirst : IntegrableOn (fun x => gradMatrix Ψ.value x a i) Q volume := by
      refine Integrable.of_bound
        (measurable_fderiv_apply_const ℝ (fun y => Ψ.value y a) (Pi.single i 1)).aestronglyMeasurable
        K (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]
      exact abs_gradMatrix_le_of_lipschitz (lipschitzWith_of_rows hu) x a i
    have hsecondMeas : AEStronglyMeasurable (fun x => Ψ.gradient x a i) (volume.restrict Q) := by
      simpa only [Q, Nat.cast_one] using (Ψ.gradient_memLp_cube a i).aestronglyMeasurable
    have hsecond : IntegrableOn (fun x => Ψ.gradient x a i) Q volume := by
      refine Integrable.of_bound hsecondMeas K (ae_of_all _ fun x => ?_)
      simpa only [Real.norm_eq_abs] using hgrad x a i
    exact HasWeakPartialDerivOn.ae_eq hQ hfirst.locallyIntegrableOn hsecond.locallyIntegrableOn
      (GClosure.Homogenization.HasWeakPartialDerivOn.restrict hQ (subset_univ Q) (hweak i))
      (GClosure.Homogenization.HasWeakPartialDerivOn.restrict
        hQ (subset_univ Q) (Ψ.hasWeakGradient a i))
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (hentry a)] with x hx
  ext a i
  exact hx a i

-- The sup-norm distance to the center measures the margin from each face.
private lemma clamped_unit_cube_test {m n : ℕ} {u : Vec n → Vec m} {K : ℝ≥0}
    (hu : ∀ a, LipschitzWith K (fun x => u x a)) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hsmall : ∀ x a, |u x a - u 0 a| ≤ (K : ℝ) * δ) :
    ∃ φ : ZeroBoundaryLipschitz m n, LipschitzWith K φ.val ∧
      ∀ x ∈ innerClosedCube n (2 * δ), gradMatrix φ.val x = gradMatrix u x := by
  let d : Vec n → ℝ := fun x => dist x (cubeCenter n)
  let r₀ : Vec n → ℝ := fun x => max 0 (1 / 2 - d x)
  let r : Vec n → ℝ := fun x => (K : ℝ) * r₀ x
  have hd : LipschitzWith 1 d := LipschitzWith.dist_left _
  have hr₀ : LipschitzWith 1 r₀ := by
    have hsub : LipschitzWith 1 (fun x => 1 / 2 - d x) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
      simpa only [Real.dist_eq] using hd.dist_le_mul x y
    exact hsub.const_max 0
  have hr : LipschitzWith K r := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := hr₀.dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
    rw [Real.dist_eq]
    change |(K : ℝ) * r₀ x - (K : ℝ) * r₀ y| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg K.coe_nonneg]
    exact mul_le_mul_of_nonneg_left h K.coe_nonneg
  let v : Vec n → Vec m := fun x a => min (r x) (max (-r x) (u x a - u 0 a))
  have hv : LipschitzWith K v := by
    apply lipschitzWith_of_rows
    intro a
    have hshift : LipschitzWith K (fun x => u x a - u 0 a) := by
      simpa only [add_zero] using (hu a).sub (LipschitzWith.const (u 0 a))
    simpa only [v, Pi.neg_apply, max_self] using hr.min (hr.neg.max hshift)
  have hvzero : ∀ x ∉ supercellOpen n 1, v x = 0 := by
    intro x hx
    have hdist : 1 / 2 ≤ d x := by
      by_contra! hdist
      apply hx
      intro i
      have hi := (dist_le_pi_dist x (cubeCenter n) i).trans_lt hdist
      rw [Real.dist_eq, abs_lt] at hi
      change -(1 / 2 : ℝ) < x i - 1 / 2 ∧ x i - 1 / 2 < 1 / 2 at hi
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hz : r x = 0 := by
      simp only [r, r₀, max_eq_left (sub_nonpos.mpr hdist), mul_zero]
    funext a
    simp only [v, hz, neg_zero, Pi.zero_apply]
    exact min_eq_left (le_max_left _ _)
  refine ⟨⟨v, ⟨K, hv⟩, hvzero⟩, hv, fun x hx => ?_⟩
  have hdist : d x ≤ 1 / 2 - 2 * δ := by
    refine (dist_pi_le_iff (by linarith : 0 ≤ 1 / 2 - 2 * δ)).2 fun i => ?_
    rw [Real.dist_eq, abs_le]
    have h₁ : 2 * δ ≤ x i := hx.1 i
    have h₂ : x i ≤ 1 - 2 * δ := hx.2 i
    change -(1 / 2 - 2 * δ) ≤ x i - 1 / 2 ∧ x i - 1 / 2 ≤ 1 / 2 - 2 * δ
    exact ⟨by linarith, by linarith⟩
  have hopen : IsOpen {y | d y < 1 / 2 - δ} := isOpen_lt hd.continuous continuous_const
  ext a i
  have heq : (fun y => v y a) =ᶠ[𝓝 x] fun y => u y a - u 0 a := by
    filter_upwards [hopen.mem_nhds (show d x < 1 / 2 - δ by linarith)] with y hy
    have hyMargin : δ ≤ 1 / 2 - d y := by
      change d y < 1 / 2 - δ at hy
      linarith
    have hrad : (K : ℝ) * δ ≤ r y :=
      mul_le_mul_of_nonneg_left (hyMargin.trans (le_max_right _ _)) K.coe_nonneg
    have hy' := abs_le.mp ((hsmall y a).trans hrad)
    change min (r y) (max (-r y) (u y a - u 0 a)) = u y a - u 0 a
    rw [max_eq_right hy'.1, min_eq_right hy'.2]
  change fderiv ℝ (fun y => v y a) x (Pi.single i 1) =
    fderiv ℝ (fun y => u y a) x (Pi.single i 1)
  rw [heq.fderiv_eq, fderiv_sub_const]

private lemma rescaled_periodic_test {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Ψ : PeriodicCorrector m n p 1) (K : ℝ≥0)
    (hlip : ∀ x y a, |Ψ.value x a - Ψ.value y a| ≤ (K : ℝ) * ‖x - y‖)
    (hgrad : ∀ x a i, |Ψ.gradient x a i| ≤ K) {N : ℕ} (hN : 4 ≤ N) :
    ∃ φ : ZeroBoundaryLipschitz m n, LipschitzWith K φ.val ∧
      ∀ᵐ y ∂volume.restrict (innerClosedCube n (2 * (N : ℝ)⁻¹)),
        gradMatrix φ.val y = Ψ.gradient ((N : ℝ) • y) := by
  have hN₁ : 1 ≤ N := by omega
  let c : ℝ := N
  let δ : ℝ := c⁻¹
  have hc : 0 < c := Nat.cast_pos.mpr (by omega)
  have hc₄ : 4 ≤ c := by
    change (4 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hδ : 0 < δ := inv_pos.mpr hc
  have hδ₄ : δ ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ hc (by norm_num)).2 hc₄
  let Z := (Ψ.toPeriod N).rescaleToUnit hN₁
  have hZlip (a : Fin m) : LipschitzWith K (fun x => Z.value x a) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |c⁻¹ * Ψ.value (c • x) a - c⁻¹ * Ψ.value (c • y) a| ≤ (K : ℝ) * ‖x - y‖
    rw [← mul_sub, abs_mul, abs_of_pos hδ]
    have h := hlip (c • x) (c • y) a
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h
    calc
      _ ≤ c⁻¹ * ((K : ℝ) * (c * ‖x - y‖)) := mul_le_mul_of_nonneg_left h hδ.le
      _ = (c⁻¹ * c) * ((K : ℝ) * ‖x - y‖) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc.ne', one_mul]
  have hZsmall (x : Vec n) (a : Fin m) : |Z.value x a - Z.value 0 a| ≤ (K : ℝ) * δ := by
    change |c⁻¹ * Ψ.value (c • x) a - c⁻¹ * Ψ.value (c • 0) a| ≤ (K : ℝ) * c⁻¹
    rw [smul_zero, ← mul_sub, abs_mul, abs_of_pos hδ, mul_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_left (unit_periodic_oscillation Ψ K.coe_nonneg hlip _ a) hδ.le
  obtain ⟨φ, hφ, hagree⟩ := clamped_unit_cube_test hZlip hδ hδ₄ hZsmall
  have hZgrad := gradMatrix_corrector_ae_eq Z hZlip (fun x a i => hgrad (c • x) a i)
  let I := innerClosedCube n (2 * δ)
  have hI : MeasurableSet I := measurableSet_Icc
  have hsub : I ⊆ supercellOpen n 1 := innerClosedCube_subset_cube (by positivity)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ae_restrict_mem hI, ae_restrict_of_ae_restrict_of_subset hsub hZgrad] with y hy hy'
  exact (hagree y hy).trans hy'

private lemma periodic_test_collar_estimate {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {W : Mat m n → ℝ} (hg : InGrowthClass p α₁ α₂ α₃ W) (hq : IsQuasiconvex W) (ξ : Mat m n)
    (Ψ : PeriodicCorrector m n p 1) {B : ℝ} (hB : 0 ≤ B)
    {N : ℕ} (hN : 4 ≤ N) (φ : ZeroBoundaryLipschitz m n)
    (hbound : ∀ x, W (ξ + gradMatrix φ.val x) ≤ B)
    (hgrad : ∀ᵐ y ∂volume.restrict (innerClosedCube n (2 * (N : ℝ)⁻¹)),
      gradMatrix φ.val y = Ψ.gradient ((N : ℝ) • y)) :
    ENNReal.ofReal (W ξ) ≤ (∫⁻ y in supercellOpen n 1, ENNReal.ofReal (W (ξ + Ψ.gradient y))) +
      ENNReal.ofReal (B * (4 * n) / (N : ℝ)) := by
  let Q := supercellOpen n 1
  let c : ℝ := N
  let δ : ℝ := c⁻¹
  let I := innerClosedCube n (2 * δ)
  let F := fun x => W (ξ + gradMatrix φ.val x)
  let E := fun y => ENNReal.ofReal (W (ξ + Ψ.gradient y))
  have hN₁ : 1 ≤ N := by omega
  have hc : 0 < c := Nat.cast_pos.mpr (by omega)
  have hc₄ : 4 ≤ c := by
    change (4 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hδ : 0 < δ := inv_pos.mpr hc
  have hδ₄ : δ ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ hc (by norm_num)).2 hc₄
  have hI : MeasurableSet I := measurableSet_Icc
  have hIQ : I ⊆ Q := innerClosedCube_subset_cube (by positivity)
  have hFnonneg (x : Vec n) : 0 ≤ F x := (hg.2.2.2.2 _).1
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 (volume_supercellOpen_one_ne_top n)
  have hFint : IntegrableOn F Q volume :=
    Integrable.of_bound (hg.2.2.2.1.measurable.comp
      ((continuous_const.add continuous_id).measurable.comp
        (measurable_gradMatrix φ.val))).aestronglyMeasurable B
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg x)]; exact hbound x)
  have hinner : ∫⁻ y in I, ENNReal.ofReal (F y) = ∫⁻ y in I, E (c • y) :=
    lintegral_congr_ae (hgrad.mono fun y hy => by simp only [F, E, c, hy])
  have hperiod : ∫⁻ y in Q, E (c • y) = ∫⁻ y in Q, E y :=
    lintegral_unitCube_comp_smul_of_periodic hN₁ (G := E) fun y a =>
      congrArg (fun A => ENNReal.ofReal (W (ξ + A)))
        (periodic_latVec_of_unit Ψ.gradient_add_single_one y a)
  have hcollar : ∫⁻ y in Q \ I, ENNReal.ofReal (F y) ≤ ENNReal.ofReal (B * (4 * n) / c) := by
    have hvol : volume (Q \ I) ≤ ENNReal.ofReal (2 * n * (2 * δ)) :=
      volume_cube_sdiff_innerClosedCube_le (by positivity) (by linarith)
    calc
      _ ≤ ∫⁻ _ in Q \ I, ENNReal.ofReal B :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hbound x)
      _ = ENNReal.ofReal B * volume (Q \ I) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (2 * n * (2 * δ)) :=
        mul_le_mul_of_nonneg_left hvol zero_le
      _ = _ := by rw [← ENNReal.ofReal_mul hB]; congr 1; dsimp [δ]; ring
  calc
    ENNReal.ofReal (W ξ) ≤ ENNReal.ofReal (∫ y in Q, F y) :=
      ENNReal.ofReal_le_ofReal (hq ξ φ hFint)
    _ = ∫⁻ y in Q, ENNReal.ofReal (F y) :=
      ofReal_integral_eq_lintegral_ofReal hFint (ae_of_all _ hFnonneg)
    _ = (∫⁻ y in I, ENNReal.ofReal (F y)) + ∫⁻ y in Q \ I, ENNReal.ofReal (F y) := by
      rw [← lintegral_inter_add_sdiff _ Q hI, inter_eq_right.mpr hIQ]
    _ ≤ (∫⁻ y in Q, E (c • y)) + ENNReal.ofReal (B * (4 * n) / c) := by
      rw [hinner]
      exact add_le_add (lintegral_mono_set hIQ) hcollar
    _ = _ := by rw [hperiod]

/-- A quasiconvex density is bounded above at `ξ` by the energy of a periodic Lipschitz corrector. -/
theorem quasiconvex_le_periodic {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α₁ α₂ α₃ : ℝ} (hp : 1 < p) (hpt : p ≠ ⊤) {W : Mat m n → ℝ}
    (hg : InGrowthClass p α₁ α₂ α₃ W) (hq : IsQuasiconvex W) (ξ : Mat m n)
    (Ψ : PeriodicCorrector m n p 1) {M : ℝ} (hM : 0 < M)
    (hlip : ∀ x y a, |Ψ.value x a - Ψ.value y a| ≤ M * ‖x - y‖)
    (hgrad : ∀ x a i, |Ψ.gradient x a i| ≤ M) :
    ENNReal.ofReal (W ξ) ≤ ∫⁻ y in supercellOpen n 1, ENNReal.ofReal (W (ξ + Ψ.gradient y)) := by
  let K : ℝ≥0 := ⟨M, hM.le⟩
  let R := ∑ a : Fin m, ∑ i : Fin n, (|ξ a i| + M)
  let B := α₃ * (1 + R ^ p.toReal)
  let e := ∫⁻ y in supercellOpen n 1, ENNReal.ofReal (W (ξ + Ψ.gradient y))
  have hB : 0 ≤ B := mul_nonneg hg.2.2.1.le
    (add_nonneg zero_le_one (Real.rpow_nonneg (by dsimp [R]; positivity) _))
  have hP : 0 ≤ p.toReal := (ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans hp)) hpt).le
  have htest (φ : ZeroBoundaryLipschitz m n) (hφ : LipschitzWith K φ.val) (x : Vec n) :
      W (ξ + gradMatrix φ.val x) ≤ B := by
    have hR : matNorm (ξ + gradMatrix φ.val x) ≤ R :=
      frobeniusNorm_add_le_of_abs_le ξ _ (M := M) (abs_gradMatrix_le_of_lipschitz hφ x)
    exact (hg.2.2.2.2 _).2.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_rpow (matNorm_nonneg _) hR hP)) hg.2.2.1.le)
  have hL (N : ℕ) (hN : 4 ≤ N) :
      ENNReal.ofReal (W ξ) ≤ e + ENNReal.ofReal (B * (4 * n) / (N : ℝ)) := by
    obtain ⟨φ, hφ, hgradφ⟩ := rescaled_periodic_test Ψ K hlip hgrad hN
    exact periodic_test_collar_estimate hg hq ξ Ψ hB hN φ (htest φ hφ) hgradφ
  have ht := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (B * (4 * n)))
  rw [ENNReal.ofReal_zero] at ht
  have hlim : Tendsto (fun N : ℕ => e + ENNReal.ofReal (B * (4 * n) / (N : ℝ))) atTop (𝓝 e) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := e)).add ht
  exact ge_of_tendsto hlim ((eventually_ge_atTop 4).mono fun N hN => hL N hN)

end GClosure.Registry
