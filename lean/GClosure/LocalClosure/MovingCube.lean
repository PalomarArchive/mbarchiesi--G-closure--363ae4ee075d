module

public import GClosure.LocalClosure.DomainIndependence
public import GClosure.LocalClosure.GammaUrysohn

@[expose] public section

/-!
# Weak Sobolev convergence on moving cubes

For cubes of fixed side length, strong convergence of the values and a uniform bound on the
gradients survive restriction and rescaling with varying centers. An affine limit permits the
pulled-back sequence to be normalized without changing its gradients.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization (W1pFunction)
open GClosure.Homogenization.Variational hiding Mat Vec

private theorem lintegral_abs_rpow_eq_enorm_toLp {n : ℕ} {μ : Measure (Vec n)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {g : Vec n → ℝ} (hg : MemLp g p μ) :
    (∫⁻ x, ENNReal.ofReal (|g x| ^ p.toReal) ∂μ) = ‖hg.toLp g‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [Lp.enorm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hg.aestronglyMeasurable,
    one_div, ENNReal.rpow_inv_rpow hP.ne']
  exact lintegral_congr fun x => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hP.le]

private theorem integral_abs_rpow_eq_toReal {n : ℕ} {μ : Measure (Vec n)} {g : Vec n → ℝ}
    (hg : AEStronglyMeasurable g μ) (P : ℝ) :
    (∫ x, |g x| ^ P ∂μ) = (∫⁻ x, ENNReal.ofReal (|g x| ^ P) ∂μ).toReal := by
  refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _)
    ?_
  simpa only [Real.norm_eq_abs] using (hg.norm.aemeasurable.pow_const P).aestronglyMeasurable

/-- Pull back a sequence along moving cubes and normalize its affine limit, preserving the
pulled-back gradients. The side length is fixed throughout the sequence. -/
theorem exists_weak_moving_cube {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpt : p ≠ ⊤) {U : Set (Vec n)} {u : SobolevPair m n U p}
    {v : ℕ → SobolevPair m n U p} (hv : SobolevWeaklyConverges v u)
    (hs : ∀ a : Fin m, Tendsto (fun k =>
      ∫⁻ x in U, ENNReal.ofReal (|(v k).val.1 x a - u.val.1 x a| ^ p.toReal)) atTop (𝓝 0))
    {ξ : Mat m n} (hu : ∀ x, u.val.2 x = ξ) {r : ℝ} (hr : 0 < r) (z : ℕ → Vec n)
    (hz : ∀ k, affMap r (z k) '' supercellOpen n 1 ⊆ U) :
    ∃ w : ℕ → SobolevPair m n (supercellOpen n 1) p,
      SobolevWeaklyConverges w (SobolevPair.ofSobolevMap (affineSobolevMap p ξ)) ∧
      ∀ k y, (w k).val.2 y = (v k).val.2 (affMap r (z k) y) := by
  let Q := supercellOpen n 1
  have hOpen (k : ℕ) : IsOpen (affMap r (z k) '' Q) := by
    rw [← coe_affHomeomorph r hr.ne' (z k)]
    exact (affHomeomorph r hr.ne' (z k)).isOpenMap _ (isOpen_supercellOpen n 1)
  let pull (k : ℕ) (b : SobolevPair m n U p) : SobolevMap m n Q p :=
    (pullPair hr (z k) rfl (SobolevPair.ofSobolevMap fun a =>
      (b.toSobolevMap a).restrict (hOpen k) (hz k))).toSobolevMap
  let affine := affineSobolevMap p ξ
  let w (k : ℕ) : SobolevMap m n Q p := fun a =>
    (((pull k (v k)) a).sub Fact.out (pull k u a)).add Fact.out (affine a)
  have hwVal (k : ℕ) (a : Fin m) (y : Vec n) :
      (w k a).toFun y - (affine a).toFun y =
        r⁻¹ * ((v k).val.1 (affMap r (z k) y) a - u.val.1 (affMap r (z k) y) a) := by
    simp only [w, W1pFunction.add_toFun, add_sub_cancel_right, W1pFunction.sub_toFun]
    change r⁻¹ * (v k).val.1 (affMap r (z k) y) a -
      r⁻¹ * u.val.1 (affMap r (z k) y) a = _
    rw [mul_sub]
  have hwGrad (k : ℕ) (a : Fin m) (i : Fin n) (y : Vec n) :
      (w k a).grad y i = (v k).val.2 (affMap r (z k) y) a i := by
    simp only [w, W1pFunction.add_grad, Pi.add_apply, W1pFunction.sub_grad,
      affine, affineSobolevMap_grad]
    change (v k).val.2 (affMap r (z k) y) a i - u.val.2 (affMap r (z k) y) a i + ξ a i = _
    rw [hu, sub_add_cancel]
  let J := ENNReal.ofReal ((r ^ n)⁻¹)
  have hPull (k : ℕ) (g : Vec n → ℝ≥0∞) :
      (∫⁻ y in Q, g (affMap r (z k) y)) ≤ J * ∫⁻ x in U, g x := by
    rw [lintegral_comp_affMap hr (z k) Q g]
    exact mul_le_mul' le_rfl (lintegral_mono_set (hz k))
  have hVal (a : Fin m) : Tendsto (fun k =>
      ∫ y in Q, |(w k a).toFun y - (affine a).toFun y| ^ p.toReal) atTop (𝓝 0) := by
    let M := ENNReal.ofReal (r⁻¹ ^ p.toReal)
    have hlim : Tendsto (fun k => M * J * ∫⁻ x in U,
        ENNReal.ofReal (|(v k).val.1 x a - u.val.1 x a| ^ p.toReal)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := M * J) (hs a)
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    have hlin : Tendsto (fun k => ∫⁻ y in Q,
        ENNReal.ofReal (|(w k a).toFun y - (affine a).toFun y| ^ p.toReal)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => zero_le) fun k => ?_
      simp_rw [hwVal, abs_mul, abs_of_pos (inv_pos.mpr hr),
        Real.mul_rpow (inv_nonneg.mpr hr.le) (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
      exact mul_le_mul' le_rfl
        (hPull k (fun x => ENNReal.ofReal (|(v k).val.1 x a - u.val.1 x a| ^ p.toReal)))
    have hlimReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlin
    refine (by simpa only [Function.comp_def, ENNReal.toReal_zero] using hlimReal :
      Tendsto (fun k => (∫⁻ y in Q,
        ENNReal.ofReal (|(w k a).toFun y - (affine a).toFun y| ^ p.toReal)).toReal)
        atTop (𝓝 0)).congr fun k => ?_
    exact (integral_abs_rpow_eq_toReal
      (((w k a).memLp.sub (affine a).memLp).aestronglyMeasurable) p.toReal).symm
  obtain ⟨R, hR⟩ := hv.exists_bound
  let C := J * ENNReal.ofReal R ^ p.toReal
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
  have hGrad (k : ℕ) (a : Fin m) (i : Fin n) :
      (∫ y in Q, |(w k a).grad y i| ^ p.toReal) ≤ C.toReal := by
    rw [integral_abs_rpow_eq_toReal ((w k a).gradMemLp i).aestronglyMeasurable]
    apply ENNReal.toReal_mono hC
    simp_rw [hwGrad]
    refine (hPull k (fun x => ENNReal.ofReal (|(v k).val.2 x a i| ^ p.toReal))).trans
      (mul_le_mul' le_rfl ?_)
    rw [lintegral_abs_rpow_eq_enorm_toLp hpt ((v k).property.2.1 a i), ← ofReal_norm]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) ENNReal.toReal_nonneg
    calc
      ‖((v k).lpData).2 a i‖ ≤ ‖((v k).lpData).2 a‖ := norm_le_pi_norm _ i
      _ ≤ ‖((v k).lpData).2‖ := norm_le_pi_norm _ a
      _ ≤ ‖(v k).lpData‖ := norm_snd_le _
      _ ≤ R := hR k
  refine ⟨fun k => SobolevPair.ofSobolevMap (w k), ?_, fun k y => ?_⟩
  · exact weaklyConverges_of_tendsto_value_of_bounded_grad hp hpt hVal hGrad
  · ext a i
    exact hwGrad k a i y

end GClosure.Registry
