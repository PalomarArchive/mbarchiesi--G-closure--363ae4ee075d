module

public import GClosure.Example.ChainDefs
public import GClosure.Example.RefTriangle
public import GClosure.Example.WellsDistance
public import GClosure.Foundations.AffinePullback
public import GClosure.Homogenization.SobolevGluing
public import GClosure.Homogenization.MultiTileGluing
public import GClosure.LocalClosure.GammaBasics

@[expose] public section

/-!
# Section 8: one rotation for each triangle (first step of Lemma 8.3)

Standing objects (`ChainDefs.lean`): `IsPeriodicGradientField L u G` (`G` is an `L`-periodic,
locally square integrable weak gradient of `u` on the plane), `TriangleRigidity K` (rigidity
on the reference triangle `Δ₀ = refTriangle` with constant `K ∈ [0,∞]`; `K = ⊤` is allowed),
`TriangleClose G k h s ρ ε` (`‖ρ‖ = 1` and
`∫_{(k,h)+T_s} |G - R_{ρ z^(k+h)} P_s|² ≤ ε`), `triEnergy k h s G = ∫_{(k,h)+T_s} W_s(G)`.

## Proof routes

* **Competitors.** For `φ ∈ W^{1,4}_per(LQ; ℝ²)` and a slope `ξ`: the component `a` of
  `x ↦ ξ x + φ(x)` is `x ↦ ∑ j, ξ a j * x j + φ(x) a`, with weak gradient `ξ a · + Dφ a ·`
  (`hasWeakGradientOn_linear` in `LocalClosure/GammaBasics.lean`,
  `hasWeakGradientOn_univ_add` in `Homogenization/MultiTileGluing.lean`). `L⁴` on a bounded
  box implies `L²` there (`MemLp.mono_exponent` on a finite measure) and local
  integrability.
* **Pull-back.** Let `T = triangle k h s`, `P = twoPhaseP s`, `aff y = P⁻¹ y + (k,h)`.
  By `preimage_triangle_eq_refTriangle`, `{y | aff y ∈ T} = refTriangle`. Restrict the weak
  gradient from the plane to the open set `T` (`HasWeakGradientOn.restrict` in
  `Homogenization/SobolevGluing.lean`), then apply `HasWeakGradientOn.comp_affine` with
  `M = P⁻¹`: the new gradient is `y ↦ ∑ j, G (aff y) a j * P⁻¹ j i = (G (aff y) * P⁻¹) a i`.
  Membership in `L²(Δ₀)`: `memLp_comp_affine` (`T` lies in a bounded box).
* **K1.** Apply `TriangleRigidity K` to the pulled-back pair: a rotation `R = rotC σ`
  (`isSO2_iff_exists_rotC`) with
  `∫_{Δ₀} |G(aff y) P⁻¹ - R|² ≤ K ∫_{Δ₀} dist(G(aff y) P⁻¹, SO(2))²`.
  By `lintegral_comp_affine` both sides are `ENNReal.ofReal |det P|` times the integrals over
  `T` of the same functions of `x`; `|det P| ∈ (0,∞)` cancels (also when `K = ⊤`).
  Then `dist(B, SO(2))² ≤ 4 g(B)` (`distSO2_sq_le_four_mul_wellDensity`) with `B = G P⁻¹`,
  `g(G P⁻¹) = twoPhaseW s G`, and `|G - R P| = |(G P⁻¹ - R) P| ≤ |G P⁻¹ - R| |P|`
  (`matNorm_mul_le`, `twoPhaseP_inv_mul`). Take `ρ = σ * (zC ^ (k + h))⁻¹`.
  All integrals are lower Lebesgue integrals: `lintegral_mono` needs no measurability.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

/-- The open box `(-R,R)²` is measurable. -/
private lemma measurableSet_box (R : ℝ) :
    MeasurableSet {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R} := by
  have e : {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R} =
      ⋂ i, (fun x : Vec 2 => x i) ⁻¹' Set.Ioo (-R) R := by
    ext x; simp
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (measurable_pi_apply i)

/-- The open box `(-R,R)²` has finite volume. -/
private lemma box_volume_lt_top (R : ℝ) :
    volume {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R} < ⊤ := by
  refine Bornology.IsBounded.measure_lt_top ?_
  refine (Metric.isBounded_closedBall (x := (0 : Vec 2)) (r := |R|)).subset ?_
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have h1 := (hx i).1
  have h2 := (hx i).2
  constructor
  · linarith [le_abs_self R]
  · linarith [le_abs_self R]

private lemma isFiniteMeasure_box (R : ℝ) :
    IsFiniteMeasure (volume.restrict {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R}) :=
  isFiniteMeasure_restrict.mpr (box_volume_lt_top R).ne

/-- `L^p` (`p ≥ 1`) on every box implies local integrability. -/
private lemma locallyIntegrable_of_memLp_box {f : Vec 2 → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : ∀ R > 0, MemLp f p (volume.restrict {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R})) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Vec 2)
  have hR0 : 0 < |r| + 1 := by positivity
  have hsub : K ⊆ {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-(|r| + 1)) (|r| + 1)} := by
    intro x hx i
    have h1 : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp (hr hx)
    have h2 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h2
    have h3 := abs_le.mp (h2.trans h1)
    have h4 := le_abs_self r
    constructor
    · linarith [h3.1]
    · linarith [h3.2]
  have := isFiniteMeasure_box (|r| + 1)
  exact IntegrableOn.mono_set ((hf _ hR0).integrable hp) hsub

/-- A linear function is in `L^p` of every box. -/
private lemma memLp_linear_box (c : Vec 2) (R : ℝ) (p : ℝ≥0∞) :
    MemLp (fun x : Vec 2 => ∑ j, c j * x j) p
      (volume.restrict {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R}) := by
  have := isFiniteMeasure_box R
  have hcont : Continuous (fun x : Vec 2 => ∑ j, c j * x j) := by fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable (|c 0| * |R| + |c 1| * |R|) ?_
  refine (ae_restrict_iff' (measurableSet_box R)).2 (Eventually.of_forall fun x hx => ?_)
  have hb : ∀ i, |x i| ≤ |R| := by
    intro i
    have h1 := (hx i).1
    have h2 := (hx i).2
    rw [abs_le]
    constructor
    · linarith [le_abs_self R]
    · linarith [le_abs_self R]
  rw [Real.norm_eq_abs, Fin.sum_univ_two]
  calc |c 0 * x 0 + c 1 * x 1| ≤ |c 0 * x 0| + |c 1 * x 1| := abs_add_le _ _
    _ = |c 0| * |x 0| + |c 1| * |x 1| := by rw [abs_mul, abs_mul]
    _ ≤ |c 0| * |R| + |c 1| * |R| :=
        add_le_add (mul_le_mul_of_nonneg_left (hb 0) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hb 1) (abs_nonneg _))

/-- A competitor `x ↦ ξ x + φ(x)`, `φ ∈ W^{1,4}_per(LQ; ℝ²)`, gives a periodic gradient field
with `G = ξ + Dφ`. -/
theorem isPeriodicGradientField_of_corrector {L : ℕ} (ξ : Mat 2 2)
    (φ : PeriodicSobolevCorrector 2 2 4 L) :
    IsPeriodicGradientField L (fun x => matVecMul ξ x + φ.val.1 x)
      (fun x => ξ + φ.val.2 x) := by
  have hmap4 := φ.property.2.2.1
  have hgrad4 := φ.property.2.2.2.1
  have hweak := φ.property.2.2.2.2
  have hp24 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  have hmapLoc : ∀ a, LocallyIntegrable (fun x => φ.val.1 x a) volume := fun a =>
    locallyIntegrable_of_memLp_box (p := 4) (by norm_num) fun R hR => hmap4 R hR a
  have hgradLoc : ∀ a i, LocallyIntegrable (fun x => φ.val.2 x a i) volume := fun a i =>
    locallyIntegrable_of_memLp_box (p := 4) (by norm_num) fun R hR => hgrad4 R hR a i
  refine ⟨fun a => ?_, fun R hR a => ?_, fun R hR a i => ?_, ?_⟩
  · have hlin : Continuous (fun x : Vec 2 => ∑ j, ξ a j * x j) := by fun_prop
    have h := GClosure.Homogenization.Variational.hasWeakGradientOn_univ_add
      (u := fun x : Vec 2 => ∑ j, ξ a j * x j) (Du := fun _ => ξ a)
      (v := fun x => φ.val.1 x a) (Dv := fun x i => φ.val.2 x a i)
      hlin.locallyIntegrable (hmapLoc a)
      (fun i => continuous_const.locallyIntegrable) (fun i => hgradLoc a i)
      (hasWeakGradientOn_linear _ (ξ a)) (hweak a)
    exact h
  · have := isFiniteMeasure_box R
    exact (memLp_linear_box (ξ a) R 2).add ((hmap4 R hR a).mono_exponent hp24)
  · have := isFiniteMeasure_box R
    exact (memLp_const (ξ a i)).add ((hgrad4 R hR a i).mono_exponent hp24)
  · intro x i
    show ξ + φ.val.2 (x + Pi.single i (L : ℝ)) = ξ + φ.val.2 x
    rw [φ.property.2.1 x i]

/-- On the triangle `(k,h) + T_s`, the integral of the squared distance of `G P_s⁻¹` to the
rotations is at most four times the energy, by (8.7). -/
theorem lintegral_distSO2_sq_le_triEnergy (G : Vec 2 → Mat 2 2) (k h : ℤ) (s : Fin 2) :
    ∫⁻ x in triangle k h s, ENNReal.ofReal (distSO2 (G x * (twoPhaseP s)⁻¹) ^ 2) ≤
      4 * triEnergy k h s G := by
  unfold triEnergy
  rw [← lintegral_const_mul' 4 _ (by norm_num)]
  refine lintegral_mono fun x => ?_
  have hd := distSO2_sq_le_four_mul_wellDensity (G x * (twoPhaseP s)⁻¹)
  calc ENNReal.ofReal (distSO2 (G x * (twoPhaseP s)⁻¹) ^ 2)
      ≤ ENNReal.ofReal (4 * wellDensity (G x * (twoPhaseP s)⁻¹)) := ENNReal.ofReal_le_ofReal hd
    _ = 4 * ENNReal.ofReal (twoPhaseW s (G x)) := by
        rw [twoPhaseW, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- Each triangle lies in a box. -/
private lemma triangle_subset_box (k h : ℤ) (s : Fin 2) :
    triangle k h s ⊆
      {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-(|(k : ℝ)| + |(h : ℝ)| + 1)) (|(k : ℝ)| + |(h : ℝ)| + 1)} := by
  intro x hx
  have hk1 := neg_abs_le (k : ℝ)
  have hk2 := le_abs_self (k : ℝ)
  have hh1 := neg_abs_le (h : ℝ)
  have hh2 := le_abs_self (h : ℝ)
  have hk0 := abs_nonneg (k : ℝ)
  have hh0 := abs_nonneg (h : ℝ)
  rw [Set.mem_ofPred_eq, Fin.forall_fin_two]
  simp only [Set.mem_Ioo]
  unfold triangle at hx
  split_ifs at hx with hs
  · obtain ⟨h1, h2, h3⟩ := hx
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · obtain ⟨h1, h2, h3⟩ := hx
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- `L^p` on every box gives `L^p` on each triangle. -/
private lemma memLp_triangle {f : Vec 2 → ℝ} {p : ℝ≥0∞}
    (hf : ∀ R > 0, MemLp f p (volume.restrict {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R}))
    (k h : ℤ) (s : Fin 2) : MemLp f p (volume.restrict (triangle k h s)) :=
  MemLp.mono_measure (Measure.restrict_mono (triangle_subset_box k h s) le_rfl)
    (hf _ (by positivity))

private lemma det_twoPhaseP_inv_ne_zero (s : Fin 2) : Matrix.det (twoPhaseP s)⁻¹ ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero (det_twoPhaseP_ne_zero s)

/-- The pull-back of `(u, G)` from the triangle `(k,h) + T_s` to the reference triangle is a
Sobolev pair in `W^{1,2}(Δ₀; ℝ²)`. -/
theorem isSobolevPair_pullback {L : ℕ} {u : Vec 2 → Vec 2} {G : Vec 2 → Mat 2 2}
    (hG : IsPeriodicGradientField L u G) (k h : ℤ) (s : Fin 2) :
    IsSobolevPair refTriangle 2
      (fun y => u (matVecMul (twoPhaseP s)⁻¹ y + ![(k : ℝ), (h : ℝ)]))
      (fun y => G (matVecMul (twoPhaseP s)⁻¹ y + ![(k : ℝ), (h : ℝ)]) * (twoPhaseP s)⁻¹) := by
  have hM := det_twoPhaseP_inv_ne_zero s
  have hpre := preimage_triangle_eq_refTriangle s k h
  have hGM : ∀ a i, MemLp (fun x => (G x * (twoPhaseP s)⁻¹) a i) 2
      (volume.restrict (triangle k h s)) := by
    intro a i
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((memLp_triangle (fun R hR => hG.memLp_grad R hR a 0) k h s).mul_const _).add
      ((memLp_triangle (fun R hR => hG.memLp_grad R hR a 1) k h s).mul_const _)
  refine ⟨fun a => ?_, fun a i => ?_, fun a => ?_⟩
  · have hm := memLp_comp_affine (twoPhaseP s)⁻¹ hM ![(k : ℝ), (h : ℝ)]
      (memLp_triangle (fun R hR => hG.memLp_map R hR a) k h s)
    rw [hpre] at hm
    exact hm
  · have hm := memLp_comp_affine (twoPhaseP s)⁻¹ hM ![(k : ℝ), (h : ℝ)] (hGM a i)
    rw [hpre] at hm
    exact hm
  · have hT := isOpen_triangle k h s
    have hw := GClosure.Homogenization.HasWeakGradientOn.restrict hT (subset_univ _) (hG.weak a)
    have hloc_u : LocallyIntegrableOn (fun x => u x a) (triangle k h s) :=
      (locallyIntegrable_of_memLp_box (p := 2) (by norm_num)
        fun R hR => hG.memLp_map R hR a).locallyIntegrableOn _
    have hloc_G : ∀ i, LocallyIntegrableOn (fun x => G x a i) (triangle k h s) := fun i =>
      (locallyIntegrable_of_memLp_box (p := 2) (by norm_num)
        fun R hR => hG.memLp_grad R hR a i).locallyIntegrableOn _
    have hc := HasWeakGradientOn.comp_affine hT hw hloc_u hloc_G (twoPhaseP s)⁻¹ hM
      ![(k : ℝ), (h : ℝ)]
    rw [hpre] at hc
    simp only [Matrix.mul_apply]
    exact hc

/-- **K1.** Rigidity on the reference triangle with constant `K` gives, on every triangle
`(k,h) + T_s`, a unit complex number `ρ` with
`∫_T |G - R_{ρ z^(k+h)} P_s|² ≤ 4 |P_s|² K ∫_T W_s(G)`. -/
theorem exists_triangleClose_of_triangleRigidity {K : ℝ≥0∞} (hK : TriangleRigidity K)
    {L : ℕ} {u : Vec 2 → Vec 2} {G : Vec 2 → Mat 2 2} (hG : IsPeriodicGradientField L u G)
    (k h : ℤ) (s : Fin 2) :
    ∃ ρ : ℂ, TriangleClose G k h s ρ
      (ENNReal.ofReal (4 * matNorm (twoPhaseP s) ^ 2) * K * triEnergy k h s G) := by
  have hM := det_twoPhaseP_inv_ne_zero s
  have hpre := preimage_triangle_eq_refTriangle s k h
  obtain ⟨R, hR, hineq⟩ := hK (⟨(fun y => u (matVecMul (twoPhaseP s)⁻¹ y + ![(k : ℝ), (h : ℝ)]),
    fun y => G (matVecMul (twoPhaseP s)⁻¹ y + ![(k : ℝ), (h : ℝ)]) * (twoPhaseP s)⁻¹),
    isSobolevPair_pullback hG k h s⟩ : SobolevPair 2 2 refTriangle 2)
  obtain ⟨σ, hσ, rfl⟩ := (isSO2_iff_exists_rotC R).1 hR
  have e1 : ∫⁻ y in refTriangle, ENNReal.ofReal (matNorm
        (G (matVecMul (twoPhaseP s)⁻¹ y + ![(k : ℝ), (h : ℝ)]) * (twoPhaseP s)⁻¹ - rotC σ) ^ 2) =
      ENNReal.ofReal |(Matrix.det (twoPhaseP s)⁻¹)⁻¹| *
        ∫⁻ x in triangle k h s, ENNReal.ofReal (matNorm (G x * (twoPhaseP s)⁻¹ - rotC σ) ^ 2) := by
    rw [← hpre]
    exact lintegral_comp_affine _ hM _ _
      (fun x => ENNReal.ofReal (matNorm (G x * (twoPhaseP s)⁻¹ - rotC σ) ^ 2))
  have e2 : ∫⁻ y in refTriangle, ENNReal.ofReal (distSO2
        (G (matVecMul (twoPhaseP s)⁻¹ y + ![(k : ℝ), (h : ℝ)]) * (twoPhaseP s)⁻¹) ^ 2) =
      ENNReal.ofReal |(Matrix.det (twoPhaseP s)⁻¹)⁻¹| *
        ∫⁻ x in triangle k h s, ENNReal.ofReal (distSO2 (G x * (twoPhaseP s)⁻¹) ^ 2) := by
    rw [← hpre]
    exact lintegral_comp_affine _ hM _ _
      (fun x => ENNReal.ofReal (distSO2 (G x * (twoPhaseP s)⁻¹) ^ 2))
  set c := ENNReal.ofReal |(Matrix.det (twoPhaseP s)⁻¹)⁻¹| with hcdef
  set A := ∫⁻ x in triangle k h s, ENNReal.ofReal (matNorm (G x * (twoPhaseP s)⁻¹ - rotC σ) ^ 2)
    with hAdef
  set B := ∫⁻ x in triangle k h s, ENNReal.ofReal (distSO2 (G x * (twoPhaseP s)⁻¹) ^ 2)
    with hBdef
  have hineq' : c * A ≤ K * (c * B) := by
    rw [← e1, ← e2]
    exact hineq
  have hc0 : c ≠ 0 := by
    rw [hcdef, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (inv_ne_zero hM)
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hAB : A ≤ K * B := by
    have h2 : c * A ≤ c * (K * B) := by
      calc c * A ≤ K * (c * B) := hineq'
        _ = c * (K * B) := mul_left_comm _ _ _
    exact (ENNReal.mul_le_mul_iff_right hc0 hctop).1 h2
  have hBE : B ≤ 4 * triEnergy k h s G := lintegral_distSO2_sq_le_triEnergy G k h s
  have hz0 : zC ≠ 0 := by
    intro h0
    have hn := zC_norm
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hz : zC ^ (k + h) ≠ 0 := zpow_ne_zero _ hz0
  refine ⟨σ * (zC ^ (k + h))⁻¹, ?_, ?_⟩
  · rw [norm_mul, norm_inv, norm_zpow, zC_norm, one_zpow, inv_one, mul_one, hσ]
  · rw [inv_mul_cancel_right₀ hz]
    calc ∫⁻ x in triangle k h s,
          ENNReal.ofReal (matNorm (G x - rotC σ * twoPhaseP s) ^ 2)
        ≤ ∫⁻ x in triangle k h s, ENNReal.ofReal (matNorm (twoPhaseP s) ^ 2) *
            ENNReal.ofReal (matNorm (G x * (twoPhaseP s)⁻¹ - rotC σ) ^ 2) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have heq : G x - rotC σ * twoPhaseP s =
              (G x * (twoPhaseP s)⁻¹ - rotC σ) * twoPhaseP s := by
            rw [sub_mul, mul_assoc, twoPhaseP_inv_mul, mul_one]
          rw [heq]
          have hle := matNorm_mul_le (G x * (twoPhaseP s)⁻¹ - rotC σ) (twoPhaseP s)
          calc matNorm ((G x * (twoPhaseP s)⁻¹ - rotC σ) * twoPhaseP s) ^ 2
              ≤ (matNorm (G x * (twoPhaseP s)⁻¹ - rotC σ) * matNorm (twoPhaseP s)) ^ 2 :=
                pow_le_pow_left₀ (matNorm_nonneg _) hle 2
            _ = matNorm (twoPhaseP s) ^ 2 * matNorm (G x * (twoPhaseP s)⁻¹ - rotC σ) ^ 2 := by
                ring
      _ = ENNReal.ofReal (matNorm (twoPhaseP s) ^ 2) * A :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (matNorm (twoPhaseP s) ^ 2) * (K * B) := by gcongr
      _ ≤ ENNReal.ofReal (matNorm (twoPhaseP s) ^ 2) * (K * (4 * triEnergy k h s G)) := by
          gcongr
      _ = ENNReal.ofReal (4 * matNorm (twoPhaseP s) ^ 2) * K * triEnergy k h s G := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring

end GClosure.Example
