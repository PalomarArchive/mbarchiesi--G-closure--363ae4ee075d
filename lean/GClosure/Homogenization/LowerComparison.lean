module

public import GClosure.Homogenization.ContinuityReduction
public import GClosure.Homogenization.BoundedSlopeReplacementVarying
public import GClosure.Homogenization.WeakSobolevComparison
public import GClosure.Homogenization.MultiTileGluing

@[expose] public section

/-!
# The lower comparison estimate (Propositions 5.1 and 5.3, lower half)

This file proves `LowerComparison p fSeq f ξ` from Γ-convergence, coercivity and growth of the
densities `fSeq k`, and upper growth of the limit density `f`
(`lowerComparison_of_gammaConverges`). This is the common analytic content of Proposition 5.1
(`prop:lower`) and of the lower bound in Proposition 5.3 (`prop:fixed`) of `G_closure.tex`.

The proof follows the paper, except that the bounded-slope replacement of step 2 is the
sequential form of Lemma 3.1 (it passes to a subsequence):
1. nearly optimal correctors for `c_{L k}(f_{σ k}, ξ)`;
2. bounded-slope replacement (Lemma 3.1, varying period);
3. uniform epi-liminf on the anchored bounded-slope class (Lemma 4.1);
4. on every unit tile, the comparison map is glued to the affine-periodic competitor in a
   collar of width `δ`, and the tiles are assembled into a new periodic corrector
   (`exists_periodicCorrector_of_tile_maps`);
5. the collar contributes at most `C (1 + (m n (M + 32))^p) · 2 n δ`.
-/

open MeasureTheory Set Filter Topology GClosure.Foundations GClosure.Homogenization
open scoped ENNReal NNReal

noncomputable section

namespace GClosure.Homogenization.Variational

/-! ## 1. Elementary helpers -/

/-- Sum of the absolute values of the entries of a matrix. -/
def matAbsSum {m n : ℕ} (ξ : Mat m n) : ℝ := ∑ a, ∑ i, |ξ a i|

lemma matAbsSum_nonneg {m n : ℕ} (ξ : Mat m n) : 0 ≤ matAbsSum ξ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma row_abs_sum_le_matAbsSum {m n : ℕ} (ξ : Mat m n) (a : Fin m) :
    ∑ i, |ξ a i| ≤ matAbsSum ξ :=
  Finset.single_le_sum (f := fun a => ∑ i, |ξ a i|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)

lemma abs_entry_le_matAbsSum {m n : ℕ} (ξ : Mat m n) (a : Fin m) (i : Fin n) :
    |ξ a i| ≤ matAbsSum ξ :=
  (Finset.single_le_sum (f := fun i => |ξ a i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans (row_abs_sum_le_matAbsSum ξ a)

/-- A constant function as a Sobolev function on the unit cube. -/
def constW1p (n : ℕ) (p : ℝ≥0∞) (c : ℝ) : W1pFunction (cube n 1) p where
  toFun _ := c
  grad _ _ := 0
  memLp := by
    have : IsFiniteMeasure (volume.restrict (cube n 1)) :=
      isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
    exact memLp_const c
  gradMemLp _ := MemLp.zero'
  hasWeakGradient := by
    have h := HasWeakGradientOn.of_contDiff (U := cube n 1)
      (contDiff_const (𝕜 := ℝ) (c := c) (n := 1))
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply] at h
    exact h

@[simp] lemma constW1p_toFun (n : ℕ) (p : ℝ≥0∞) (c : ℝ) (x : Vec n) :
    (constW1p n p c).toFun x = c := rfl

@[simp] lemma constW1p_grad (n : ℕ) (p : ℝ≥0∞) (c : ℝ) (x : Vec n)
    (i : Fin n) : (constW1p n p c).grad x i = 0 := rfl

/-- The center of the unit cube. -/
def cubeCenter (n : ℕ) : Vec n := fun _ => (1 / 2 : ℝ)

/-! ## 2. The collar cutoff and the collar volume -/

lemma tsupport_unitCubeCollarCutoff_subset {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    tsupport (unitCubeCollarCutoff n δ) ⊆ innerClosedCube n (δ / 2) :=
  closure_minimal (fun _ hx => Classical.byContradiction fun hnot =>
    hx (unitCubeCollarCutoff_eq_zero_outside_half n hδ hnot)) isClosed_Icc

lemma fderiv_unitCubeCollarCutoff_eq_zero_of_mem {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {x : Vec n}
    (hx : x ∈ innerClosedCube n δ) : fderiv ℝ (unitCubeCollarCutoff n δ) x = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  refine Filter.Eventually.of_forall fun y => ?_
  rw [unitCubeCollarCutoff_eq_one_on_inner n hδ hx]
  exact (unitCubeCollarCutoff_mem_Icc n δ y).2

lemma innerClosedCube_subset_cube {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    innerClosedCube n δ ⊆ cube n 1 := by
  intro x hx i
  have h1 := hx.1 i
  have h2 := hx.2 i
  dsimp only at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The collar `(0,1)ⁿ \ [δ, 1-δ]ⁿ` has volume at most `2 n δ`. -/
lemma volume_cube_sdiff_innerClosedCube_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    volume (cube n 1 \ innerClosedCube n δ) ≤ ENNReal.ofReal (2 * n * δ) := by
  have hmeas : MeasurableSet (innerClosedCube n δ) := measurableSet_Icc
  have h1 := measure_sdiff_add_inter (μ := volume) (cube n 1) hmeas
  rw [inter_eq_right.mpr (innerClosedCube_subset_cube hδ)] at h1
  have hvolQ : volume (cube n 1) = 1 := by
    rw [volume_supercellOpen n zero_le_one]; simp
  have hvolI : volume (innerClosedCube n δ) = ENNReal.ofReal ((1 - 2 * δ) ^ n) := by
    rw [innerClosedCube, Real.volume_Icc_pi, ENNReal.ofReal_pow (by linarith)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2
    ring
  have hbern : (1 : ℝ) ≤ 2 * n * δ + (1 - 2 * δ) ^ n := by
    have h := one_add_mul_le_pow (a := -2 * δ) (by linarith) n
    have he : (1 + -2 * δ) = 1 - 2 * δ := by ring
    rw [he] at h
    linarith
  have h2n : 0 ≤ 2 * (n : ℝ) * δ :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) hδ.le
  have hpow : 0 ≤ (1 - 2 * δ) ^ n := pow_nonneg (by linarith) n
  apply ENNReal.le_of_add_le_add_right (a := volume (innerClosedCube n δ))
    (by rw [hvolI]; exact ENNReal.ofReal_ne_top)
  rw [h1, hvolQ, hvolI, ← ENNReal.ofReal_add h2n hpow, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hbern

/-- Choose a collar whose contribution to the tile comparison is at most ε.
Its width depends only on the growth and slope bounds, dimensions and tolerance. -/
theorem exists_tile_collar {m n : ℕ} {p : ℝ≥0∞} {C K ε : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      ENNReal.ofReal (C * (1 + (m * n * (K + 32)) ^ p.toReal)) *
        volume (cube n 1 \ innerClosedCube n δ) ≤ ENNReal.ofReal ε := by
  let B := C * (1 + (m * n * (K + 32)) ^ p.toReal)
  have hB : 0 ≤ B := by unfold B; positivity
  let D := B * (2 * n)
  have hD : 0 ≤ D := by unfold D; positivity
  let δ := min (1 / 8) (ε / (D + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hDδ : D * δ ≤ ε := by
    calc D * δ ≤ (D + 1) * δ := by gcongr; linarith
      _ ≤ ε := (le_div_iff₀' (by positivity : 0 < D + 1)).mp (min_le_right _ _)
  refine ⟨δ, hδ, hδ', ?_⟩
  calc _ ≤ ENNReal.ofReal B * ENNReal.ofReal (2 * n * δ) :=
          mul_le_mul_of_nonneg_left (volume_cube_sdiff_innerClosedCube_le hδ (by linarith))
            zero_le
    _ = ENNReal.ofReal (D * δ) := by
        rw [← ENNReal.ofReal_mul hB, show D = B * (2 * n) from rfl, mul_assoc B (2 * n) δ]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hDδ

/-! ## 3. Tile maps -/

/-- The affine-periodic tile map `x ↦ ξ (x + z) + Φ (x + z)` on the unit cube. -/
def PeriodicCorrector.tileMap {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ} (ξ : Mat m n)
    (Φ : PeriodicCorrector m n p L) (z : Fin n → Fin L) : SobolevMap m n (cube n 1) p :=
  fun a => (affineW1p p (fun i => ξ a i) (fun i => ((z i : ℕ) : ℝ))).add Fact.out (Φ.tileW1p z a)

lemma PeriodicCorrector.tileMap_toFun {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
    (ξ : Mat m n) (Φ : PeriodicCorrector m n p L) (z : Fin n → Fin L) (a : Fin m) (x : Vec n) :
    (Φ.tileMap ξ z a).toFun x =
      (∑ i, ξ a i * (x i + ((z i : ℕ) : ℝ))) + Φ.value (fun i => x i + ((z i : ℕ) : ℝ)) a := by
  change (affineW1p p (fun i => ξ a i) (fun i => ((z i : ℕ) : ℝ))).toFun x +
    (Φ.tileW1p z a).toFun x = _
  rw [affineW1p_toFun, PeriodicCorrector.tileW1p_toFun]

lemma PeriodicCorrector.tileMap_grad {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
    (ξ : Mat m n) (Φ : PeriodicCorrector m n p L) (z : Fin n → Fin L) (a : Fin m) (x : Vec n)
    (i : Fin n) :
    (Φ.tileMap ξ z a).grad x i = ξ a i + Φ.gradient (fun i => x i + ((z i : ℕ) : ℝ)) a i := by
  change (affineW1p p (fun i => ξ a i) (fun i => ((z i : ℕ) : ℝ))).grad x i +
    (Φ.tileW1p z a).grad x i = _
  rw [affineW1p_grad, PeriodicCorrector.tileW1p_grad]

/-- The tile map normalized to vanish at the center of the cube. -/
def PeriodicCorrector.anchoredTileMap {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
    (ξ : Mat m n) (Φ : PeriodicCorrector m n p L) (z : Fin n → Fin L) :
    SobolevMap m n (cube n 1) p :=
  fun a => (Φ.tileMap ξ z a).sub Fact.out
    (constW1p n p ((Φ.tileMap ξ z a).toFun (cubeCenter n)))

lemma PeriodicCorrector.anchoredTileMap_toFun {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
    (ξ : Mat m n) (Φ : PeriodicCorrector m n p L) (z : Fin n → Fin L) (a : Fin m) (x : Vec n) :
    (Φ.anchoredTileMap ξ z a).toFun x =
      (Φ.tileMap ξ z a).toFun x - (Φ.tileMap ξ z a).toFun (cubeCenter n) := by
  simp only [PeriodicCorrector.anchoredTileMap, W1pFunction.sub_toFun]
  rfl

lemma PeriodicCorrector.anchoredTileMap_grad {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
    (ξ : Mat m n) (Φ : PeriodicCorrector m n p L) (z : Fin n → Fin L) (a : Fin m) (x : Vec n)
    (i : Fin n) :
    (Φ.anchoredTileMap ξ z a).grad x i = ξ a i + Φ.gradient (fun i => x i + ((z i : ℕ) : ℝ)) a i := by
  simp only [PeriodicCorrector.anchoredTileMap, W1pFunction.sub_grad, constW1p_grad, sub_zero]
  exact PeriodicCorrector.tileMap_grad ξ Φ z a x i

/-- The anchored tile maps of a Lipschitz corrector with bounded gradient lie in the class
`K_{M + |ξ|₁}`. -/
lemma PeriodicCorrector.isAnchoredBoundedSlope_anchoredTileMap {m n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {L : ℕ} (ξ : Mat m n) (Φ : PeriodicCorrector m n p L) {M : ℝ}
    (hΦ_lip : ∀ x y a, |Φ.value x a - Φ.value y a| ≤ M * ‖x - y‖)
    (hΦ_grad : ∀ x a i, |Φ.gradient x a i| ≤ M) (z : Fin n → Fin L) :
    IsAnchoredBoundedSlope (M + matAbsSum ξ) (Φ.anchoredTileMap ξ z) := by
  refine ⟨fun a => ?_, fun a x _ y _ => ?_, fun a i x _ => ?_⟩
  · rw [PeriodicCorrector.anchoredTileMap_toFun]
    exact sub_self _
  · rw [PeriodicCorrector.anchoredTileMap_toFun, PeriodicCorrector.anchoredTileMap_toFun,
      sub_sub_sub_cancel_right, PeriodicCorrector.tileMap_toFun,
      PeriodicCorrector.tileMap_toFun]
    have hshift : (fun i => x i + ((z i : ℕ) : ℝ)) - (fun i => y i + ((z i : ℕ) : ℝ)) = x - y := by
      ext i; simp
    have hΦ := hΦ_lip (fun i => x i + ((z i : ℕ) : ℝ)) (fun i => y i + ((z i : ℕ) : ℝ)) a
    rw [hshift] at hΦ
    have haff : |(∑ i, ξ a i * (x i + ((z i : ℕ) : ℝ))) - ∑ i, ξ a i * (y i + ((z i : ℕ) : ℝ))|
        ≤ matAbsSum ξ * ‖x - y‖ := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |ξ a i * (x i + ((z i : ℕ) : ℝ)) - ξ a i * (y i + ((z i : ℕ) : ℝ))|
          ≤ ∑ i, |ξ a i| * ‖x - y‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have he : ξ a i * (x i + ((z i : ℕ) : ℝ)) - ξ a i * (y i + ((z i : ℕ) : ℝ)) =
                ξ a i * (x - y) i := by simp; ring
            rw [he, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [← Real.norm_eq_abs]
            exact norm_le_pi_norm (x - y) i
        _ = (∑ i, |ξ a i|) * ‖x - y‖ := by rw [Finset.sum_mul]
        _ ≤ matAbsSum ξ * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (row_abs_sum_le_matAbsSum ξ a) (norm_nonneg _)
    have he : (∑ i, ξ a i * (x i + ((z i : ℕ) : ℝ))) + Φ.value (fun i => x i + ((z i : ℕ) : ℝ)) a -
        ((∑ i, ξ a i * (y i + ((z i : ℕ) : ℝ))) + Φ.value (fun i => y i + ((z i : ℕ) : ℝ)) a) =
        ((∑ i, ξ a i * (x i + ((z i : ℕ) : ℝ))) - ∑ i, ξ a i * (y i + ((z i : ℕ) : ℝ))) +
        (Φ.value (fun i => x i + ((z i : ℕ) : ℝ)) a - Φ.value (fun i => y i + ((z i : ℕ) : ℝ)) a) := by
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    linarith
  · rw [PeriodicCorrector.anchoredTileMap_grad]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_entry_le_matAbsSum ξ a i, hΦ_grad (fun i => x i + ((z i : ℕ) : ℝ)) a i]

/-- Tile identity: the supercell energy of a corrector is the average of the energies of its
anchored tile maps. -/
lemma supercellEnergy_eq_average_anchoredTileMap {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
    (g : PeriodicDensity m n) (ξ : Mat m n) (Φ : PeriodicCorrector m n p L) :
    supercellEnergy g L ξ Φ = (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ *
      ∑ z : Fin n → Fin L, functional g (cube n 1) (Φ.anchoredTileMap ξ z) := by
  unfold supercellEnergy functional integralEnergy
  congr 1
  rw [lintegral_cube_eq_sum_tiles]
  refine Finset.sum_congr rfl fun z _ => lintegral_congr fun y => ?_
  rw [PeriodicDensity.apply_add_latVec]
  congr 2
  ext a i
  show ξ a i + Φ.gradient (y + latVec (natVec z)) a i = (Φ.anchoredTileMap ξ z a).grad y i
  rw [PeriodicCorrector.anchoredTileMap_grad, add_latVec_natVec]

/-- Averaging a constant over the `Lⁿ` tiles. -/
lemma average_tiles_add_const {n L : ℕ} (hL : 1 ≤ L) (F : (Fin n → Fin L) → ℝ≥0∞) (B : ℝ≥0∞) :
    (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ * ∑ z, (F z + B) =
      (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ * ∑ z, F z + B := by
  have hA0 : ENNReal.ofReal ((L : ℝ) ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos (by exact_mod_cast hL) n)).ne'
  have hcard : ((Fintype.card (Fin n → Fin L) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((L : ℝ) ^ n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← ENNReal.ofReal_natCast]
    push_cast
    rfl
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, hcard,
    ← mul_assoc, ENNReal.inv_mul_cancel hA0 ENNReal.ofReal_ne_top, one_mul]

/-! ## 4. Gluing on one tile -/

/-- The glued tile map `U + θ_δ (V - U)`. -/
def gluedTileMap {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ} (hδ : 0 < δ)
    (U V : SobolevMap m n (cube n 1) p) : SobolevMap m n (cube n 1) p :=
  fun a => W1pFunction.glueWithCutoff Fact.out (U a) (V a) (unitCubeCollarCutoff_contDiff n δ)
    (unitCubeCollarCutoff_hasCompactSupport n hδ)

lemma gluedTileMap_eq_outer {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ} (hδ : 0 < δ)
    (U V : SobolevMap m n (cube n 1) p) (a : Fin m) {x : Vec n}
    (hx : x ∉ innerClosedCube n (δ / 2)) :
    (gluedTileMap hδ U V a).toFun x = (U a).toFun x ∧
      ∀ i, (gluedTileMap hδ U V a).grad x i = (U a).grad x i :=
  W1pFunction.glueWithCutoff_eq_outer_of_notMem_tsupport Fact.out (U a) (V a) _ _
    (fun h => hx (tsupport_unitCubeCollarCutoff_subset hδ h))

lemma gluedTileMap_grad_inner {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ} (hδ : 0 < δ)
    (U V : SobolevMap m n (cube n 1) p) {x : Vec n} (hx : x ∈ innerClosedCube n δ) :
    (gluedTileMap hδ U V).gradient x = V.gradient x := by
  ext a i
  show (gluedTileMap hδ U V a).grad x i = (V a).grad x i
  rw [gluedTileMap, W1pFunction.glueWithCutoff_grad,
    unitCubeCollarCutoff_eq_one_on_inner n hδ hx, fderiv_unitCubeCollarCutoff_eq_zero_of_mem hδ hx]
  simp

lemma abs_gluedTileMap_grad_le {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ} (hδ : 0 < δ)
    (U V : SobolevMap m n (cube n 1) p) {K η : ℝ} (hηδ : η ≤ δ) {x : Vec n}
    (hU : ∀ a i, |(U a).grad x i| ≤ K) (hV : ∀ a i, |(V a).grad x i| ≤ K)
    (hUV : ∀ a, |(V a).toFun x - (U a).toFun x| ≤ η) (a : Fin m) (i : Fin n) :
    |(gluedTileMap hδ U V a).grad x i| ≤ K + 32 := by
  rw [gluedTileMap, W1pFunction.glueWithCutoff_grad]
  have hθ := unitCubeCollarCutoff_mem_Icc n δ x
  have hd : |(fderiv ℝ (unitCubeCollarCutoff n δ) x) (basisVec i)| ≤ 32 / δ :=
    unitCubeCollarCutoff_deriv_bound n hδ x i
  set θ := unitCubeCollarCutoff n δ x
  set d := (fderiv ℝ (unitCubeCollarCutoff n δ) x) (basisVec i)
  have h1 : |θ * (V a).grad x i| ≤ θ * K := by
    rw [abs_mul, abs_of_nonneg hθ.1]
    exact mul_le_mul_of_nonneg_left (hV a i) hθ.1
  have h2 : |(1 - θ) * (U a).grad x i| ≤ (1 - θ) * K := by
    rw [abs_mul, abs_of_nonneg (by linarith [hθ.2])]
    exact mul_le_mul_of_nonneg_left (hU a i) (by linarith [hθ.2])
  have h3 : |((V a) x - (U a) x) * d| ≤ 32 := by
    rw [abs_mul]
    calc |(V a) x - (U a) x| * |d| ≤ δ * (32 / δ) :=
          mul_le_mul ((hUV a).trans hηδ) hd (abs_nonneg _) hδ.le
      _ = 32 := by field_simp
  calc _ ≤ |θ * (V a).grad x i| + |(1 - θ) * (U a).grad x i| + |((V a) x - (U a) x) * d| :=
        abs_add_three _ _ _
    _ ≤ θ * K + (1 - θ) * K + 32 := by linarith
    _ = K + 32 := by ring

/-- **Tile energy estimate.** The `f`-energy of the glued tile map is at most the energy of the
inner map plus the collar contribution. -/
theorem integralEnergy_gluedTileMap_le {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : PeriodicDensity m n} {C : ℝ} (hC : 0 ≤ C) (hf_up : HasUpperPGrowth f p C)
    {δ : ℝ} (hδ : 0 < δ) (U V : SobolevMap m n (cube n 1) p) {K η : ℝ}
    (hηδ : η ≤ δ)
    (hU : ∀ a i, ∀ x ∈ cube n 1, |(U a).grad x i| ≤ K)
    (hV : ∀ a i, ∀ x ∈ cube n 1, |(V a).grad x i| ≤ K)
    (hUV : ∀ a, ∀ x ∈ cube n 1, |(V a).toFun x - (U a).toFun x| ≤ η) :
    integralEnergy f (cube n 1) (gluedTileMap hδ U V).gradient ≤
      functional f (cube n 1) V +
        ENNReal.ofReal (C * (1 + (m * n * (K + 32)) ^ p.toReal)) *
          volume (cube n 1 \ innerClosedCube n δ) := by
  have hI : MeasurableSet (innerClosedCube n δ) := measurableSet_Icc
  have hQ : MeasurableSet (cube n 1) := measurableSet_supercellOpen n 1
  unfold integralEnergy functional
  rw [← lintegral_inter_add_sdiff _ (cube n 1) hI]
  refine add_le_add ?_ ?_
  · calc ∫⁻ x in cube n 1 ∩ innerClosedCube n δ,
          ENNReal.ofReal (f.toFun x ((gluedTileMap hδ U V).gradient x))
        = ∫⁻ x in cube n 1 ∩ innerClosedCube n δ, ENNReal.ofReal (f.toFun x (V.gradient x)) := by
          refine setLIntegral_congr_fun (hQ.inter hI) fun x hx => ?_
          rw [gluedTileMap_grad_inner hδ U V hx.2]
      _ ≤ ∫⁻ x in cube n 1, ENNReal.ofReal (f.toFun x (V.gradient x)) :=
          lintegral_mono_set inter_subset_left
      _ = integralEnergy f (cube n 1) V.gradient := rfl
  · set B := C * (1 + (m * n * (K + 32)) ^ p.toReal)
    calc ∫⁻ x in cube n 1 \ innerClosedCube n δ,
          ENNReal.ofReal (f.toFun x ((gluedTileMap hδ U V).gradient x))
        ≤ ∫⁻ _ in cube n 1 \ innerClosedCube n δ, ENNReal.ofReal B := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (hQ.diff hI), ae_restrict_of_ae hf_up] with x hx hfx
          refine ENNReal.ofReal_le_ofReal ((hfx _).trans ?_)
          refine mul_le_mul_of_nonneg_left ?_ hC
          have hent : ∀ a i, |(gluedTileMap hδ U V).gradient x a i| ≤ K + 32 := fun a i =>
            abs_gluedTileMap_grad_le hδ U V hηδ (fun a i => hU a i x hx.1)
              (fun a i => hV a i x hx.1) (fun a => hUV a x hx.1) a i
          have hfrob : frobeniusNorm ((gluedTileMap hδ U V).gradient x) ≤ m * n * (K + 32) := by
            refine (frobeniusNorm_le_sum_abs _).trans ?_
            calc ∑ a : Fin m, ∑ i : Fin n, |(gluedTileMap hδ U V).gradient x a i|
                ≤ ∑ _a : Fin m, ∑ _i : Fin n, (K + 32) :=
                  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hent a i
              _ = m * n * (K + 32) := by simp; ring
          have := Real.rpow_le_rpow (frobeniusNorm_nonneg _) hfrob
            (ENNReal.toReal_nonneg (a := p))
          linarith
      _ = ENNReal.ofReal B * volume (cube n 1 \ innerClosedCube n δ) := setLIntegral_const _ _

/-! ## 5. One period: comparison of cell energies -/

/-- **Lower comparison at a fixed period.** Let `Φ` be an `L`-periodic corrector which is
`M`-Lipschitz with gradient entries bounded by `M`. If every anchored map of slope
`M + |ξ|₁` admits an `η`-close comparison map whose `f`-energy is at most its `g`-energy
plus `η`, then `c_L(f, ξ)` is at most the `g`-energy of `Φ` plus `η` plus a collar error. -/
theorem cellEnergy_le_of_tile_comparison {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {g f : PeriodicDensity m n} {C : ℝ} (hC : 0 ≤ C) (hf_up : HasUpperPGrowth f p C)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) (Φ : PeriodicCorrector m n p L) {M : ℝ} (hM : 0 ≤ M)
    (hΦ_lip : ∀ x y a, |Φ.value x a - Φ.value y a| ≤ M * ‖x - y‖)
    (hΦ_grad : ∀ x a i, |Φ.gradient x a i| ≤ M)
    {η δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hηδ : η ≤ δ)
    (hcomp : ∀ u : SobolevMap m n (cube n 1) p, IsAnchoredBoundedSlope (M + matAbsSum ξ) u →
      ∃ v : SobolevMap m n (cube n 1) p, IsAnchoredBoundedSlope (M + matAbsSum ξ) v ∧
        (∀ a, ∀ x ∈ cube n 1, |(v a).toFun x - (u a).toFun x| ≤ η) ∧
        functional f (cube n 1) v ≤ functional g (cube n 1) u + ENNReal.ofReal η) :
    cellEnergy p f L ξ ≤ supercellEnergy g L ξ Φ + (ENNReal.ofReal η +
      ENNReal.ofReal (C * (1 + (m * n * (M + matAbsSum ξ + 32)) ^ p.toReal)) *
        volume (cube n 1 \ innerClosedCube n δ)) := by
  classical
  have hp : 1 ≤ p := Fact.out
  set K := M + matAbsSum ξ with hK_def
  have hK : 0 ≤ K := add_nonneg hM (matAbsSum_nonneg ξ)
  set B := ENNReal.ofReal η + ENNReal.ofReal (C * (1 + (m * n * (K + 32)) ^ p.toReal)) *
        volume (cube n 1 \ innerClosedCube n δ) with hB_def
  have hu : ∀ z, IsAnchoredBoundedSlope K (Φ.anchoredTileMap ξ z) := fun z =>
    Φ.isAnchoredBoundedSlope_anchoredTileMap ξ hΦ_lip hΦ_grad z
  choose v hv_cls hv_close hv_en using fun z => hcomp _ (hu z)
  let κ : (Fin n → Fin L) → Fin m → ℝ := fun z a => (Φ.tileMap ξ z a).toFun (cubeCenter n)
  let V : (Fin n → Fin L) → SobolevMap m n (cube n 1) p := fun z a =>
    (v z a).add hp (constW1p n p (κ z a))
  have hV_val : ∀ z a x, (V z a).toFun x = (v z a).toFun x + κ z a := fun _ _ _ => rfl
  have hV_grad : ∀ z a x i, (V z a).grad x i = (v z a).grad x i := by
    intro z a x i
    show (v z a).grad x i + (constW1p n p (κ z a)).grad x i = _
    simp
  let w : (Fin n → Fin L) → SobolevMap m n (cube n 1) p := fun z =>
    gluedTileMap hδ (Φ.tileMap ξ z) (V z)
  have hw_val : ∀ z a, ∀ x ∈ cube n 1, x ∉ innerClosedCube n (δ / 2) →
      (w z a).toFun x = (∑ i, ξ a i * (x i + (z i : ℕ))) +
        Φ.value (fun i => x i + ((z i : ℕ) : ℝ)) a := by
    intro z a x _ hx
    rw [(gluedTileMap_eq_outer hδ _ _ a hx).1, PeriodicCorrector.tileMap_toFun]
  have hw_grad : ∀ z a i, ∀ x ∈ cube n 1, x ∉ innerClosedCube n (δ / 2) →
      (w z a).grad x i = ξ a i + Φ.gradient (fun i => x i + ((z i : ℕ) : ℝ)) a i := by
    intro z a i x _ hx
    rw [(gluedTileMap_eq_outer hδ _ _ a hx).2 i, PeriodicCorrector.tileMap_grad]
  obtain ⟨Φ', hΦ'_en, -, -⟩ :=
    exists_periodicCorrector_of_tile_maps hp_top hL ξ Φ hδ hδ' w hw_val hw_grad
  have htile : ∀ z, integralEnergy f (cube n 1) (w z).gradient ≤
      functional g (cube n 1) (Φ.anchoredTileMap ξ z) + B := by
    intro z
    have hFV : functional f (cube n 1) (V z) = functional f (cube n 1) (v z) := by
      unfold functional
      congr 1
      ext x a i
      exact hV_grad z a x i
    have hglue := integralEnergy_gluedTileMap_le (f := f) (K := K) (η := η) hC hf_up hδ (Φ.tileMap ξ z) (V z) hηδ
      (fun a i x _ => by
        rw [PeriodicCorrector.tileMap_grad]
        refine (abs_add_le _ _).trans ?_
        linarith [abs_entry_le_matAbsSum ξ a i, hΦ_grad (fun i => x i + ((z i : ℕ) : ℝ)) a i])
      (fun a i x hx => by rw [hV_grad]; exact (hv_cls z).2.2 a i x hx)
      (fun a x hx => by
        have h := hv_close z a x hx
        rw [PeriodicCorrector.anchoredTileMap_toFun] at h
        rw [hV_val]
        convert h using 2
        ring)
    rw [hFV] at hglue
    refine hglue.trans ?_
    rw [hB_def, ← add_assoc]
    exact add_le_add_left (hv_en z) _
  calc cellEnergy p f L ξ ≤ supercellEnergy f L ξ Φ' := cellEnergy_le_competitor _ _ _ _
    _ = (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ *
          ∑ z : Fin n → Fin L, integralEnergy f (cube n 1) (w z).gradient := hΦ'_en f
    _ ≤ (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ *
          ∑ z : Fin n → Fin L, (functional g (cube n 1) (Φ.anchoredTileMap ξ z) + B) := by
        gcongr with z
        exact htile z
    _ = supercellEnergy g L ξ Φ + B := by
        rw [average_tiles_add_const hL, ← supercellEnergy_eq_average_anchoredTileMap]

/-! ## 6. The lower comparison -/

/-- **Lower comparison (Proposition 5.1 and the lower half of Proposition 5.3).**
If `fSeq k` Γ-converges to `f`, the densities `fSeq k` satisfy the common growth bounds
`HasPGrowth (fSeq k) p α₁ α₂ α₃` and `f` has upper `p`-growth, then along every subsequence
`σ` and every choice of periods `L k ≥ 1`, frequently
`c_{L k}(f, ξ) ≤ c_{L k}(f_{σ k}, ξ) + ε`. -/
theorem lowerComparison_of_gammaConverges {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {α₁ α₂ α₃ C_f : ℝ}
    (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) (hf_up : HasUpperPGrowth f p C_f)
    (hΓ : SequentialGammaConverges p fSeq f) (ξ : Mat m n) :
    LowerComparison p fSeq f ξ := by
  intro σ hσ L hL ε hε
  -- a nonnegative upper-growth constant for `f`
  set C := max C_f 1 with hC_def
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  have hf_up' : HasUpperPGrowth f p C := by
    filter_upwards [hf_up] with x hx A
    refine (hx A).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact add_nonneg zero_le_one (Real.rpow_nonneg (frobeniusNorm_nonneg _) _)
  -- Step 1: nearly optimal correctors
  have hα₃ : 0 < α₃ := (hf 0).alpha3_pos
  set B₀ := α₃ * (1 + frobeniusNorm ξ ^ p.toReal) with hB₀_def
  have hB₀ : 0 ≤ B₀ :=
    mul_nonneg hα₃.le (add_nonneg zero_le_one (Real.rpow_nonneg (frobeniusNorm_nonneg _) _))
  have hε4 : 0 < ε / 4 := by linarith
  have hex : ∀ k, ∃ φ : PeriodicCorrector m n p (L k),
      supercellEnergy (fSeq (σ k)) (L k) ξ φ ≤
        cellEnergy p (fSeq (σ k)) (L k) ξ + ENNReal.ofReal (ε / 4) := by
    intro k
    have hfin := cellEnergy_ne_top_of_upper_growth p (fSeq (σ k)) (hf (σ k)).upper (hL k) ξ
    have hlt : cellEnergy p (fSeq (σ k)) (L k) ξ <
        cellEnergy p (fSeq (σ k)) (L k) ξ + ENNReal.ofReal (ε / 4) :=
      ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hε4).ne'
    obtain ⟨φ, hφ⟩ := iInf_lt_iff.mp hlt
    exact ⟨φ, hφ.le⟩
  choose φ hφ using hex
  have hE₀ : ∀ k, supercellEnergy (fSeq (σ k)) (L k) ξ (φ k) ≤ ENNReal.ofReal (B₀ + ε / 4) := by
    intro k
    rw [ENNReal.ofReal_add hB₀ hε4.le]
    exact (hφ k).trans (add_le_add
      (cellEnergy_le_of_upper_growth p _ (hf (σ k)).upper (hL k) ξ) le_rfl)
  -- Step 2: bounded-slope replacement
  obtain ⟨τ, M, φt, hτ, hM, hlip, hgrad, hen⟩ :=
    exists_bounded_slope_replacement_varying hp hp_top hL (fSeq := fun k => fSeq (σ k))
      (fun k => hf (σ k)) ξ φ (add_nonneg hB₀ hε4.le) hE₀ hε4
  set K := M + matAbsSum ξ with hK_def
  have hK : 0 ≤ K := add_nonneg hM.le (matAbsSum_nonneg ξ)
  -- Step 3: uniform epi-liminf
  obtain ⟨η, -, hη_lim, hη⟩ := sobolev_uniform_epiliminf hp hp_top hf_up' hΓ hK
  -- Step 4: choice of the collar width
  obtain ⟨δ, hδ, hδ', hcol⟩ :=
    exists_tile_collar (m := m) (n := n) (p := p) hC hK hε4
  -- Step 5: for all large `k`, the comparison along `σ ∘ τ`
  have hρ : StrictMono (fun k => σ (τ k)) := hσ.comp hτ
  have hev : ∀ᶠ k in atTop, η (σ (τ k)) < min δ (ε / 4) :=
    (hη_lim.comp hρ.tendsto_atTop).eventually (gt_mem_nhds (lt_min hδ hε4))
  have hmain : ∀ᶠ k in atTop, cellEnergy p f (L (τ k)) ξ ≤
      cellEnergy p (fSeq (σ (τ k))) (L (τ k)) ξ + ENNReal.ofReal ε := by
    filter_upwards [hev] with k hk
    have hk1 : η (σ (τ k)) ≤ δ := hk.le.trans (min_le_left _ _)
    have hk2 : η (σ (τ k)) ≤ ε / 4 := hk.le.trans (min_le_right _ _)
    have h1 := cellEnergy_le_of_tile_comparison (g := fSeq (σ (τ k))) hp_top hC hf_up'
      (hL (τ k)) ξ (φt k) hM.le (hlip k) (hgrad k) hδ hδ' hk1 (hη (σ (τ k)))
    have hsc : supercellEnergy (fSeq (σ (τ k))) (L (τ k)) ξ (φt k) ≤
        cellEnergy p (fSeq (σ (τ k))) (L (τ k)) ξ + ENNReal.ofReal (ε / 4) +
          ENNReal.ofReal (ε / 4) :=
      (hen k).trans (add_le_add (hφ (τ k)) le_rfl)
    have h4 : ENNReal.ofReal ε = ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) +
        (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) := by
      rw [← ENNReal.ofReal_add hε4.le hε4.le, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    calc cellEnergy p f (L (τ k)) ξ ≤ _ := h1
      _ ≤ (cellEnergy p (fSeq (σ (τ k))) (L (τ k)) ξ + ENNReal.ofReal (ε / 4) +
            ENNReal.ofReal (ε / 4)) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) :=
          add_le_add hsc (add_le_add (ENNReal.ofReal_le_ofReal hk2) hcol)
      _ = cellEnergy p (fSeq (σ (τ k))) (L (τ k)) ξ + ENNReal.ofReal ε := by
          rw [h4]; ring
  -- Step 6: from `∀ᶠ` along `τ` to `∃ᶠ`
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hmain
  exact ⟨τ (max a N), (le_max_left _ _).trans (hτ.id_le _), hN _ (le_max_right _ _)⟩

end GClosure.Homogenization.Variational
