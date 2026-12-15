module

public import GClosure.Homogenization.UpperComparison

@[expose] public section

/-!
# Rescaled periodic competitors for homogeneous densities (Corollary 2.2)

For a density independent of `x`, `f(x, A) = W(A)`, and a periodic corrector `φ` of period `L`,
the maps `u_N(x) = ξ x + Ψ(N x) / N`, with `Ψ = φ.rescaleToUnit` the `1`-periodic rescaling of
`φ`, all have the same energy `supercellEnergy f L ξ φ` on the unit cube
and converge strongly in `Lᵖ` to the affine map `x ↦ ξ x`
(`exists_rescaled_competitors`). This is the construction used in the proof of
Corollary 2.2 (`cor:homogeneous`) of `G_closure.tex`.
-/

open MeasureTheory Set Filter Topology GClosure.Foundations GClosure.Homogenization
open scoped ENNReal NNReal Pointwise

noncomputable section

namespace GClosure.Homogenization.Variational

/-! ## 1. Periodicity helpers -/

/-- A unit-periodic function is periodic under `Pi.single i N` for every natural `N`. -/
lemma periodic_natCast_of_unit {n : ℕ} {β : Type*} {F : Vec n → β}
    (h : ∀ x (i : Fin n), F (x + Pi.single i (1 : ℝ)) = F x) (N : ℕ) (x : Vec n) (i : Fin n) :
    F (x + Pi.single i (N : ℝ)) = F x := by
  induction N generalizing x with
  | zero => simp
  | succ k ih =>
    have e : x + Pi.single i ((k + 1 : ℕ) : ℝ) = (x + Pi.single i (k : ℝ)) + Pi.single i 1 := by
      rw [add_assoc, ← Pi.single_add]
      push_cast
      rfl
    rw [e, h, ih]

/-- A unit-periodic function is invariant under integer lattice shifts. -/
lemma periodic_latVec_of_unit {n : ℕ} {β : Type*} {F : Vec n → β}
    (h : ∀ x (i : Fin n), F (x + Pi.single i (1 : ℝ)) = F x) (y : Vec n) (a : Fin n → ℤ) :
    F (y + latVec a) = F y := by
  have hper : IsPeriodicOnSupercell 1 F := fun x i => by
    have := h x i
    rwa [← Nat.cast_one (R := ℝ)] at this
  rw [← intShiftVecN_one_eq_latVec]
  exact hper.add_intShiftVecN y a

lemma PeriodicCorrector.value_add_single_one {m n : ℕ} {p : ℝ≥0∞}
    (Ψ : PeriodicCorrector m n p 1) (x : Vec n) (i : Fin n) :
    Ψ.value (x + Pi.single i (1 : ℝ)) = Ψ.value x := by
  have := Ψ.periodic_value x i
  rwa [Nat.cast_one] at this

lemma PeriodicCorrector.gradient_add_single_one {m n : ℕ} {p : ℝ≥0∞}
    (Ψ : PeriodicCorrector m n p 1) (x : Vec n) (i : Fin n) :
    Ψ.gradient (x + Pi.single i (1 : ℝ)) = Ψ.gradient x := by
  have := Ψ.periodic_gradient x i
  rwa [Nat.cast_one] at this

/-- A `1`-periodic corrector, regarded as an `N`-periodic corrector. -/
def PeriodicCorrector.toPeriod {m n : ℕ} {p : ℝ≥0∞} (Ψ : PeriodicCorrector m n p 1) (N : ℕ) :
    PeriodicCorrector m n p N where
  value := Ψ.value
  gradient := Ψ.gradient
  periodic_value := periodic_natCast_of_unit Ψ.value_add_single_one N
  periodic_gradient := periodic_natCast_of_unit Ψ.gradient_add_single_one N
  value_memLp_loc := Ψ.value_memLp_loc
  gradient_memLp_loc := Ψ.gradient_memLp_loc
  hasWeakGradient := Ψ.hasWeakGradient

/-! ## 2. Dilation of unit-periodic integrands -/

/-- Change of variables `x = N y` from the unit cube to `(0, N)ⁿ`. -/
lemma lintegral_unitCube_comp_smul {n N : ℕ} (hN : 1 ≤ N) (G : Vec n → ℝ≥0∞) :
    ∫⁻ y in cube n 1, G ((N : ℝ) • y) =
      (ENNReal.ofReal ((N : ℝ) ^ n))⁻¹ * ∫⁻ x in cube n N, G x := by
  have hLpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hcube_eq : (N : ℝ) • (cube n 1) = cube n N := by
    simpa [cube] using smul_unitCube_eq_supercellOpen n hLpos
  have hmap := map_smul_volume_restrict (d := n) (a := (N : ℝ)) hLpos (cube n 1)
  rw [hcube_eq] at hmap
  let e : Vec n ≃ᵐ Vec n := (Homeomorph.smulOfNeZero (N : ℝ) hLpos.ne').toMeasurableEquiv
  have heq : (∫⁻ y in cube n 1, G (e y)) =
      ∫⁻ x, G x ∂(Measure.map e (volume.restrict (cube n 1))) :=
    (lintegral_map_equiv G e).symm
  have hmap' : Measure.map e (volume.restrict (cube n 1)) =
      ENNReal.ofReal (((N : ℝ) ^ n)⁻¹) • volume.restrict (cube n N) := hmap
  rw [hmap', lintegral_smul_measure] at heq
  rw [← ENNReal.ofReal_inv_of_pos (pow_pos hLpos n)]
  exact heq

/-- **Dilation invariance of averages of unit-periodic integrands.** If `G` is invariant under
integer shifts, then `∫_{(0,1)ⁿ} G(N y) dy = ∫_{(0,1)ⁿ} G(y) dy` for every `N ≥ 1`. -/
theorem lintegral_unitCube_comp_smul_of_periodic {n N : ℕ} (hN : 1 ≤ N) {G : Vec n → ℝ≥0∞}
    (hG : ∀ y (a : Fin n → ℤ), G (y + latVec a) = G y) :
    ∫⁻ y in cube n 1, G ((N : ℝ) • y) = ∫⁻ y in cube n 1, G y := by
  have hLpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  rw [lintegral_unitCube_comp_smul hN, lintegral_cube_eq_sum_tiles]
  simp_rw [hG]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
  simp only [Fintype.card_fin]
  have hcard : ((N ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) ^ n) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hne : ENNReal.ofReal ((N : ℝ) ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (pow_pos hLpos n)).ne'
  rw [hcard, ← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul]

/-! ## 3. The affine map and the rescaled competitors -/

lemma volume_unitCube_eq_one (n : ℕ) : volume (cube n 1) = 1 := by
  rw [volume_supercellOpen n zero_le_one]; simp

/-- The affine map `x ↦ ξ x` as a Sobolev map on the unit cube. -/
def affineSobolevMap {m n : ℕ} (p : ℝ≥0∞) (ξ : Mat m n) : SobolevMap m n (cube n 1) p :=
  fun a => affineW1p p (fun i => ξ a i) 0

@[simp] lemma affineSobolevMap_toFun {m n : ℕ} (p : ℝ≥0∞) (ξ : Mat m n) (a : Fin m)
    (x : Vec n) : (affineSobolevMap p ξ a).toFun x = ∑ i, ξ a i * x i := by
  simp [affineSobolevMap]

@[simp] lemma affineSobolevMap_grad {m n : ℕ} (p : ℝ≥0∞) (ξ : Mat m n) (a : Fin m)
    (x : Vec n) (i : Fin n) : (affineSobolevMap p ξ a).grad x i = ξ a i := rfl

lemma affineSobolevMap_gradient {m n : ℕ} (p : ℝ≥0∞) (ξ : Mat m n) (x : Vec n) :
    (affineSobolevMap p ξ).gradient x = ξ := rfl

/-- The energy of the affine map for a homogeneous density is `W(ξ)`. -/
theorem functional_affineSobolevMap {m n : ℕ} (p : ℝ≥0∞) (f : PeriodicDensity m n)
    {W : Mat m n → ℝ} (hW : ∀ x A, f.toFun x A = W A) (ξ : Mat m n) :
    functional f (cube n 1) (affineSobolevMap p ξ) = ENNReal.ofReal (W ξ) := by
  unfold functional integralEnergy
  simp only [affineSobolevMap_gradient, hW]
  rw [setLIntegral_const, volume_unitCube_eq_one, mul_one]

/-- The `N`-fold rescaling `y ↦ Ψ(N y) / N` (with `N = k + 1`) of a `1`-periodic corrector. -/
def PeriodicCorrector.rescaledUnit {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Ψ : PeriodicCorrector m n p 1) (k : ℕ) : PeriodicCorrector m n p 1 :=
  (Ψ.toPeriod (k + 1)).rescaleToUnit (Nat.le_add_left 1 k)

/-- The rescaled competitor `x ↦ ξ x + Ψ((k+1) x) / (k+1)` on the unit cube. -/
def rescaledCompetitor {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ξ : Mat m n)
    (Ψ : PeriodicCorrector m n p 1) (k : ℕ) : SobolevMap m n (cube n 1) p :=
  (Ψ.rescaledUnit k).tileMap ξ (fun _ => 0)

lemma rescaledCompetitor_toFun {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ξ : Mat m n)
    (Ψ : PeriodicCorrector m n p 1) (k : ℕ) (a : Fin m) (x : Vec n) :
    (rescaledCompetitor ξ Ψ k a).toFun x =
      ∑ i, ξ a i * x i + ((k + 1 : ℕ) : ℝ)⁻¹ * Ψ.value (((k + 1 : ℕ) : ℝ) • x) a := by
  rw [rescaledCompetitor, PeriodicCorrector.tileMap_toFun]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero]
  rfl

lemma rescaledCompetitor_gradient {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ξ : Mat m n)
    (Ψ : PeriodicCorrector m n p 1) (k : ℕ) (x : Vec n) :
    (rescaledCompetitor ξ Ψ k).gradient x = ξ + Ψ.gradient (((k + 1 : ℕ) : ℝ) • x) := by
  ext a i
  show (rescaledCompetitor ξ Ψ k a).grad x i = _
  rw [rescaledCompetitor, PeriodicCorrector.tileMap_grad]
  have hx : (fun i => x i + (((0 : Fin 1) : ℕ) : ℝ)) = x := by funext i; simp
  rw [hx]
  rfl

/-- For a homogeneous density, the rescaled competitor has the same energy on the unit cube as
the unit-periodic competitor `ξ + ∇Ψ`. -/
theorem functional_rescaledCompetitor {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : PeriodicDensity m n) {W : Mat m n → ℝ} (hW : ∀ x A, f.toFun x A = W A)
    (ξ : Mat m n) (Ψ : PeriodicCorrector m n p 1) (k : ℕ) :
    functional f (cube n 1) (rescaledCompetitor ξ Ψ k) =
      ∫⁻ y in cube n 1, ENNReal.ofReal (W (ξ + Ψ.gradient y)) := by
  unfold functional integralEnergy
  simp_rw [rescaledCompetitor_gradient, hW]
  exact lintegral_unitCube_comp_smul_of_periodic (G := fun y => ENNReal.ofReal (W (ξ + Ψ.gradient y)))
    (Nat.le_add_left 1 k)
    (fun y a => by
      simp only [periodic_latVec_of_unit Ψ.gradient_add_single_one y a])

/-- Strong `Lᵖ` identity: `∫_Q |u_N - ξ x|^p = N^{-p} ∫_Q |Ψ|^p` with `N = k + 1`. -/
theorem integral_rescaledCompetitor_sub {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ξ : Mat m n) (Ψ : PeriodicCorrector m n p 1) (k : ℕ) (a : Fin m) :
    ∫ x in cube n 1, |(rescaledCompetitor ξ Ψ k a).toFun x - ∑ i, ξ a i * x i| ^ p.toReal =
      ((((k + 1 : ℕ) : ℝ)) ^ p.toReal)⁻¹ * ∫ x in cube n 1, |Ψ.value x a| ^ p.toReal := by
  simp_rw [rescaledCompetitor_toFun, add_sub_cancel_left]
  set c : ℝ := ((k + 1 : ℕ) : ℝ) with hcdef
  set P := p.toReal with hPdef
  have hc : 0 < c := by rw [hcdef]; positivity
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hpt : ∀ x, |c⁻¹ * Ψ.value (c • x) a| ^ P = (c ^ P)⁻¹ * |Ψ.value (c • x) a| ^ P := by
    intro x
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_inv, abs_of_pos hc,
      Real.inv_rpow hc.le]
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  -- measurability of both integrands on the unit cube
  have h1 : MemLp (fun x => Ψ.value x a) p (volume.restrict (cube n 1)) := by
    have := Ψ.value_memLp_cube a
    simpa only [Nat.cast_one] using this
  have h2 : AEStronglyMeasurable (fun x => Ψ.value (c • x) a) (volume.restrict (cube n 1)) := by
    have := (Ψ.rescaledUnit k).value_memLp_cube a
    simp only [Nat.cast_one] at this
    have h3 := (this.const_mul c).aestronglyMeasurable
    refine h3.congr (Eventually.of_forall fun x => ?_)
    show c * (c⁻¹ * Ψ.value (c • x) a) = Ψ.value (c • x) a
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hm1 : AEStronglyMeasurable (fun x => |Ψ.value x a| ^ P) (volume.restrict (cube n 1)) :=
    ((continuous_abs.comp_aestronglyMeasurable h1.aestronglyMeasurable).aemeasurable.pow_const
      P).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x => |Ψ.value (c • x) a| ^ P)
      (volume.restrict (cube n 1)) :=
    ((continuous_abs.comp_aestronglyMeasurable h2).aemeasurable.pow_const P).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hm2,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hm1]
  congr 1
  exact lintegral_unitCube_comp_smul_of_periodic (G := fun y => ENNReal.ofReal (|Ψ.value y a| ^ P))
    (Nat.le_add_left 1 k)
    (fun y b => by simp only [periodic_latVec_of_unit Ψ.value_add_single_one y b])

/-- The rescaled competitors converge strongly in `Lᵖ(Q)` to the affine map `x ↦ ξ x`. -/
theorem tendsto_integral_rescaledCompetitor_sub {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (ξ : Mat m n) (Ψ : PeriodicCorrector m n p 1) (a : Fin m) :
    Tendsto (fun k => ∫ x in cube n 1,
      |(rescaledCompetitor ξ Ψ k a).toFun x - ∑ i, ξ a i * x i| ^ p.toReal) atTop (𝓝 0) := by
  have hP : 0 < p.toReal := lt_of_lt_of_le zero_lt_one (one_le_toReal_of_fact hp_top)
  simp_rw [integral_rescaledCompetitor_sub]
  have h1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hP).comp h1)).mul_const
    (∫ x in cube n 1, |Ψ.value x a| ^ p.toReal)
  rw [zero_mul] at h2
  exact h2

/-! ## 4. Main statement -/

/-- **Rescaled competitors for homogeneous densities (proof of Corollary 2.2,
`cor:homogeneous`).** If `f(x, A) = W(A)` does not depend on `x`, then for every period `L ≥ 1`
and every `L`-periodic corrector `φ` there are Sobolev maps `u N` on the unit cube, all with
energy `supercellEnergy f L ξ φ`, converging strongly in `Lᵖ` to the affine map `x ↦ ξ x`.
Explicitly `u N = rescaledCompetitor ξ (φ.rescaleToUnit hL) N`, i.e.
`u N x = ξ x + Ψ((N+1) x) / (N+1)` with `Ψ(y) = φ(L y) / L`. -/
theorem exists_rescaled_competitors {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (f : PeriodicDensity m n) {W : Mat m n → ℝ} (hW : ∀ x A, f.toFun x A = W A)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) (φ : PeriodicCorrector m n p L) :
    ∃ u : ℕ → SobolevMap m n (cube n 1) p,
      (∀ N, functional f (cube n 1) (u N) = supercellEnergy f L ξ φ) ∧
      (∀ a, Tendsto (fun N => ∫ x in cube n 1,
          |(u N a).toFun x - ∑ i, ξ a i * x i| ^ p.toReal) atTop (𝓝 0)) := by
  refine ⟨rescaledCompetitor ξ (φ.rescaleToUnit hL), fun N => ?_,
    fun a => tendsto_integral_rescaledCompetitor_sub hp_top ξ _ a⟩
  rw [functional_rescaledCompetitor f hW, supercellEnergy_eq_unit_lintegral f hL]
  simp only [hW]

/-- Variant of `exists_rescaled_competitors` stated with the affine Sobolev map. -/
theorem exists_rescaled_competitors' {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (f : PeriodicDensity m n) {W : Mat m n → ℝ} (hW : ∀ x A, f.toFun x A = W A)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) (φ : PeriodicCorrector m n p L) :
    ∃ u : ℕ → SobolevMap m n (cube n 1) p,
      (∀ N, functional f (cube n 1) (u N) = supercellEnergy f L ξ φ) ∧
      (∀ a, Tendsto (fun N => ∫ x in cube n 1,
          |(u N a).toFun x - (affineSobolevMap p ξ a).toFun x| ^ p.toReal) atTop (𝓝 0)) := by
  simp only [affineSobolevMap_toFun]
  exact exists_rescaled_competitors hp_top f hW hL ξ φ

end GClosure.Homogenization.Variational
