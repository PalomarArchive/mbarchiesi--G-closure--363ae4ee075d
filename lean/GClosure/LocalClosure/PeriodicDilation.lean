module

public import GClosure.Homogenization.RegistryStatement
public import GClosure.Homogenization.HomogeneousScaling

@[expose] public section

/-!
# Integer spatial dilations of periodic densities

Changing variables in the cell formula sends period `L` for the dilated density to period
`j * L` for the original density. The infimum over these multiples is the full homogenized
energy because any corrector of period `L` repeats on the larger cell with the same mean energy.
-/

open MeasureTheory
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations GClosure.Homogenization
open GClosure.Homogenization.Variational hiding Vec Mat cellEnergy homogenizedEnergy

/-- Positive integer spatial dilation preserves the periodic Carathéodory conditions. -/
theorem IsPeriodicCaratheodoryDensity.nat_dilation {m n : ℕ} {f : Vec n → Mat m n → ℝ}
    (hf : IsPeriodicCaratheodoryDensity f) {j : ℕ} (hj : 0 < j) :
    IsPeriodicCaratheodoryDensity (fun x A => f ((j : ℝ) • x) A) := by
  have hmap := quasiMeasurePreserving_smul_of_pos n (Nat.cast_pos.mpr hj)
  refine ⟨hmap.ae hf.1, fun A => (hf.2.1 A).comp_quasiMeasurePreserving hmap,
    hmap.ae hf.2.2.1, ?_⟩
  intro A x i
  change f ((j : ℝ) • (x + Pi.single i 1)) A = f ((j : ℝ) • x) A
  rw [smul_add, ← Pi.single_smul' i (j : ℝ) (1 : ℝ), smul_eq_mul, mul_one]
  exact periodic_natCast_of_unit (F := fun y => f y A) (hf.2.2.2 A) j ((j : ℝ) • x) i

private theorem cellEnergy_eq_unit_lintegral {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : PeriodicDensity m n) {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) :
    Variational.cellEnergy p f L ξ =
      ⨅ Ψ : PeriodicCorrector m n p 1, ∫⁻ y in cube n 1,
        ENNReal.ofReal (f.toFun ((L : ℝ) • y) (ξ + Ψ.gradient y)) := by
  unfold Variational.cellEnergy
  apply le_antisymm
  · refine le_iInf fun Ψ => iInf_le_of_le (Ψ.unscaleFromUnit hL) ?_
    rw [supercellEnergy_unscaleFromUnit f hL ξ Ψ]
  · refine le_iInf fun φ => iInf_le_of_le (φ.rescaleToUnit hL) ?_
    rw [supercellEnergy_eq_unit_lintegral f hL ξ φ]

private theorem cellEnergy_nat_dilation {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Vec n → Mat m n → ℝ} (hf : IsPeriodicCaratheodoryDensity f)
    {j L : ℕ} (hj : 0 < j) (hL : 1 ≤ L) (ξ : Mat m n) :
    cellEnergy p (fun x A => f ((j : ℝ) • x) A) L ξ = cellEnergy p f (j * L) ξ := by
  rw [cellEnergy_eq p _ (hf.nat_dilation hj), cellEnergy_eq p f hf,
    cellEnergy_eq_unit_lintegral _ hL ξ, cellEnergy_eq_unit_lintegral _ (Nat.mul_pos hj hL) ξ]
  simp only [toPeriodicDensity, smul_smul, Nat.cast_mul]

private def repeatCorrector {m n : ℕ} {p : ℝ≥0∞} {L : ℕ}
    (φ : PeriodicCorrector m n p L) (j : ℕ) : PeriodicCorrector m n p (j * L) where
  value := φ.value
  gradient := φ.gradient
  periodic_value := fun x i => by
    have hper : IsPeriodicOnSupercell L φ.value := φ.periodic_value
    simpa only [Nat.cast_mul, Int.cast_natCast] using hper.add_int_mul x i (j : ℤ)
  periodic_gradient := fun x i => by
    have hper : IsPeriodicOnSupercell L φ.gradient := φ.periodic_gradient
    simpa only [Nat.cast_mul, Int.cast_natCast] using hper.add_int_mul x i (j : ℤ)
  value_memLp_loc := φ.value_memLp_loc
  gradient_memLp_loc := φ.gradient_memLp_loc
  hasWeakGradient := φ.hasWeakGradient

private theorem cellEnergy_mul_le {m n : ℕ} {p : ℝ≥0∞} {f : Vec n → Mat m n → ℝ}
    (hf : IsPeriodicCaratheodoryDensity f) {j L : ℕ} (hj : 0 < j) (hL : 1 ≤ L) (ξ : Mat m n) :
    cellEnergy p f (j * L) ξ ≤ cellEnergy p f L ξ := by
  rw [cellEnergy_eq p f hf, cellEnergy_eq p f hf]
  unfold Variational.cellEnergy
  refine le_iInf fun φ => iInf_le_of_le (repeatCorrector φ j) ?_
  let F : Vec n → ℝ≥0∞ := fun x => ENNReal.ofReal (f x (ξ + φ.gradient x))
  have hper : ∀ y (a : Fin n → ℤ), F ((L : ℝ) • (y + latVec a)) = F ((L : ℝ) • y) := by
    intro y a
    have hshift : (L : ℝ) • latVec a = intShiftVecN L a := by
      ext i
      simp [latVec, mul_comm]
    have hlat : intShiftVecN L a = latVec (fun i => a i * (L : ℤ)) := by
      ext i
      simp [latVec]
    have hgrad : IsPeriodicOnSupercell L φ.gradient := φ.periodic_gradient
    dsimp only [F]
    rw [smul_add, hshift, hgrad.add_intShiftVecN, hlat]
    exact congrArg ENNReal.ofReal ((toPeriodicDensity f hf).apply_add_latVec _ _ _)
  have hmean := lintegral_unitCube_comp_smul_of_periodic (G := fun y => F ((L : ℝ) • y)) hj hper
  simp only [smul_smul, ← Nat.cast_mul] at hmean
  rw [Nat.mul_comm L j, lintegral_unitCube_comp_smul (Nat.mul_pos hj hL),
    lintegral_unitCube_comp_smul hL] at hmean
  exact hmean.le

/-- The homogenized energy is invariant under positive integer spatial dilation. -/
theorem homogenizedEnergy_nat_dilation {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Vec n → Mat m n → ℝ} (hf : IsPeriodicCaratheodoryDensity f)
    {j : ℕ} (hj : 0 < j) (ξ : Mat m n) :
    homogenizedEnergy p (fun x A => f ((j : ℝ) • x) A) ξ = homogenizedEnergy p f ξ := by
  unfold homogenizedEnergy
  apply le_antisymm
  · refine le_iInf fun L => ?_
    calc
      _ ≤ cellEnergy p (fun x A => f ((j : ℝ) • x) A) L.val ξ := iInf_le _ L
      _ = cellEnergy p f (j * L.val) ξ := cellEnergy_nat_dilation hf hj L.property ξ
      _ ≤ cellEnergy p f L.val ξ := cellEnergy_mul_le hf hj L.property ξ
  · refine le_iInf fun L => ?_
    rw [cellEnergy_nat_dilation hf hj L.property ξ]
    exact iInf_le (fun K : {K : ℕ // 1 ≤ K} => cellEnergy p f K.val ξ)
      ⟨j * L.val, Nat.mul_pos hj L.property⟩

end GClosure.Registry
