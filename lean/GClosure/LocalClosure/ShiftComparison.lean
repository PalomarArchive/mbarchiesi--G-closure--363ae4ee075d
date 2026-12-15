module

public import GClosure.LocalClosure.GradientShift
public import GClosure.LocalClosure.StabilityEnergy

@[expose] public section

/-!
# Integral comparison under a gradient shift

Integrate the uniform quasiconvex shift bound on the unit cube. The unshifted energy
density is measurable, which lets it be integrated separately from the shift cost.
-/

open MeasureTheory
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- The pointwise quasiconvex shift bound for a Carathéodory density gives the corresponding
energy comparison on the unit cube. -/
theorem integralFunctional_shift_le {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ ε C : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hshift : ∀ W : Mat m n → ℝ, InGrowthClass p α₁ α₂ α₃ W →
      IsQuasiconvex W → ∀ A B : Mat m n,
        W (A + B) ≤ (1 + ε) * W A + ε + C * matNorm B ^ p.toReal)
    {V : Vec n → Mat m n → ℝ} (hV : InGrowthClassOn p α₁ α₂ α₃ (supercellOpen n 1) V)
    (hq : ∀ᵐ y ∂volume.restrict (supercellOpen n 1), IsQuasiconvex (V y))
    {G : Vec n → Mat m n}
    (hG : ∀ a i, AEMeasurable (fun y => G y a i) (volume.restrict (supercellOpen n 1)))
    (B : Vec n → Mat m n) :
    integralFunctional V (supercellOpen n 1) (fun y => G y + B y) ≤
      ENNReal.ofReal (1 + ε) * integralFunctional V (supercellOpen n 1) G + ENNReal.ofReal ε +
        ENNReal.ofReal C * (∫⁻ y in supercellOpen n 1, ENNReal.ofReal (matNorm (B y) ^ p.toReal)) := by
  have hε₁ : 0 ≤ 1 + ε := by positivity
  have hbase := (hV.aemeasurable_comp hG).ennreal_ofReal
  have hscaled := hbase.const_mul (ENNReal.ofReal (1 + ε))
  have hsum : AEMeasurable (fun y =>
      ENNReal.ofReal (1 + ε) * ENNReal.ofReal (V y (G y)) + ENNReal.ofReal ε)
      (volume.restrict (supercellOpen n 1)) := hscaled.add aemeasurable_const
  unfold integralFunctional
  calc
    _ ≤ ∫⁻ y in supercellOpen n 1,
        (ENNReal.ofReal (1 + ε) * ENNReal.ofReal (V y (G y)) + ENNReal.ofReal ε +
          ENNReal.ofReal C * ENNReal.ofReal (matNorm (B y) ^ p.toReal)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hV.2, hq] with y hy hyq
      have hyG : 0 ≤ V y (G y) := (hy.2.2.2.2 (G y)).1
      have hyB := Real.rpow_nonneg (matNorm_nonneg (B y)) p.toReal
      apply (ENNReal.ofReal_le_ofReal (hshift (V y) hy hyq (G y) (B y))).trans_eq
      rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hε₁ hyG) hε.le) (mul_nonneg hC hyB),
        ENNReal.ofReal_add (mul_nonneg hε₁ hyG) hε.le, ENNReal.ofReal_mul hε₁,
        ENNReal.ofReal_mul hC]
    _ = _ := by
      rw [lintegral_add_left' hsum, lintegral_add_left' hscaled, lintegral_const_mul'' _ hbase,
        setLIntegral_const, GClosure.Homogenization.Variational.volume_unitCube_eq_one, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end GClosure.Registry
