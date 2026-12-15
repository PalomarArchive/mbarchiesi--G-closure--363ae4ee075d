module

public import GClosure.Analysis.Rigidity.QuantitativeRigidity
public import GClosure.Example.RigidityAlgebra
public import GClosure.Example.RigidityBridge

@[expose] public section

/-!
# Quantitative geometric rigidity in the plane

For a Sobolev map, approximate the first column by one unit complex number
using the Cauchy–Riemann defect. The same defect controls the second column
relative to the quarter turn of the first. The resulting constant depends
only on the open bounded convex domain.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GClosure.Example

open GClosure.Foundations GClosure.Analysis.Rigidity
open Complex (I)

private theorem cr_sq (A : Mat 2 2) :
    ‖columnC A 0 + I * columnC A 1‖^2 ≤ 4 * distSO2 A ^ 2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_cr_le_distSO2 A) 2).trans_eq (by ring)

private theorem column_sq (A : Mat 2 2) :
    (‖columnC A 0‖ - 1)^2 ≤ distSO2 A ^ 2 := by
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_one_le_distSO2 A) 2

private theorem integrate_matrix_bound {V : Set ℂ} [IsFiniteMeasure (volume.restrict V)]
    (A : ℂ → Mat 2 2) (c : ℂ) {K : ℝ} (hK : 0 < K)
    (hx : MemLp (fun z => columnC (A z) 0) 2 (volume.restrict V))
    (hD : IntegrableOn (fun z => distSO2 (A z)^2) V)
    (h : (∫ z in V, ‖columnC (A z) 0 - c‖^2) ≤ K * ∫ z in V, distSO2 (A z)^2) :
    (∫⁻ z in V, ENNReal.ofReal (matNorm (A z - rotC c)^2)) ≤
      ENNReal.ofReal (3*K+8) * ∫⁻ z in V, ENNReal.ofReal (distSO2 (A z)^2) := by
  have he : IntegrableOn (fun z => ‖columnC (A z) 0 - c‖^2) V :=
    (hx.sub (memLp_const c)).norm.integrable_sq
  have hi : IntegrableOn (fun z => 3*‖columnC (A z) 0 - c‖^2 + 8*distSO2 (A z)^2) V :=
    (he.const_mul 3).add (hD.const_mul 8)
  calc
    _ ≤ ∫⁻ z in V, ENNReal.ofReal (3*‖columnC (A z) 0 - c‖^2 + 8*distSO2 (A z)^2) := by
      refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
      linarith only [matNorm_sub_rotC_sq_le (A z) c, cr_sq (A z)]
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => by
            change 0 ≤ 3*‖columnC (A z) 0 - c‖^2 + 8*distSO2 (A z)^2
            positivity),
          ← ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ fun _ => sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*K+8)]
      apply ENNReal.ofReal_le_ofReal
      rw [integral_add (he.const_mul _) (hD.const_mul _), integral_const_mul, integral_const_mul]
      linarith only [h]

/-- The planar geometric rigidity estimate (H9), with a finite positive
constant uniform over all Sobolev pairs on the given domain. -/
theorem geometricRigidity : GeometricRigidity := by
  intro U hU hconv hb hne
  let V := complexCoordinates ⁻¹' U
  have hV : IsOpen V := hU.preimage complexCoordinates.continuous
  have hB := isBounded_preimage_complexCoordinates hb
  obtain ⟨K, hK, H⟩ := exists_gradient_unit_bound hV (convex_preimage_complexCoordinates hconv)
    hB (nonempty_preimage_complexCoordinates hne)
  refine ⟨3*K+8, by positivity, ?_⟩
  intro w
  let A := fun z => w.val.2 (complexCoordinates z)
  let : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
  obtain ⟨u, hu, hx, hy, hw⟩ := exists_complex_gradient w
  have hD := integrable_sq_distSO2 (V := V) (A := A) hx hy
  obtain ⟨c, hc, he⟩ := H u _ _ _ hu hx hy hw hD (fun z => cr_sq (A z)) (fun z => column_sq (A z))
  refine ⟨rotC c, isSO2_rotC hc, ?_⟩
  rw [← lintegral_complexCoordinates (U := U) (fun x =>
      ENNReal.ofReal (matNorm (w.val.2 x - rotC c)^2)),
    ← lintegral_complexCoordinates (U := U) (fun x => ENNReal.ofReal (distSO2 (w.val.2 x)^2))]
  exact integrate_matrix_bound (V := V) A c hK hx hD he

end GClosure.Example

