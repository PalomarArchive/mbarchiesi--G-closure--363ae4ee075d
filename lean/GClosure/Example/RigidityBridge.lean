module

public import GClosure.Example.ExactRigidity

@[expose] public section

/-!
# Complex coordinates for planar Sobolev maps

The coordinate equivalence preserves the domain hypotheses and the energy
integrals. The weak gradient from exact rigidity retains its `L²` bounds.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry GClosure.Analysis.Rigidity
open Complex (I)

private theorem measurePreserving_complexCoordinates_restrict (U : Set (Vec 2)) :
    MeasurePreserving complexCoordinates
      (volume.restrict (complexCoordinates ⁻¹' U)) (volume.restrict U) :=
  Complex.volume_preserving_equiv_pi.restrict_preimage_emb
    Complex.measurableEquivPi.measurableEmbedding U

/-- The change to complex coordinates preserves lower integrals on restricted domains. -/
theorem lintegral_complexCoordinates {U : Set (Vec 2)} (F : Vec 2 → ℝ≥0∞) :
    (∫⁻ z in complexCoordinates ⁻¹' U, F (complexCoordinates z)) = ∫⁻ x in U, F x :=
  (measurePreserving_complexCoordinates_restrict U).lintegral_comp_emb
    Complex.measurableEquivPi.measurableEmbedding F

/-- Convexity is preserved by the change to complex coordinates. -/
theorem convex_preimage_complexCoordinates {U : Set (Vec 2)} (hU : Convex ℝ U) :
    Convex ℝ (complexCoordinates ⁻¹' U) :=
  hU.linear_preimage complexCoordinates.toLinearEquiv.toLinearMap

/-- Boundedness is preserved by the change to complex coordinates. -/
theorem isBounded_preimage_complexCoordinates {U : Set (Vec 2)} (hU : Bornology.IsBounded U) :
    Bornology.IsBounded (complexCoordinates ⁻¹' U) :=
  complexCoordinates.antilipschitz.isBounded_preimage hU

/-- A nonempty planar domain has a nonempty complex preimage. -/
theorem nonempty_preimage_complexCoordinates {U : Set (Vec 2)} (hU : U.Nonempty) :
    (complexCoordinates ⁻¹' U).Nonempty := by
  obtain ⟨x, hx⟩ := hU
  exact ⟨complexCoordinates.symm x, by simpa only [mem_preimage,
    ContinuousLinearEquiv.apply_symm_apply] using hx⟩

private theorem memLp_complex_pair {U : Set (Vec 2)} {a b : Vec 2 → ℝ}
    (ha : MemLp a 2 (volume.restrict U)) (hb : MemLp b 2 (volume.restrict U)) :
    MemLp (fun z ↦ (a (complexCoordinates z) : ℂ) + I * (b (complexCoordinates z) : ℂ)) 2
      (volume.restrict (complexCoordinates ⁻¹' U)) := by
  have hreal {v : Vec 2 → ℝ} (hv : MemLp v 2 (volume.restrict U)) :
      MemLp (fun z ↦ (v (complexCoordinates z) : ℂ)) 2
        (volume.restrict (complexCoordinates ⁻¹' U)) :=
    Complex.ofRealCLM.comp_memLp'
      (hv.comp_measurePreserving (measurePreserving_complexCoordinates_restrict U))
  exact (hreal ha).add ((hreal hb).const_mul I)

/-- In complex coordinates, the columns of the Sobolev gradient are the two weak
directional derivatives, and the map and its derivatives belong to `L²`. -/
theorem exists_complex_gradient {U : Set (Vec 2)} (w : SobolevPair 2 2 U 2) :
    ∃ u : ℂ → ℂ,
      MemLp u 2 (volume.restrict (complexCoordinates ⁻¹' U)) ∧
      MemLp (fun z ↦ columnC (w.val.2 (complexCoordinates z)) 0) 2
        (volume.restrict (complexCoordinates ⁻¹' U)) ∧
      MemLp (fun z ↦ columnC (w.val.2 (complexCoordinates z)) 1) 2
        (volume.restrict (complexCoordinates ⁻¹' U)) ∧
      HasWeakGradient
        (fun z ↦ columnC (w.val.2 (complexCoordinates z)) 0)
        (fun z ↦ columnC (w.val.2 (complexCoordinates z)) 1) u (complexCoordinates ⁻¹' U) := by
  exact ⟨fun z ↦ (w.val.1 (complexCoordinates z) 0 : ℂ) + I * (w.val.1 (complexCoordinates z) 1 : ℂ),
    memLp_complex_pair (w.property.1 0) (w.property.1 1),
    memLp_complex_pair (w.property.2.1 0 0) (w.property.2.1 1 0),
    memLp_complex_pair (w.property.2.1 0 1) (w.property.2.1 1 1),
    (complex_gradient_on w).2.1⟩

end GClosure.Example
