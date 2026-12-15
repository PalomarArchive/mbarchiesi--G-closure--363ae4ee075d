module

public import GClosure.Analysis.Compactness.EllipticPdes.Sobolev.WeakDeriv
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import GClosure.Foundations.TorusSlicing
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# From the project's distributional weak gradient to the compactness engine

The coordinate change is exactly Lebesgue-measure preserving. This proof works
with the actual integration-by-parts predicate used by the periodic correctors.
The coordinate test-function calculation is shared in mathematical form with
`Analysis/Rigidity/WeakGradientBridge.lean`; there is no dependency on Weyl's lemma.
-/
@[expose] public section

noncomputable section
open MeasureTheory Complex Set
open GClosure.Foundations

namespace GClosure.Compactness

/-- The coordinate plane with its Euclidean inner product, represented by `ℂ`. -/
def planeCoordinates : ℂ ≃L[ℝ] Vec 2 :=
  Complex.basisOneI.equivFun.toContinuousLinearEquiv

@[simp] theorem planeCoordinates_apply (z : ℂ) : planeCoordinates z = ![z.re, z.im] := rfl
@[simp] theorem planeCoordinates_symm_apply (x : Vec 2) :
    planeCoordinates.symm x = (x 0 : ℂ) + (x 1 : ℂ) * I := rfl

@[simp] theorem planeCoordinates_symm_basisVec (i : Fin 2) :
    planeCoordinates.symm (basisVec i) = Complex.basisOneI i := by
  fin_cases i <;> simp [basisVec, Complex.coe_basisOneI]

/-- Local integrability is preserved by the coordinate map. -/
theorem locallyIntegrable_planeCoordinates {u : Vec 2 → ℝ}
    (hu : LocallyIntegrable u) : LocallyIntegrable (fun z => u (planeCoordinates z)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (Complex.volume_preserving_equiv_pi.integrableOn_image
    Complex.measurableEquivPi.measurableEmbedding).mp
      (hu.integrableOn_isCompact (hK.image planeCoordinates.continuous))

/-- A scalar weak partial derivative becomes a genuine distributional directional
weak derivative on the inner-product plane. -/
theorem weakPartial_planeCoordinates {u g : Vec 2 → ℝ} {i : Fin 2}
    (hu : LocallyIntegrable u) (hg : LocallyIntegrable g)
    (h : HasWeakPartialDerivOn univ i u g) :
    EllipticPdes.HasWeakLineDerivOn ⊤ (Complex.basisOneI i)
      (fun z => u (planeCoordinates z)) (fun z => g (planeCoordinates z)) volume := by
  apply EllipticPdes.hasWeakLineDerivOn_iff.mpr
  refine ⟨(locallyIntegrable_planeCoordinates hu).locallyIntegrableOn _,
    (locallyIntegrable_planeCoordinates hg).locallyIntegrableOn _, ?_⟩
  intro φ hφ hφc hφs
  let ψ : Vec 2 → ℝ := φ ∘ planeCoordinates.symm
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp planeCoordinates.symm.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph planeCoordinates.symm.toHomeomorph
  have hweak := h ψ hψ hψc (subset_univ _)
  simp only [Measure.restrict_univ] at hweak
  have hderiv (x : Vec 2) :
      (fderiv ℝ ψ x) (basisVec i) =
        (fderiv ℝ φ (planeCoordinates.symm x)) (Complex.basisOneI i) := by
    rw [show ψ = φ ∘ planeCoordinates.symm from rfl,
      fderiv_comp x (hφ.differentiable (by simp) _) planeCoordinates.symm.differentiableAt]
    rw [planeCoordinates.symm.fderiv]
    simpa using congrArg (fderiv ℝ φ (planeCoordinates.symm x))
      (planeCoordinates_symm_basisVec i)
  simp_rw [hderiv] at hweak
  have hint (f : Vec 2 → ℝ) :
      (∫ z : ℂ, f (planeCoordinates z)) = ∫ x, f x :=
    Complex.volume_preserving_equiv_pi.integral_comp
      Complex.measurableEquivPi.measurableEmbedding f
  have hleft := hint (fun x => u x *
    (fderiv ℝ φ (planeCoordinates.symm x)) (Complex.basisOneI i))
  have hright := hint (fun x => g x * φ (planeCoordinates.symm x))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hleft hright
  simp only [smul_eq_mul]
  simpa only [mul_comm] using
    (show (∫ z : ℂ, u (planeCoordinates z) * (fderiv ℝ φ z) (Complex.basisOneI i)) =
      -∫ z : ℂ, g (planeCoordinates z) * φ z by
        rw [hleft, hright, hweak]
        rfl)

/-- The project's coordinatewise weak-gradient predicate gives exactly the
Fréchet weak derivative required by the Rellich/mollification engine. -/
theorem weakGradient_planeCoordinates {u : Vec 2 → ℝ} {Du : Vec 2 → Vec 2}
    (hu : LocallyIntegrable u) (hDu : ∀ i, LocallyIntegrable (fun x => Du x i))
    (h : HasWeakGradientOn univ u Du) :
    EllipticPdes.HasWeakFDerivOn ⊤ (fun z => u (planeCoordinates z))
      (fun z => innerSL ℝ (planeCoordinates.symm (Du (planeCoordinates z)))) volume := by
  apply EllipticPdes.HasWeakFDerivOn.of_basis Complex.basisOneI
    ((locallyIntegrable_planeCoordinates hu).locallyIntegrableOn _)
  intro i
  have hi := weakPartial_planeCoordinates hu (hDu i) (h i)
  convert hi using 1
  funext z
  fin_cases i <;> simp [innerSL_apply_apply, Complex.inner, Complex.coe_basisOneI,
    planeCoordinates_symm_apply]

end GClosure.Compactness
