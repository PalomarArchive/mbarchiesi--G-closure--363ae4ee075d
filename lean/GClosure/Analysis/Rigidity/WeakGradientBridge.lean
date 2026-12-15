module

public import GClosure.Analysis.Rigidity.WeylLocal
public import GClosure.Homogenization.SobolevGluing

@[expose] public section

open MeasureTheory Complex Set
/-!
The weak-derivative additivity and constant-scalar lemmas below are extracted from
`RiemannDynamics/Analysis/Sobolev/WeakDeriv.lean`, commit
`b3fa37cc0f18a23ea66b654ea3f73eb472129010` (Apache 2.0).
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
-/

open GClosure.Foundations
open scoped ContDiff

namespace GClosure.Analysis.Rigidity

variable {v : ℂ} {Ω : Set ℂ} {f g : ℂ → ℂ}

/-- Weak directional derivatives are additive. -/
theorem HasWeakDirDeriv.add {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (h₁ : HasWeakDirDeriv v g₁ f₁ Ω) (h₂ : HasWeakDirDeriv v g₂ f₂ Ω)
    (hf₁ : LocallyIntegrableOn f₁ Ω) (hf₂ : LocallyIntegrableOn f₂ Ω)
    (hg₁ : LocallyIntegrableOn g₁ Ω) (hg₂ : LocallyIntegrableOn g₂ Ω) :
    HasWeakDirDeriv v (fun z => g₁ z + g₂ z) (fun z => f₁ z + f₂ z) Ω := by
  -- (continuous real, compactly supported in `Ω`) • (locally integrable on `Ω`) is integrable.
  have integ : ∀ (m : ℂ → ℝ), Continuous m → HasCompactSupport m → tsupport m ⊆ Ω →
      ∀ {h : ℂ → ℂ}, LocallyIntegrableOn h Ω → Integrable (fun z => m z • h z) volume := by
    intro m hm hcsm htsuppm h hh
    have hK : IsCompact (tsupport m) := hcsm
    have hhon : IntegrableOn h (tsupport m) volume :=
      hh.integrableOn_compact_subset htsuppm hK
    have hon : IntegrableOn (fun z => m z • h z) (tsupport m) volume :=
      hhon.continuousOn_smul hm.continuousOn hK
    have hsupp : Function.support (fun z => m z • h z) ⊆ tsupport m := by
      intro z hz
      apply subset_tsupport m
      simp only [Function.mem_support] at hz ⊢
      intro hmz; apply hz; simp [hmz]
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hon
  intro φ hφ hcs htsupp
  change ∫ z, ((fderiv ℝ φ z) v) • (f₁ z + f₂ z) = - ∫ z, φ z • (g₁ z + g₂ z)
  -- Integrability facts for the directional-derivative test function and `φ` itself.
  have hcont_dφ : Continuous (fun z => (fderiv ℝ φ z) v) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcs_dφ : HasCompactSupport (fun z => (fderiv ℝ φ z) v) :=
    HasCompactSupport.fderiv_apply ℝ hcs v
  have hts_dφ : tsupport (fun z => (fderiv ℝ φ z) v) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans htsupp
  have iIf₁ : Integrable (fun z => ((fderiv ℝ φ z) v) • f₁ z) volume :=
    integ _ hcont_dφ hcs_dφ hts_dφ hf₁
  have iIf₂ : Integrable (fun z => ((fderiv ℝ φ z) v) • f₂ z) volume :=
    integ _ hcont_dφ hcs_dφ hts_dφ hf₂
  have iIg₁ : Integrable (fun z => φ z • g₁ z) volume :=
    integ _ hφ.continuous hcs htsupp hg₁
  have iIg₂ : Integrable (fun z => φ z • g₂ z) volume :=
    integ _ hφ.continuous hcs htsupp hg₂
  have hlhs : (∫ z, ((fderiv ℝ φ z) v) • (f₁ z + f₂ z))
      = (∫ z, ((fderiv ℝ φ z) v) • f₁ z) + ∫ z, ((fderiv ℝ φ z) v) • f₂ z := by
    rw [← integral_add iIf₁ iIf₂]
    apply integral_congr_ae
    filter_upwards with z
    exact smul_add _ _ _
  have hrhs : (∫ z, φ z • (g₁ z + g₂ z))
      = (∫ z, φ z • g₁ z) + ∫ z, φ z • g₂ z := by
    rw [← integral_add iIg₁ iIg₂]
    apply integral_congr_ae
    filter_upwards with z
    exact smul_add _ _ _
  rw [hlhs, hrhs, h₁ φ hφ hcs htsupp, h₂ φ hφ hcs htsupp]
  ring

/-- Weak directional derivatives are homogeneous: scaling `f` by a complex
constant scales its weak derivative by the same constant. -/
theorem HasWeakDirDeriv.const_smul (c : ℂ) (h : HasWeakDirDeriv v g f Ω) :
    HasWeakDirDeriv v (fun z => c • g z) (fun z => c • f z) Ω := by
  intro φ hφ hcs htsupp
  change ∫ z, ((fderiv ℝ φ z) v) • (c • f z) = - ∫ z, φ z • (c • g z)
  have hlhs : (∫ z, ((fderiv ℝ φ z) v) • (c • f z))
      = c • ∫ z, ((fderiv ℝ φ z) v) • f z := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with z
    exact smul_comm _ c _
  have hrhs : (∫ z, φ z • (c • g z)) = c • ∫ z, φ z • g z := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with z
    exact smul_comm _ c _
  rw [hlhs, hrhs, h φ hφ hcs htsupp, smul_neg]

/-- The project's real coordinate plane, identified linearly and continuously with `ℂ`. -/
noncomputable def complexCoordinates : ℂ ≃L[ℝ] Vec 2 :=
  Complex.basisOneI.equivFun.toContinuousLinearEquiv

@[simp] theorem complexCoordinates_apply (z : ℂ) :
    complexCoordinates z = ![z.re, z.im] := rfl

@[simp] theorem complexCoordinates_symm_apply (x : Vec 2) :
    complexCoordinates.symm x = (x 0 : ℂ) + (x 1 : ℂ) * I := rfl

@[simp] theorem complexCoordinates_symm_basisVec (i : Fin 2) :
    complexCoordinates.symm (basisVec i) = if i = 0 then 1 else I := by
  fin_cases i <;> simp [basisVec]

/-- Transfer a genuine scalar weak partial derivative from the existing `Vec 2`
Sobolev model to a complex-valued weak directional derivative on the whole plane.
The proof changes variables in the distributional identity using the exact
Lebesgue measure preserving coordinate equivalence. -/
theorem weakPartial_to_complex {u g : Vec 2 → ℝ} {i : Fin 2}
    (h : HasWeakPartialDerivOn univ i u g) :
    HasWeakDirDeriv (complexCoordinates.symm (basisVec i))
      (fun z => (g (complexCoordinates z) : ℂ))
      (fun z => (u (complexCoordinates z) : ℂ)) univ := by
  intro φ hφ hφc hφs
  let ψ : Vec 2 → ℝ := φ ∘ complexCoordinates.symm
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp complexCoordinates.symm.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph complexCoordinates.symm.toHomeomorph
  have hweak := h ψ hψ hψc (subset_univ _)
  simp only [Measure.restrict_univ] at hweak
  have hderiv (x : Vec 2) :
      (fderiv ℝ ψ x) (basisVec i) =
        (fderiv ℝ φ (complexCoordinates.symm x))
          (complexCoordinates.symm (basisVec i)) := by
    rw [show ψ = φ ∘ complexCoordinates.symm from rfl,
      fderiv_comp x (hφ.differentiable (by simp) _) complexCoordinates.symm.differentiableAt]
    rw [complexCoordinates.symm.fderiv]
    rfl
  simp_rw [hderiv] at hweak
  have hint (f : Vec 2 → ℝ) :
      (∫ z : ℂ, f (complexCoordinates z)) = ∫ x, f x := by
    exact Complex.volume_preserving_equiv_pi.integral_comp
      Complex.measurableEquivPi.measurableEmbedding f
  have hleft := hint (fun x => u x *
    (fderiv ℝ φ (complexCoordinates.symm x)) (complexCoordinates.symm (basisVec i)))
  have hright := hint (fun x => g x * φ (complexCoordinates.symm x))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hleft hright
  have hreal : (∫ z : ℂ, u (complexCoordinates z) *
      (fderiv ℝ φ z) (complexCoordinates.symm (basisVec i))) =
      - ∫ z : ℂ, g (complexCoordinates z) * φ z := by
    rw [hleft, hright, hweak]
    rfl
  simp only [Complex.real_smul, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_neg]
  congr 1
  simpa [mul_comm] using hreal

/-- Local integrability survives the exact planar coordinate change. -/
theorem locallyIntegrable_complexCoordinates {u : Vec 2 → ℝ}
    (hu : LocallyIntegrable u) : LocallyIntegrable (fun z => u (complexCoordinates z)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (Complex.volume_preserving_equiv_pi.integrableOn_image
    Complex.measurableEquivPi.measurableEmbedding).mp
      (hu.integrableOn_isCompact (hK.image complexCoordinates.continuous))

/-- Local integrability of the real components, viewed as complex functions. -/
theorem locallyIntegrableOn_ofReal_coordinates {u : Vec 2 → ℝ}
    (hu : LocallyIntegrable u) :
    LocallyIntegrableOn (fun z => (u (complexCoordinates z) : ℂ)) univ := by
  exact Complex.ofRealCLM.locallyIntegrableOn_comp
    ((locallyIntegrable_complexCoordinates hu).locallyIntegrableOn univ)

/-- A real planar Sobolev map with its genuine matrix weak gradient determines
exactly the complex weak gradient used by Weyl's lemma. -/
theorem weakGradient_to_complex {u : Vec 2 → Vec 2} {Du : Vec 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hweak : ∀ a, HasWeakGradientOn univ (fun x => u x a) (fun x b => Du x a b))
    (hu : ∀ a, LocallyIntegrable (fun x => u x a))
    (hDu : ∀ a b, LocallyIntegrable (fun x => Du x a b)) :
    HasWeakGradient
      (fun z => (Du (complexCoordinates z) 0 0 : ℂ) + I * (Du (complexCoordinates z) 1 0 : ℂ))
      (fun z => (Du (complexCoordinates z) 0 1 : ℂ) + I * (Du (complexCoordinates z) 1 1 : ℂ))
      (fun z => (u (complexCoordinates z) 0 : ℂ) + I * (u (complexCoordinates z) 1 : ℂ)) univ := by
  have hdir (i : Fin 2) :=
    (weakPartial_to_complex (hweak 0 i)).add
      ((weakPartial_to_complex (hweak 1 i)).const_smul I)
      (locallyIntegrableOn_ofReal_coordinates (hu 0))
      ((locallyIntegrableOn_ofReal_coordinates (hu 1)).smul I)
      (locallyIntegrableOn_ofReal_coordinates (hDu 0 i))
      ((locallyIntegrableOn_ofReal_coordinates (hDu 1 i)).smul I)
  constructor
  · simpa [smul_eq_mul] using hdir 0
  · simpa [smul_eq_mul] using hdir 1

/-- Weak Cauchy–Riemann equations for a continuous genuine planar Sobolev map
imply complex differentiability everywhere. Both the function and its matrix
weak gradient are the project's existing `Vec 2` objects. -/
theorem differentiable_of_weak_cauchyRiemann
    {u : Vec 2 → Vec 2} {Du : Vec 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hc : Continuous u)
    (hweak : ∀ a, HasWeakGradientOn univ (fun x => u x a) (fun x b => Du x a b))
    (hDu : ∀ a b, LocallyIntegrable (fun x => Du x a b))
    (hCR : ∀ᵐ x, Du x 0 0 = Du x 1 1 ∧ Du x 1 0 = -Du x 0 1) :
    Differentiable ℂ (fun z => complexCoordinates.symm (u (complexCoordinates z))) := by
  have hu (a : Fin 2) : LocallyIntegrable (fun x => u x a) :=
    ((continuous_apply a).comp hc).locallyIntegrable
  have hgrad := weakGradient_to_complex hweak hu hDu
  have hx := locallyIntegrableOn_ofReal_coordinates (hDu 0 0)
  have hy := locallyIntegrableOn_ofReal_coordinates (hDu 1 0)
  have hx' := locallyIntegrableOn_ofReal_coordinates (hDu 0 1)
  have hy' := locallyIntegrableOn_ofReal_coordinates (hDu 1 1)
  have hcomb : ∀ᵐ z : ℂ, z ∈ (univ : Set ℂ) →
      ((Du (complexCoordinates z) 0 0 : ℂ) + I * (Du (complexCoordinates z) 1 0 : ℂ)) +
      I * ((Du (complexCoordinates z) 0 1 : ℂ) + I * (Du (complexCoordinates z) 1 1 : ℂ)) = 0 := by
    have ht := Complex.volume_preserving_equiv_pi.quasiMeasurePreserving.ae hCR
    filter_upwards [ht] with z hz _
    have hz' : Du (complexCoordinates z) 0 0 = Du (complexCoordinates z) 1 1 ∧
        Du (complexCoordinates z) 1 0 = -Du (complexCoordinates z) 0 1 := by
      simpa only [complexCoordinates_apply, Complex.measurableEquivPi_apply] using hz
    rw [hz'.1, hz'.2]
    push_cast
    linear_combination (Du (complexCoordinates z) 1 1 : ℂ) * Complex.I_mul_I
  have hcont : ContinuousOn
      (fun z => (u (complexCoordinates z) 0 : ℂ) + I * (u (complexCoordinates z) 1 : ℂ)) univ := by
    simpa only [Function.comp_def, complexCoordinates_symm_apply, mul_comm] using
      (complexCoordinates.symm.continuous.comp (hc.comp complexCoordinates.continuous)).continuousOn
  have hlx : LocallyIntegrableOn
      (fun z => (Du (complexCoordinates z) 0 0 : ℂ) + I * (Du (complexCoordinates z) 1 0 : ℂ)) univ :=
    hx.add (hy.smul I)
  have hly : LocallyIntegrableOn
      (fun z => (Du (complexCoordinates z) 0 1 : ℂ) + I * (Du (complexCoordinates z) 1 1 : ℂ)) univ :=
    hx'.add (hy'.smul I)
  have hd := weyl_lemma_on isOpen_univ hcont hgrad hlx hly hcomb
  simpa only [complexCoordinates_symm_apply, mul_comm] using differentiableOn_univ.mp hd

end GClosure.Analysis.Rigidity
