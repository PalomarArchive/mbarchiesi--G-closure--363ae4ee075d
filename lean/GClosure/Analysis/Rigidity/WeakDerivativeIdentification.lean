module

/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
public import GClosure.Analysis.Rigidity.WeylLocal
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-!
Extracted from `RiemannDynamics/Analysis/Sobolev/WeakDeriv.lean`,
https://github.com/will1491/RiemannDynamics, commit
`b3fa37cc0f18a23ea66b654ea3f73eb472129010`.
The concluding derivative-identification theorem is the project-specific bridge.
-/
open MeasureTheory Complex
open scoped ContDiff
namespace GClosure.Analysis.Rigidity
variable {f g g₁ g₂ : ℂ → ℂ} {v : ℂ} {Ω : Set ℂ}

/-- **Uniqueness of weak derivatives.** On an open set two weak directional
derivatives of the same function in the same direction agree almost everywhere
(the fundamental lemma of the calculus of variations). -/
theorem HasWeakDirDeriv.ae_eq (hΩ : IsOpen Ω)
    (h₁ : HasWeakDirDeriv v g₁ f Ω) (h₂ : HasWeakDirDeriv v g₂ f Ω)
    (hg₁ : LocallyIntegrableOn g₁ Ω) (hg₂ : LocallyIntegrableOn g₂ Ω) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω → g₁ z = g₂ z := by
  -- (smooth, compactly supported real `φ` with `tsupport φ ⊆ Ω`) • (locally integrable on `Ω`)
  -- is integrable on all of `ℂ`.
  have integ : ∀ (φ : ℂ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ {g : ℂ → ℂ}, LocallyIntegrableOn g Ω → Integrable (fun z => φ z • g z) volume := by
    intro φ hφ hcs htsupp g hg
    have hK : IsCompact (tsupport φ) := hcs
    have hgon : IntegrableOn g (tsupport φ) volume :=
      hg.integrableOn_compact_subset htsupp hK
    have hon : IntegrableOn (fun z => φ z • g z) (tsupport φ) volume :=
      hgon.continuousOn_smul hφ.continuous.continuousOn hK
    have hsupp : Function.support (fun z => φ z • g z) ⊆ tsupport φ := by
      intro z hz
      apply subset_tsupport φ
      simp only [Function.mem_support] at hz ⊢
      intro hφz; apply hz; simp [hφz]
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hon
  -- The fundamental lemma of the calculus of variations applied to `g₁ - g₂`.
  have key : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω → (g₁ - g₂) z = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg₁.sub hg₂)
    intro φ hφ hcs htsupp
    have e1 : ∫ z, φ z • g₁ z = ∫ z, φ z • g₂ z := by
      refine neg_inj.mp ?_
      rw [← h₁ φ hφ hcs htsupp, ← h₂ φ hφ hcs htsupp]
    have hi1 := integ φ hφ hcs htsupp hg₁
    have hi2 := integ φ hφ hcs htsupp hg₂
    calc ∫ z, φ z • (g₁ - g₂) z
        = ∫ z, (φ z • g₁ z - φ z • g₂ z) := by
          apply integral_congr_ae
          filter_upwards with z
          rw [Pi.sub_apply]; exact smul_sub _ _ _
      _ = (∫ z, φ z • g₁ z) - ∫ z, φ z • g₂ z := integral_sub hi1 hi2
      _ = 0 := by rw [e1]; ring
  filter_upwards [key] with z hz hzΩ
  have := hz hzΩ
  simpa [Pi.sub_apply, sub_eq_zero] using this

/-- **Classical derivatives are weak derivatives.** A `C¹` function on an open
set has its classical directional derivative `z ↦ (fderiv ℝ f z) v` as a weak
directional derivative — integration by parts with no boundary term. -/
theorem HasWeakDirDeriv.of_contDiffOn (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) :
    HasWeakDirDeriv v (fun z => (fderiv ℝ f z) v) f Ω := by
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
  change ∫ z, ((fderiv ℝ φ z) v) • f z = - ∫ z, φ z • ((fderiv ℝ f z) v)
  -- Local integrability of `f` and of its directional derivative on `Ω`.
  have hfloc : LocallyIntegrableOn f Ω :=
    hf.continuousOn.locallyIntegrableOn hΩ.measurableSet
  have hf'loc : LocallyIntegrableOn (fun z => (fderiv ℝ f z) v) Ω :=
    ((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).locallyIntegrableOn
      hΩ.measurableSet
  have hcont_dφ : Continuous (fun z => (fderiv ℝ φ z) v) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcs_dφ : HasCompactSupport (fun z => (fderiv ℝ φ z) v) :=
    HasCompactSupport.fderiv_apply ℝ hcs v
  have hts_dφ : tsupport (fun z => (fderiv ℝ φ z) v) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans htsupp
  -- The three integrability hypotheses of the integration-by-parts lemma.
  have h1 : Integrable (fun x => (fderiv ℝ φ x) v • f x) volume :=
    integ _ hcont_dφ hcs_dφ hts_dφ hfloc
  have h2 : Integrable (fun x => φ x • (fderiv ℝ f x) v) volume :=
    integ _ hφ.continuous hcs htsupp hf'loc
  have h3 : Integrable (fun x => φ x • f x) volume :=
    integ _ hφ.continuous hcs htsupp hfloc
  -- Differentiability witnesses on the relevant supports.
  have hd1 : ∀ x ∈ tsupport f, DifferentiableAt ℝ φ x :=
    fun x _ => (hφ.differentiable (by norm_num)).differentiableAt
  have hd2 : ∀ x ∈ tsupport φ, DifferentiableAt ℝ f x :=
    fun x hx => (hf.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (htsupp hx))
  have L := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h1 h2 h3 hd1 hd2
  have L' : (∫ z, φ z • ((fderiv ℝ f z) v)) = -∫ z, ((fderiv ℝ φ z) v) • f z := L
  rw [L', neg_neg]


/-- Once Weyl's lemma gives holomorphicity, the certified weak x-partial is
the actual complex derivative almost everywhere. -/
theorem deriv_ae_eq_weak_x (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    (hw : HasWeakDirDeriv 1 g f Ω) (hg : LocallyIntegrableOn g Ω) :
    ∀ᵐ z, z ∈ Ω → deriv f z = g z := by
  have hC : ContDiffOn ℝ 1 f Ω := (hf.contDiffOn hΩ).restrict_scalars ℝ
  have hclass : HasWeakDirDeriv 1 (fun z => (fderiv ℝ f z) 1) f Ω :=
    HasWeakDirDeriv.of_contDiffOn hΩ hC
  have hloc : LocallyIntegrableOn (fun z => (fderiv ℝ f z) 1) Ω :=
    ((hC.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).locallyIntegrableOn
      hΩ.measurableSet
  filter_upwards [HasWeakDirDeriv.ae_eq hΩ hclass hw hloc hg] with z hz hzΩ
  have hd := (hf z hzΩ).differentiableAt (hΩ.mem_nhds hzΩ)
  obtain ⟨hr, hCR⟩ := differentiableAt_complex_iff_differentiableAt_real.mp hd
  rw [complexOfReal_deriv hr hCR]
  exact hz hzΩ

end GClosure.Analysis.Rigidity
