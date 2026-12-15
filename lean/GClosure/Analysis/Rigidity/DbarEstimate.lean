module

public import GClosure.Analysis.Rigidity.WeylLocal
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section

/-!
# An L² estimate for the distributional Cauchy–Riemann equation

Project the weak x-derivative onto the closure of the range of the test operator
`∂ₓ - I ∂ᵧ`. Commutation of the two weak partials gives the equation for the
projection. Integration by parts gives the norm estimate for the test operator.
-/

noncomputable section

open Complex MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace NNReal

namespace GClosure.Analysis.Rigidity

variable {Ω : Opens ℂ}

private def testPartial (v : ℂ) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  TestFunction.lineDerivCLM ℂ v

private theorem testPartial_apply (v : ℂ) (φ : 𝓓(Ω, ℂ)) (z : ℂ) :
    testPartial v φ z = fderiv ℝ (φ : ℂ → ℂ) z v := by
  rw [testPartial, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp)]

private theorem fderiv_comp_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {φ : ℂ → F}
    (hφ : Differentiable ℝ φ) (z v : ℂ) :
    fderiv ℝ (L ∘ φ) z v = L (fderiv ℝ φ z v) := by
  rw [fderiv_comp z L.differentiableAt (hφ z), L.fderiv, ContinuousLinearMap.comp_apply]

private def conjTest (φ : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  TestFunction.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ

private theorem testPartial_conjTest (v : ℂ) (φ : 𝓓(Ω, ℂ)) (z : ℂ) :
    testPartial v (conjTest φ) z = conj (testPartial v φ z) := by
  rw [testPartial_apply, conjTest, TestFunction.postcompCLM_apply,
    fderiv_comp_clm _ (φ.contDiff.differentiable (by simp)), testPartial_apply]
  rfl

private theorem testPartial_comm (φ : 𝓓(Ω, ℂ)) (z : ℂ) :
    testPartial 1 (testPartial I φ) z = testPartial I (testPartial 1 φ) z := by
  have hfd : Differentiable ℝ (fderiv ℝ (φ : ℂ → ℂ)) :=
    (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hcoe (v : ℂ) : (testPartial v φ : ℂ → ℂ) = fun y => fderiv ℝ (φ : ℂ → ℂ) y v :=
    funext (testPartial_apply v φ)
  have hpart (v w : ℂ) :
      fderiv ℝ (fun y => fderiv ℝ (φ : ℂ → ℂ) y v) z w =
        fderiv ℝ (fderiv ℝ (φ : ℂ → ℂ)) z w v := by
    exact fderiv_comp_clm (ContinuousLinearMap.apply ℝ ℂ v) hfd z w
  rw [testPartial_apply 1, testPartial_apply I]
  simp only [hcoe, hpart]
  exact (ContDiffAt.isSymmSndFDerivAt φ.contDiff.contDiffAt (by simp)).eq _ _

private theorem testMemLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℂ} [IsFiniteMeasureOnCompacts μ] (φ : 𝓓(Ω, F)) : MemLp φ 2 μ :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

private theorem integrable_test_mul {μ : Measure ℂ} [IsFiniteMeasureOnCompacts μ]
    (φ ψ : 𝓓(Ω, ℂ)) : Integrable (fun z => φ z * ψ z) μ :=
  (testMemLp φ).integrable_mul (testMemLp ψ)

private theorem testIntegral_mul (φ : 𝓓(Ω, ℂ)) (g : ℂ → ℂ) :
    (∫ z in Ω, φ z * g z) = ∫ z, φ z * g z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [φ.zero_on_compl hz, Pi.zero_apply, zero_mul]

private theorem integral_mul_testPartial (φ ψ : 𝓓(Ω, ℂ)) (v : ℂ) :
    (∫ z, φ z * testPartial v ψ z) = -∫ z, testPartial v φ z * ψ z := by
  simp only [testPartial_apply]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · simpa only [testPartial_apply] using integrable_test_mul (testPartial v φ) ψ (μ := volume)
  · simpa only [testPartial_apply] using integrable_test_mul φ (testPartial v ψ) (μ := volume)
  · exact integrable_test_mul φ ψ
  · intro z _
    exact φ.contDiff.differentiable (by simp) z
  · intro z _
    exact ψ.contDiff.differentiable (by simp) z

private theorem integral_mixed_testPartial (φ ψ : 𝓓(Ω, ℂ)) :
    (∫ z, testPartial 1 φ z * testPartial I ψ z) =
      ∫ z, testPartial I φ z * testPartial 1 ψ z := by
  have hx := integral_mul_testPartial φ (testPartial I ψ) 1
  have hy := integral_mul_testPartial φ (testPartial 1 ψ) I
  simp_rw [testPartial_comm] at hx
  rw [← neg_inj, ← hx, hy]

private theorem integral_mul_parts {μ : Measure ℂ} {f g : ℂ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ z, f z * g z ∂μ) = (∫ z, (f z).re * g z ∂μ) + I * (∫ z, (f z).im * g z ∂μ) := by
  have hre : Integrable (fun z => ((f z).re : ℂ) * g z) μ := hf.re.ofReal.integrable_mul hg
  have him : Integrable (fun z => ((f z).im : ℂ) * g z) μ := hf.im.ofReal.integrable_mul hg
  rw [← integral_const_mul I, ← integral_add hre (him.const_mul I)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => calc
    f z * g z = (((f z).re : ℂ) + (f z).im * I) * g z := by rw [Complex.re_add_im]
    _ = _ := by ring

private theorem weakDirDeriv_real_on {v : ℂ} {g u : ℂ → ℂ}
    (hw : HasWeakDirDeriv v g u Ω) (φ : 𝓓(Ω, ℝ)) :
    (∫ z in Ω, (fderiv ℝ (φ : ℂ → ℝ) z v : ℂ) * u z) = -∫ z in Ω, (φ z : ℂ) * g z := by
  simp only [← Complex.real_smul]
  have hx : (∫ z in Ω, fderiv ℝ (φ : ℂ → ℝ) z v • u z) =
      ∫ z, fderiv ℝ (φ : ℂ → ℝ) z v • u z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (φ.tsupport_subset h)),
      zero_apply, zero_smul]
  have hy : (∫ z in Ω, φ z • g z) = ∫ z, φ z • g z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [φ.zero_on_compl hz, Pi.zero_apply, zero_smul]
  rw [hx, hy]
  exact hw φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset

private theorem weakDirDeriv_complex_on {v : ℂ} {g u : ℂ → ℂ}
    (hw : HasWeakDirDeriv v g u Ω) (hu : MemLp u 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) (φ : 𝓓(Ω, ℂ)) :
    (∫ z in Ω, testPartial v φ z * u z) = -∫ z in Ω, φ z * g z := by
  have hd := φ.contDiff.differentiable (by simp)
  have hre := weakDirDeriv_real_on hw (TestFunction.postcompCLM Complex.reCLM φ)
  have him := weakDirDeriv_real_on hw (TestFunction.postcompCLM Complex.imCLM φ)
  simp_rw [TestFunction.postcompCLM_apply, fderiv_comp_clm _ hd, ← testPartial_apply,
    Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  rw [integral_mul_parts (testMemLp (testPartial v φ)) hu, integral_mul_parts (testMemLp φ) hg,
    hre, him]
  ring

private theorem weakGradient_mixed_on {u gx gy : ℂ → ℂ}
    (hw : HasWeakGradient gx gy u Ω) (hu : MemLp u 2 (volume.restrict Ω))
    (hx : MemLp gx 2 (volume.restrict Ω)) (hy : MemLp gy 2 (volume.restrict Ω))
    (φ : 𝓓(Ω, ℂ)) :
    (∫ z in Ω, testPartial I φ z * gx z) = ∫ z in Ω, testPartial 1 φ z * gy z := by
  have ex := weakDirDeriv_complex_on hw.1 hu hx (testPartial I φ)
  have ey := weakDirDeriv_complex_on hw.2 hu hy (testPartial 1 φ)
  simp_rw [testPartial_comm] at ex
  rw [← neg_inj, ← ex, ey]

private abbrev PlaneL2 (Ω : Opens ℂ) := Lp ℂ 2 ((volume : Measure ℂ).restrict Ω)

private def testToL2 (Ω : Opens ℂ) : 𝓓(Ω, ℂ) →ₗ[ℂ] PlaneL2 Ω where
  toFun φ := (testMemLp φ).toLp φ
  map_add' φ ψ := (testMemLp φ).toLp_add (testMemLp ψ)
  map_smul' c φ := MemLp.toLp_const_smul c (testMemLp φ)

private theorem testToL2_ae (φ : 𝓓(Ω, ℂ)) :
    testToL2 Ω φ =ᵐ[volume.restrict Ω] (φ : ℂ → ℂ) :=
  (testMemLp φ).coeFn_toLp

private theorem inner_eq_integral_of_ae {μ : Measure ℂ} {a b : Lp ℂ 2 μ} {f g : ℂ → ℂ}
    (ha : a =ᵐ[μ] f) (hb : b =ᵐ[μ] g) :
    ⟪a, b⟫_ℂ = ∫ z, conj (f z) * g z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hb] with z hza hzb
  simpa only [hza, hzb] using RCLike.inner_apply' (f z) (g z)

private theorem norm_sq_toLp_eq {μ : Measure ℂ} {f : ℂ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  have hInt : Integrable (fun z => conj (f z) * f z) μ := hf.star.integrable_mul hf
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq_integral_of_ae hf.coeFn_toLp hf.coeFn_toLp,
    ← integral_re hInt]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (conj (f z) * f z).re = ‖f z‖ ^ 2
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem lintegral_sq_norm_eq {μ : Measure ℂ} {f : ℂ → ℂ} (hf : MemLp f 2 μ) :
    (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ) = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  rw [norm_sq_toLp_eq]
  exact (ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)).symm

private theorem norm_sq_testToL2 (φ : 𝓓(Ω, ℂ)) :
    ‖testToL2 Ω φ‖ ^ 2 = ∫ z in Ω, ‖φ z‖ ^ 2 :=
  norm_sq_toLp_eq (testMemLp φ)

private def testDbarAdjoint : 𝓓(Ω, ℂ) →ₗ[ℂ] 𝓓(Ω, ℂ) :=
  (testPartial (Ω := Ω) 1).toLinearMap - I • (testPartial (Ω := Ω) I).toLinearMap

private theorem testDbarAdjoint_apply (φ : 𝓓(Ω, ℂ)) (z : ℂ) :
    testDbarAdjoint φ z = testPartial 1 φ z - I * testPartial I φ z := rfl

private theorem norm_sub_I_mul_sq (a b : ℂ) :
    ‖a - I * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (conj a * b).im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem integral_cross_im_zero (φ : 𝓓(Ω, ℂ)) :
    (∫ z in Ω, (conj (testPartial 1 φ z) * testPartial I φ z).im) = 0 := by
  have hI : Integrable (fun z => conj (testPartial 1 φ z) * testPartial I φ z)
      (volume.restrict Ω) := (testMemLp (testPartial 1 φ)).star.integrable_mul
    (testMemLp (testPartial I φ))
  have hcomm : (∫ z in Ω, testPartial 1 (conjTest φ) z * testPartial I φ z) =
      ∫ z in Ω, testPartial I (conjTest φ) z * testPartial 1 φ z := by
    rw [testIntegral_mul, testIntegral_mul]
    exact integral_mixed_testPartial (conjTest φ) φ
  simp_rw [testPartial_conjTest] at hcomm
  have hconj : (∫ z in Ω, conj (testPartial I φ z) * testPartial 1 φ z) =
      conj (∫ z in Ω, conj (testPartial 1 φ z) * testPartial I φ z) := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      rw [map_mul, starRingEnd_self_apply, mul_comm]
  have hzero := congrArg Complex.im (hcomm.trans hconj)
  rw [Complex.conj_im] at hzero
  calc
    _ = (∫ z in Ω, conj (testPartial 1 φ z) * testPartial I φ z).im := integral_im hI
    _ = 0 := by linarith

private theorem norm_testPartial_le (φ : 𝓓(Ω, ℂ)) :
    ‖testToL2 Ω (testPartial 1 φ)‖ ≤ ‖testToL2 Ω (testDbarAdjoint φ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_testToL2, norm_sq_testToL2]
  simp_rw [testDbarAdjoint_apply, norm_sub_I_mul_sq]
  have hx : Integrable (fun z => ‖testPartial 1 φ z‖ ^ 2) (volume.restrict Ω) :=
    (testMemLp (testPartial 1 φ)).norm.integrable_sq
  have hy : Integrable (fun z => ‖testPartial I φ z‖ ^ 2) (volume.restrict Ω) :=
    (testMemLp (testPartial I φ)).norm.integrable_sq
  have hc : Integrable (fun z => conj (testPartial 1 φ z) * testPartial I φ z)
      (volume.restrict Ω) := (testMemLp (testPartial 1 φ)).star.integrable_mul
    (testMemLp (testPartial I φ))
  have hxy : Integrable (fun z => ‖testPartial 1 φ z‖ ^ 2 + ‖testPartial I φ z‖ ^ 2)
      (volume.restrict Ω) := hx.add hy
  have hcross : Integrable (fun z => 2 * (conj (testPartial 1 φ z) * testPartial I φ z).im)
      (volume.restrict Ω) := hc.im.const_mul 2
  rw [integral_add hxy hcross, integral_add hx hy,
    integral_const_mul, integral_cross_im_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

private theorem weakGradient_test_pairing {u gx gy : ℂ → ℂ}
    (hw : HasWeakGradient gx gy u Ω) (hu : MemLp u 2 (volume.restrict Ω))
    (hx : MemLp gx 2 (volume.restrict Ω)) (hy : MemLp gy 2 (volume.restrict Ω))
    (he : MemLp (fun z => gx z + I * gy z) 2 (volume.restrict Ω)) (φ : 𝓓(Ω, ℂ)) :
    ⟪testToL2 Ω (testDbarAdjoint φ), hx.toLp gx⟫_ℂ =
      ⟪testToL2 Ω (testPartial 1 φ), he.toLp (fun z => gx z + I * gy z)⟫_ℂ := by
  rw [inner_eq_integral_of_ae (testToL2_ae (testDbarAdjoint φ)) hx.coeFn_toLp,
    inner_eq_integral_of_ae (testToL2_ae (testPartial 1 φ)) he.coeFn_toLp]
  have h₁ (z : ℂ) : conj (testDbarAdjoint φ z) * gx z =
      conj (testPartial 1 φ z) * gx z + I * (conj (testPartial I φ z) * gx z) := by
    rw [testDbarAdjoint_apply, map_sub, map_mul, Complex.conj_I]
    ring
  have h₂ (z : ℂ) : conj (testPartial 1 φ z) * (gx z + I * gy z) =
      conj (testPartial 1 φ z) * gx z + I * (conj (testPartial 1 φ z) * gy z) := by ring
  simp_rw [h₁, h₂]
  have hxx : Integrable (fun z => conj (testPartial 1 φ z) * gx z) (volume.restrict Ω) :=
    (testMemLp (testPartial 1 φ)).star.integrable_mul hx
  have hxy : Integrable (fun z => conj (testPartial 1 φ z) * gy z) (volume.restrict Ω) :=
    (testMemLp (testPartial 1 φ)).star.integrable_mul hy
  have hyx : Integrable (fun z => conj (testPartial I φ z) * gx z) (volume.restrict Ω) :=
    (testMemLp (testPartial I φ)).star.integrable_mul hx
  rw [integral_add hxx (hyx.const_mul I), integral_add hxx (hxy.const_mul I)]
  simp_rw [integral_const_mul]
  have hm := weakGradient_mixed_on hw hu hx hy (conjTest φ)
  simp_rw [testPartial_conjTest] at hm
  rw [hm]

private theorem exists_projection_residual {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] H) (X : H) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ φ : E, ‖⟪T φ, X⟫_ℂ‖ ≤ ‖T φ‖ * M) :
    ∃ F : H, (∀ φ : E, ⟪T φ, F⟫_ℂ = 0) ∧ ‖X - F‖ ≤ M := by
  let K := (LinearMap.range T).topologicalClosure
  let P := K.starProjection X
  have hP : P ∈ K := K.starProjection_apply_mem X
  have hF : X - P ∈ Kᗮ := K.sub_starProjection_mem_orthogonal X
  refine ⟨X - P, fun φ => Submodule.inner_right_of_mem_orthogonal
    ((LinearMap.range T).le_topologicalClosure ⟨φ, rfl⟩) hF, ?_⟩
  rw [sub_sub_cancel]
  have hClosed : IsClosed {t : H | ‖⟪t, X⟫_ℂ‖ ≤ ‖t‖ * M} :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_norm.mul continuous_const)
  have hSub : (LinearMap.range T : Set H) ⊆ {t : H | ‖⟪t, X⟫_ℂ‖ ≤ ‖t‖ * M} := by
    rintro _ ⟨φ, rfl⟩
    exact hBound φ
  have hPX : ‖⟪P, X⟫_ℂ‖ ≤ ‖P‖ * M := closure_minimal hSub hClosed hP
  have hPP : ⟪P, X⟫_ℂ = ⟪P, P⟫_ℂ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_right]
    exact Submodule.inner_right_of_mem_orthogonal hP hF
  by_cases h0 : P = 0
  · simpa only [h0, norm_zero] using hM
  · rw [hPP, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at hPX
    exact le_of_mul_le_mul_left hPX (norm_pos_iff.mpr h0)

private theorem exists_projected_field {u gx gy : ℂ → ℂ}
    (hw : HasWeakGradient gx gy u Ω) (hu : MemLp u 2 (volume.restrict Ω))
    (hx : MemLp gx 2 (volume.restrict Ω)) (hy : MemLp gy 2 (volume.restrict Ω))
    (he : MemLp (fun z => gx z + I * gy z) 2 (volume.restrict Ω)) :
    ∃ F : PlaneL2 Ω, (∀ φ : 𝓓(Ω, ℂ), ⟪testToL2 Ω (testDbarAdjoint φ), F⟫_ℂ = 0) ∧
      ‖hx.toLp gx - F‖ ≤ ‖he.toLp (fun z => gx z + I * gy z)‖ := by
  let X : PlaneL2 Ω := hx.toLp gx
  let E : PlaneL2 Ω := he.toLp (fun z => gx z + I * gy z)
  let T : 𝓓(Ω, ℂ) →ₗ[ℂ] PlaneL2 Ω := (testToL2 Ω).comp testDbarAdjoint
  have hBound (φ : 𝓓(Ω, ℂ)) : ‖⟪T φ, X⟫_ℂ‖ ≤ ‖T φ‖ * ‖E‖ := calc
    _ = ‖⟪testToL2 Ω (testPartial 1 φ), E⟫_ℂ‖ :=
      congrArg norm (weakGradient_test_pairing hw hu hx hy he φ)
    _ ≤ ‖testToL2 Ω (testPartial 1 φ)‖ * ‖E‖ := norm_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_testPartial_le φ) (norm_nonneg E)
  exact exists_projection_residual T X (norm_nonneg E) hBound

private theorem weakDbar_of_orthogonal (F : PlaneL2 Ω)
    (hF : ∀ φ : 𝓓(Ω, ℂ), ⟪testToL2 Ω (testDbarAdjoint φ), F⟫_ℂ = 0)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ z, ((fderiv ℝ φ z 1 : ℂ) + I * (fderiv ℝ φ z I : ℂ)) * F z) = 0 := by
  let ψ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hc, hs⟩
  let Ψ : 𝓓(Ω, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM ψ
  have hψ := hF Ψ
  rw [inner_eq_integral_of_ae (testToL2_ae (testDbarAdjoint Ψ)) Filter.EventuallyEq.rfl] at hψ
  have hpart (v z : ℂ) : testPartial v Ψ z = (fderiv ℝ φ z v : ℂ) := by
    rw [testPartial_apply, show (Ψ : ℂ → ℂ) = Complex.ofRealCLM ∘ φ from rfl,
      fderiv_comp_clm _ (hφ.differentiable (by simp)), Complex.ofRealCLM_apply]
  have hterm (z : ℂ) : conj (testDbarAdjoint Ψ z) =
      (fderiv ℝ φ z 1 : ℂ) + I * (fderiv ℝ φ z I : ℂ) := by
    rw [testDbarAdjoint_apply, hpart, hpart, map_sub, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal, neg_mul, sub_neg_eq_add]
  simp_rw [hterm] at hψ
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set ℂ)) (fun z hz => by
    simp [fderiv_of_notMem_tsupport ℝ (fun h => hz (hs h))])] at hψ

private theorem lintegral_dist_le {μ : Measure ℂ} {gx e : ℂ → ℂ} (F : Lp ℂ 2 μ)
    (hx : MemLp gx 2 μ) (he : MemLp e 2 μ) (hF : ‖hx.toLp gx - F‖ ≤ ‖he.toLp e‖) :
    (∫⁻ z, ENNReal.ofReal (‖gx z - F z‖ ^ 2) ∂μ) ≤ ∫⁻ z, ENNReal.ofReal (‖e z‖ ^ 2) ∂μ := by
  have hMem := Lp.memLp F
  have hdiff : MemLp (fun z => gx z - F z) 2 μ := hx.sub hMem
  have hLp : hdiff.toLp (fun z => gx z - F z) = hx.toLp gx - F := by
    rw [show hdiff.toLp (fun z => gx z - F z) = hx.toLp gx - hMem.toLp F from
      MemLp.toLp_sub hx hMem, Lp.toLp_coeFn]
  rw [lintegral_sq_norm_eq hdiff, lintegral_sq_norm_eq he, hLp]
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hF)

/-- A weak gradient admits an L² approximation of its x-partial by a solution of the
distributional Cauchy–Riemann equation, with error controlled by its Cauchy–Riemann defect. -/
theorem exists_dbar_approximation {V : Set ℂ} (hV : IsOpen V) {u gx gy : ℂ → ℂ}
    (hu : MemLp u 2 (volume.restrict V)) (hx : MemLp gx 2 (volume.restrict V))
    (hy : MemLp gy 2 (volume.restrict V)) (hw : HasWeakGradient gx gy u V) :
    ∃ f : ℂ → ℂ, MemLp f 2 (volume.restrict V) ∧
      (∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∫ z, ((fderiv ℝ φ z 1 : ℂ) + I * (fderiv ℝ φ z I : ℂ)) * f z) = 0) ∧
      (∫⁻ z in V, ENNReal.ofReal (‖gx z - f z‖ ^ 2)) ≤
        ∫⁻ z in V, ENNReal.ofReal (‖gx z + I * gy z‖ ^ 2) := by
  let Ω : Opens ℂ := ⟨V, hV⟩
  have he : MemLp (fun z => gx z + I * gy z) 2 (volume.restrict Ω) := hx.add (hy.const_mul I)
  obtain ⟨F, hFweak, hFdist⟩ := exists_projected_field (Ω := Ω) hw hu hx hy he
  exact ⟨F, Lp.memLp F, weakDbar_of_orthogonal F hFweak, lintegral_dist_le F hx he hFdist⟩

end GClosure.Analysis.Rigidity
