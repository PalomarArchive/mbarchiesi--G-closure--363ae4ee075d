module

public import GClosure.Foundations.PeriodicSobolev
public import GClosure.Homogenization.SobolevGluing
public import GClosure.Homogenization.PeriodicRescalingAndMollification
public import GClosure.Homogenization.RegistryStatement

@[expose] public section

/-!
# Two-dimensional periodic Sobolev correctors

The bundled type `SobolevPeriodicCorrector2D L` of `L`-periodic Sobolev maps
`ℝ² → ℝ²` with `L⁴` integrability on the supercell and a weak gradient on the
whole plane.
Contents: zero-mean gradient, subtraction of constants and mean-zero
normalisation, smooth `L⁴` approximation, the mean-zero `L⁴` Poincaré inequality,
and the bridges to `Variational.PeriodicCorrector 2 2 4 L` and to the registry
type `Registry.PeriodicSobolevCorrector 2 2 4 L`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Matrix Convolution

namespace GClosure.Foundations

/-- A genuine periodic Sobolev corrector. The weak derivative is certified on all
of the ambient space, so a periodic extension with jumps at cell boundaries is
not admissible. Integrability is explicit. -/
structure SobolevPeriodicCorrector2D (L : ℕ) where
  toFun : Vec 2 → Vec 2
  gradient : Vec 2 → Mat 2 2
  periodic_toFun : IsPeriodicOnSupercell L toFun
  periodic_gradient : IsPeriodicOnSupercell L gradient
  memLp : ∀ a : Fin 2,
    MemLp (fun x => toFun x a) 4 (volume.restrict (supercellOpen 2 L))
  gradient_memLp : ∀ a b : Fin 2,
    MemLp (fun x => gradient x a b) 4 (volume.restrict (supercellOpen 2 L))
  locallyIntegrable : ∀ a : Fin 2, LocallyIntegrable (fun x => toFun x a) volume
  gradient_locallyIntegrable : ∀ a b : Fin 2,
    LocallyIntegrable (fun x => gradient x a b) volume
  hasWeakGradient : ∀ a : Fin 2,
    HasWeakGradientOn Set.univ (fun x => toFun x a) (fun x b => gradient x a b)

namespace SobolevPeriodicCorrector2D

theorem weakGradient_on_cell {L : ℕ} (u : SobolevPeriodicCorrector2D L) (a : Fin 2) :
    HasWeakGradientOn (supercellOpen 2 L) (fun x => u.toFun x a)
      (fun x b => u.gradient x a b) :=
  Homogenization.HasWeakGradientOn.restrict (isOpen_supercellOpen 2 L)
    (Set.subset_univ _) (u.hasWeakGradient a)

end SobolevPeriodicCorrector2D

/-- The zero corrector satisfies every Sobolev requirement. -/
noncomputable def sobolevZeroCorrector (L : ℕ) : SobolevPeriodicCorrector2D L where
  toFun := 0
  gradient := 0
  periodic_toFun := fun _ _ => rfl
  periodic_gradient := fun _ _ => rfl
  memLp := fun _ => MemLp.zero
  gradient_memLp := fun _ _ => MemLp.zero
  locallyIntegrable := fun _ => locallyIntegrable_const 0
  gradient_locallyIntegrable := fun _ _ => locallyIntegrable_const 0
  hasWeakGradient := by
    intro a b φ hφ hφc hφs
    simp

/-- A zero map has zero certified gradient almost everywhere: the gradient field of a
corrector is not independent of the map. -/
theorem SobolevPeriodicCorrector2D.gradient_ae_zero_of_toFun_zero {L : ℕ}
    (u : SobolevPeriodicCorrector2D L) (hu : ∀ x, u.toFun x = 0) (a b : Fin 2) :
    (fun x => u.gradient x a b) =ᵐ[volume] (fun _ => 0) := by
  have hfun : (fun x => u.toFun x a) = (fun _ : Vec 2 => (0 : ℝ)) := by
    funext x
    rw [hu x]
    rfl
  have hweak := u.hasWeakGradient a b
  rw [hfun] at hweak
  have hzero : HasWeakPartialDerivOn Set.univ b (fun _ : Vec 2 => (0 : ℝ)) (fun _ => 0) := by
    intro φ hφ hφc hφs
    simp
  have h := HasWeakPartialDerivOn.ae_eq isOpen_univ
    ((u.gradient_locallyIntegrable a b).locallyIntegrableOn Set.univ)
    ((locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn Set.univ) hweak hzero
  simpa only [Measure.restrict_univ] using h

/-- Every periodic Sobolev corrector has zero-mean weak gradient on $(0, L)^2$. -/
theorem SobolevPeriodicCorrector2D.integral_gradient_eq_zero {L : ℕ}
    (u : SobolevPeriodicCorrector2D L) (a b : Fin 2) :
    (∫ x in supercellOpen 2 L, u.gradient x a b) = 0 := by
  rw [← integral_mul_periodicCellCutoff_eq_setIntegral L (u.gradient_locallyIntegrable a b)
    (fun x i => congrFun (congrFun (u.periodic_gradient x i) a) b)]
  have hweak := u.hasWeakGradient a b (periodicCellCutoff L) (contDiff_periodicCellCutoff L)
    (hasCompactSupport_periodicCellCutoff L) (Set.subset_univ _)
  rw [setIntegral_univ, setIntegral_univ] at hweak
  dsimp only at hweak
  have hlhs : (∫ x, u.toFun x a * (fderiv ℝ (periodicCellCutoff L) x) (basisVec b)) = 0 :=
    integral_mul_fderiv_periodicCellCutoff_eq_zero L (u.locallyIntegrable a)
      (fun x i => congrFun (u.periodic_toFun x i) a) b
  linarith

/-- Subtracting a constant vector from a periodic Sobolev corrector preserves all corrector
certificates and leaves the gradient unchanged. -/
noncomputable def SobolevPeriodicCorrector2D.subConst {L : ℕ}
    (u : SobolevPeriodicCorrector2D L) (c : Vec 2) : SobolevPeriodicCorrector2D L where
  toFun := fun x => u.toFun x - c
  gradient := u.gradient
  periodic_toFun := fun x i => by simp [u.periodic_toFun x i]
  periodic_gradient := u.periodic_gradient
  memLp := fun a => by
    let : IsFiniteMeasure (volume.restrict (supercellOpen 2 L)) :=
      isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
    exact (u.memLp a).sub (memLp_const (c a))
  gradient_memLp := u.gradient_memLp
  locallyIntegrable := fun a => (u.locallyIntegrable a).sub (locallyIntegrable_const (c a))
  gradient_locallyIntegrable := u.gradient_locallyIntegrable
  hasWeakGradient := by
    intro a b φ hφ hφc hφs
    have hu := u.hasWeakGradient a b φ hφ hφc hφs
    have hc := (Homogenization.HasWeakPartialDerivOn.of_contDiff
      (U := Set.univ) (i := b) (f := fun _ : Vec 2 => c a) contDiff_const) φ hφ hφc hφs
    rw [setIntegral_univ, setIntegral_univ] at hu hc ⊢
    dsimp only at hu hc ⊢
    have hcrhs : (∫ x : Vec 2, (fderiv ℝ (fun _ : Vec 2 => c a) x) (basisVec b) * φ x) = 0 := by
      simp
    rw [hcrhs, neg_zero] at hc
    have hdφ_cont : Continuous (fun x => (fderiv ℝ φ x) (basisVec b)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) (basisVec b)) :=
      hφc.fderiv_apply (𝕜 := ℝ) (basisVec b)
    have hint1 : Integrable (fun x => u.toFun x a * (fderiv ℝ φ x) (basisVec b)) volume := by
      simpa [smul_eq_mul] using
        (u.locallyIntegrable a).integrable_smul_right_of_hasCompactSupport hdφ_cont hdφ_supp
    have hint2 : Integrable (fun x => c a * (fderiv ℝ φ x) (basisVec b)) volume := by
      simpa [smul_eq_mul] using
        (locallyIntegrable_const (c a)).integrable_smul_right_of_hasCompactSupport hdφ_cont hdφ_supp
    have hsub : (fun x => (u.toFun x - c) a * (fderiv ℝ φ x) (basisVec b)) =
        fun x => u.toFun x a * (fderiv ℝ φ x) (basisVec b) -
          c a * (fderiv ℝ φ x) (basisVec b) := by
      funext x
      simp [sub_mul]
    rw [hsub, integral_sub hint1 hint2, hu, hc, sub_zero]

/-! ## Smart constructor, smooth approximation and Poincaré inequality -/

/-- Smart constructor for `SobolevPeriodicCorrector2D L` from $L$-periodic maps and gradients
in $L^4((0, L)^2)$ satisfying `HasWeakGradientOn Set.univ`. -/
noncomputable def SobolevPeriodicCorrector2D.ofPeriodicL4 {L : ℕ} (hL : 1 ≤ L)
    (toFun : Vec 2 → Vec 2) (gradient : Vec 2 → Mat 2 2)
    (hper_fun : IsPeriodicOnSupercell L toFun)
    (hper_grad : IsPeriodicOnSupercell L gradient)
    (hmemLp : ∀ a : Fin 2, MemLp (fun x => toFun x a) 4 (volume.restrict (supercellOpen 2 L)))
    (hgrad_memLp : ∀ a b : Fin 2,
      MemLp (fun x => gradient x a b) 4 (volume.restrict (supercellOpen 2 L)))
    (hwg : ∀ a : Fin 2, HasWeakGradientOn Set.univ (fun x => toFun x a) (fun x b => gradient x a b)) :
    SobolevPeriodicCorrector2D L :=
  { toFun := toFun
    gradient := gradient
    periodic_toFun := hper_fun
    periodic_gradient := hper_grad
    memLp := hmemLp
    gradient_memLp := hgrad_memLp
    locallyIntegrable := fun a => by
      let : IsFiniteMeasure (volume.restrict (supercellOpen 2 L)) :=
        isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
      exact locallyIntegrable_of_isPeriodicOnSupercell hL
        ((hmemLp a).integrable (by norm_num))
        (fun x i => congrFun (hper_fun x i) a)
    gradient_locallyIntegrable := fun a b => by
      let : IsFiniteMeasure (volume.restrict (supercellOpen 2 L)) :=
        isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
      exact locallyIntegrable_of_isPeriodicOnSupercell hL
        ((hgrad_memLp a b).integrable (by norm_num))
        (fun x i => congrFun (congrFun (hper_grad x i) a) b)
    hasWeakGradient := hwg }

set_option maxHeartbeats 800000 in
/-- Every component of a periodic Sobolev corrector on $(0, L)^2$ can be approximated in
$L^4((0, L)^2)$ (along with its weak partial derivatives) by $C^\infty(\mathbb{R}^2)$ functions. -/
theorem SobolevPeriodicCorrector2D.exists_smooth_approx {L : ℕ} (hL : 1 ≤ L)
    (u : SobolevPeriodicCorrector2D L) (a : Fin 2) :
    ∃ w : ℕ → Vec 2 → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (w n)) ∧
      Tendsto (fun n => eLpNorm (w n - fun x => u.toFun x a) 4
        (volume.restrict (supercellOpen 2 L))) atTop (𝓝 0) ∧
      ∀ b : Fin 2,
        Tendsto (fun n => eLpNorm ((fun x => (fderiv ℝ (w n) x) (basisVec b)) -
          fun x => u.gradient x a b) 4
          (volume.restrict (supercellOpen 2 L))) atTop (𝓝 0) := by
  let K : Set (Vec 2) := periodicBox2D L 3
  have hKm : MeasurableSet K := measurableSet_periodicBox2D L 3
  let : IsFiniteMeasure (volume.restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    unfold K periodicBox2D
    rw [MeasureTheory.volume_pi_pi]
    simp only [Fin.prod_univ_two, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let ua : Vec 2 → ℝ := fun x => u.toFun x a
  let da : Fin 2 → Vec 2 → ℝ := fun b x => u.gradient x a b
  have hua_K : MemLp ua 4 (volume.restrict K) :=
    memLp_periodicBox2D_of_isPeriodicOnSupercell hL 3
      (u.memLp a) (fun x i => congrFun (u.periodic_toFun x i) a)
  have hda_K : ∀ b : Fin 2, MemLp (da b) 4 (volume.restrict K) :=
    fun b => memLp_periodicBox2D_of_isPeriodicOnSupercell hL 3
      (u.gradient_memLp a b) (fun x i => congrFun (congrFun (u.periodic_gradient x i) a) b)
  have hua_ind : MemLp (K.indicator ua) 4 volume :=
    (memLp_indicator_iff_restrict hKm).mpr hua_K
  have hda_ind : ∀ b : Fin 2, MemLp (K.indicator (da b)) 4 volume :=
    fun b => (memLp_indicator_iff_restrict hKm).mpr (hda_K b)
  have hua_loc : LocallyIntegrable (K.indicator ua) volume :=
    hua_ind.locallyIntegrable (by norm_num)
  have hda_loc : ∀ b : Fin 2, LocallyIntegrable (K.indicator (da b)) volume :=
    fun b => (hda_ind b).locallyIntegrable (by norm_num)
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  let ρ : ℕ → ContDiffBump (0 : Vec 2) := fun n => EllipticPdes.mollifier hδ n
  let w : ℕ → Vec 2 → ℝ :=
    fun n => (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator ua
  let D : Fin 2 → ℕ → Vec 2 → ℝ :=
    fun b n => (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (da b)
  have hw_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (w n) :=
    fun n => HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).hasCompactSupport_normed (ρ n).contDiff_normed hua_loc
  refine ⟨w, hw_smooth, ?_, ?_⟩
  · have hconv := EllipticPdes.Embedding.tendsto_eLpNorm_normed_convolution_sub
      (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 4) (by norm_num) hua_ind
      (φ := ρ) (l := atTop) (EllipticPdes.tendsto_rOut_mollifier hδ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ => by positivity) (fun n => ?_)
    have hae : (w n - ua) =ᵐ[volume.restrict (supercellOpen 2 L)] (w n - K.indicator ua) := by
      filter_upwards [(ae_restrict_iff' (measurableSet_supercellOpen 2 L)).mpr
        (Filter.Eventually.of_forall fun x hx => hx)] with x hx
      have hxK : x ∈ K :=
        closedBall_cthickening_subset_periodicBox2D hL hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (mem_closedBall_self le_rfl)
      simp [Set.indicator_of_mem hxK]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  · intro b
    have hconvD := EllipticPdes.Embedding.tendsto_eLpNorm_normed_convolution_sub
      (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 4) (by norm_num) (hda_ind b)
      (φ := ρ) (l := atTop) (EllipticPdes.tendsto_rOut_mollifier hδ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconvD
      (fun _ => by positivity) (fun n => ?_)
    have hfd_cell : ∀ x ∈ supercellOpen 2 L,
        (fderiv ℝ (w n) x) (basisVec b) = D b n x := by
      intro x hx
      have hx_sub : closedBall x (ρ n).rOut ⊆ K :=
        fun z hz => closedBall_cthickening_subset_periodicBox2D hL hx
          (EllipticPdes.rOut_mollifier_le hδ n) hz
      have hρd : ∀ k : ℕ∞, ContDiff ℝ k ((ρ n).normed volume) := fun _ => (ρ n).contDiff_normed
      have hρ_supp : HasCompactSupport ((ρ n).normed volume) := (ρ n).hasCompactSupport_normed
      let L₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
      have hderiv : HasFDerivAt (w n)
          (convolution (fderiv ℝ ((ρ n).normed volume)) (K.indicator ua) (L₀.precompL (Vec 2))
            volume x) x :=
        hρ_supp.hasFDerivAt_convolution_left L₀ (hρd 1) hua_loc x
      rw [hderiv.fderiv]
      have hdρ_supp : HasCompactSupport (fderiv ℝ ((ρ n).normed volume)) := hρ_supp.fderiv ℝ
      have hdρ_cont : Continuous (fderiv ℝ ((ρ n).normed volume)) :=
        (hρd 1).continuous_fderiv one_ne_zero
      have hconv_ex : ConvolutionExistsAt (fderiv ℝ ((ρ n).normed volume)) (K.indicator ua) x
          (L₀.precompL (Vec 2)) volume :=
        hdρ_supp.convolutionExists_left (L₀.precompL (Vec 2)) hdρ_cont hua_loc x
      rw [convolution_def, ContinuousLinearMap.integral_apply hconv_ex.integrable]
      simp only [ContinuousLinearMap.precompL_apply, L₀, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hself := integral_sub_left_eq_self
        (fun t => (fderiv ℝ ((ρ n).normed volume) t) (basisVec b) * K.indicator ua (x - t))
        volume x
      simp only [sub_sub_cancel] at hself
      rw [← hself]
      let ψ : Vec 2 → ℝ := fun t => (ρ n).normed volume (x - t)
      have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := (hρd ⊤).comp (contDiff_const.sub contDiff_id)
      have hψ_sub : tsupport ψ ⊆ K := (EllipticPdes.tsupport_normed_sub_subset (ρ n) x).trans hx_sub
      have hψ_supp : HasCompactSupport ψ :=
        (isCompact_closedBall x (ρ n).rOut).of_isClosed_subset (isClosed_tsupport ψ)
          (EllipticPdes.tsupport_normed_sub_subset (ρ n) x)
      have hψ_d : ∀ t, (fderiv ℝ ψ t) (basisVec b) =
          -(fderiv ℝ ((ρ n).normed volume) (x - t)) (basisVec b) := by
        intro t
        have h : HasFDerivAt ψ
            ((fderiv ℝ ((ρ n).normed volume) (x - t)).comp (-ContinuousLinearMap.id ℝ (Vec 2))) t :=
          ((hρd 1).differentiable one_ne_zero (x - t)).hasFDerivAt.comp t
            ((hasFDerivAt_id t).const_sub x)
        rw [h.fderiv]
        simp
      have hR : (∫ t, (fderiv ℝ ((ρ n).normed volume) (x - t)) (basisVec b) * K.indicator ua t) =
          -∫ t, ua t * (fderiv ℝ ψ t) (basisVec b) := by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        have hs' : tsupport (fun t => (fderiv ℝ ψ t) (basisVec b)) ⊆ K :=
          (tsupport_fderiv_apply_subset ℝ (basisVec b)).trans hψ_sub
        have h := EllipticPdes.smul_indicator_eq_of_tsupport_subset hs' ua t
        simp only [smul_eq_mul] at h
        rw [hψ_d t] at h ⊢
        linarith
      have hL_eq : D b n x = ∫ t, da b t * ψ t := by
        dsimp [D]
        rw [convolution_def]
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        have hselfD := integral_sub_left_eq_self
          (fun t => (ρ n).normed volume t * K.indicator (da b) (x - t)) volume x
        simp only [sub_sub_cancel] at hselfD
        rw [← hselfD]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        have h := EllipticPdes.smul_indicator_eq_of_tsupport_subset hψ_sub (da b) t
        simp only [smul_eq_mul, ψ] at h ⊢
        linarith
      have hwk := u.hasWeakGradient a b ψ hψ_smooth hψ_supp (Set.subset_univ _)
      rw [setIntegral_univ, setIntegral_univ] at hwk
      rw [hR, hL_eq, hwk, neg_neg]
    have hae : ((fun x => (fderiv ℝ (w n) x) (basisVec b)) - da b) =ᵐ[volume.restrict (supercellOpen 2 L)]
        (D b n - K.indicator (da b)) := by
      filter_upwards [(ae_restrict_iff' (measurableSet_supercellOpen 2 L)).mpr
        (Filter.Eventually.of_forall fun x hx => hx)] with x hx
      have hxK : x ∈ K :=
        closedBall_cthickening_subset_periodicBox2D hL hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (mem_closedBall_self le_rfl)
      simp [hfd_cell x hx, Set.indicator_of_mem hxK]
    change eLpNorm ((fun x => (fderiv ℝ (w n) x) (basisVec b)) - da b) 4
        (volume.restrict (supercellOpen 2 L)) ≤
      eLpNorm (D b n - K.indicator (da b)) 4 volume
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

set_option maxHeartbeats 400000 in
/-- 2D mean-zero $L^4((0, L)^2)$ Poincaré inequality for periodic Sobolev correctors:
if $\int_{(0, L)^2} u_a(x)\,dx = 0$, then $\int_{(0, L)^2} (u_a(x))^4\,dx$ is uniformly bounded
by the $L^4((0, L)^2)$ norm of its weak gradient. -/
theorem SobolevPeriodicCorrector2D.integral_pow_four_le_of_integral_eq_zero
    {L : ℕ} (hL : 1 ≤ L) (u : SobolevPeriodicCorrector2D L) (a : Fin 2)
    (hmean : (∫ x in supercellOpen 2 L, u.toFun x a) = 0) :
    (∫ x in supercellOpen 2 L, (u.toFun x a) ^ 4) ≤
      72 + 8192 * (L : ℝ) ^ 4 +
        4096 * (L : ℝ) ^ 4 * ∫ x in supercellOpen 2 L,
          ((u.gradient x a 0) ^ 4 + (u.gradient x a 1) ^ 4) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  have hLnn : (0 : ℝ) ≤ (L : ℝ) := hLpos.le
  let Q := supercellOpen 2 (L : ℝ)
  let μ := volume.restrict Q
  have hvolQ_ne : volume Q ≠ ⊤ := finite_volume_supercell L
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hvolQ_ne
  have hvolQ_real : volume.real Q = (L : ℝ) ^ 2 := by
    rw [Measure.real, volume_toReal_supercellOpen 2 hLnn]
  obtain ⟨w, hw_smooth, hw_conv, hdw_conv⟩ := u.exists_smooth_approx hL a
  have h01 : (0 : ℝ≥0∞) < 1 := zero_lt_one
  have hev_u : ∀ᶠ n in atTop, eLpNorm (w n - fun x => u.toFun x a) 4 μ ≤ 1 :=
    (ENNReal.tendsto_nhds_zero.mp hw_conv 1 h01)
  have hev_d0 : ∀ᶠ n in atTop,
      eLpNorm ((fun x => (fderiv ℝ (w n) x) (basisVec 0)) - fun x => u.gradient x a 0) 4 μ ≤ 1 :=
    (ENNReal.tendsto_nhds_zero.mp (hdw_conv 0) 1 h01)
  have hev_d1 : ∀ᶠ n in atTop,
      eLpNorm ((fun x => (fderiv ℝ (w n) x) (basisVec 1)) - fun x => u.gradient x a 1) 4 μ ≤ 1 :=
    (ENNReal.tendsto_nhds_zero.mp (hdw_conv 1) 1 h01)
  obtain ⟨n, hn_u, hn_d0, hn_d1⟩ := (hev_u.and (hev_d0.and hev_d1)).exists
  have hQ_compact : IsCompact (Set.Icc (0 : Vec 2) (fun _ => (L : ℝ))) := isCompact_Icc
  have hQ_sub : Q ⊆ Set.Icc (0 : Vec 2) (fun _ => (L : ℝ)) :=
    fun x hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
  have hwn_lp4 : MemLp (w n) 4 μ := by
    obtain ⟨C, hC⟩ := (hQ_compact.image (hw_smooth n).continuous).isBounded.exists_norm_le
    exact MemLp.of_bound (hw_smooth n).continuous.aestronglyMeasurable.restrict C
      ((ae_restrict_iff' (measurableSet_supercellOpen 2 L)).mpr
        (Filter.Eventually.of_forall fun x hx => hC (w n x) ⟨x, hQ_sub hx, rfl⟩))
  have hdwn_lp4 : ∀ b : Fin 2, MemLp (fun x => (fderiv ℝ (w n) x) (basisVec b)) 4 μ := by
    intro b
    have hd_cont : Continuous (fun x => (fderiv ℝ (w n) x) (basisVec b)) :=
      ((hw_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨C, hC⟩ := (hQ_compact.image hd_cont).isBounded.exists_norm_le
    exact MemLp.of_bound hd_cont.aestronglyMeasurable.restrict C
      ((ae_restrict_iff' (measurableSet_supercellOpen 2 L)).mpr
        (Filter.Eventually.of_forall fun x hx =>
          hC ((fderiv ℝ (w n) x) (basisVec b)) ⟨x, hQ_sub hx, rfl⟩))
  have herr_u : (∫ x in Q, (w n x - u.toFun x a) ^ 4) ≤ 1 :=
    integral_pow_four_le_one_of_eLpNorm_le_one (hwn_lp4.sub (u.memLp a)) hn_u
  have herr_d0 : (∫ x in Q, ((fderiv ℝ (w n) x) (basisVec 0) - u.gradient x a 0) ^ 4) ≤ 1 :=
    integral_pow_four_le_one_of_eLpNorm_le_one ((hdwn_lp4 0).sub (u.gradient_memLp a 0)) hn_d0
  have herr_d1 : (∫ x in Q, ((fderiv ℝ (w n) x) (basisVec 1) - u.gradient x a 1) ^ 4) ≤ 1 :=
    integral_pow_four_le_one_of_eLpNorm_le_one ((hdwn_lp4 1).sub (u.gradient_memLp a 1)) hn_d1
  -- Bound the mean `avg := L⁻² ∫_Q w n` using `∫_Q u_a = 0`
  let avg : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∫ y in Q, w n y
  have havg_eq : avg = ((L : ℝ) ^ 2)⁻¹ * ∫ y in Q, (w n y - u.toFun y a) := by
    dsimp [avg]
    rw [integral_sub (hwn_lp4.integrable (by norm_num)) ((u.memLp a).integrable (by norm_num)),
      hmean, sub_zero]
  have havg4_le : (L : ℝ) ^ 2 * avg ^ 4 ≤ 1 := by
    have hdiff_lp4 : MemLp (fun y => w n y - u.toFun y a) 4 μ := hwn_lp4.sub (u.memLp a)
    have hdiff_lp2 : MemLp (fun y => w n y - u.toFun y a) 2 μ :=
      hdiff_lp4.mono_exponent (by norm_num)
    have hdiff_sq_lp2 : MemLp (fun y => (w n y - u.toFun y a) ^ 2) 2 μ := by
      have h4_int : Integrable (fun y => ((w n y - u.toFun y a) ^ 2) ^ 2) μ := by
        have h := hdiff_lp4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
        simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4),
          show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 from fun r => by ring] using h
      exact (memLp_two_iff_integrable_sq (hdiff_lp4.aestronglyMeasurable.pow 2)).mpr h4_int
    have hcs1 := EllipticPdes.Analysis.sq_setIntegral_le_measureReal_mul hvolQ_ne hdiff_lp2
    have hcs2 := EllipticPdes.Analysis.sq_setIntegral_le_measureReal_mul hvolQ_ne hdiff_sq_lp2
    rw [hvolQ_real] at hcs1 hcs2
    have hpow4_eq : (∫ y in Q, ((w n y - u.toFun y a) ^ 2) ^ 2) =
        ∫ y in Q, (w n y - u.toFun y a) ^ 4 :=
      setIntegral_congr_fun (measurableSet_supercellOpen 2 L) fun y _ => by ring
    rw [hpow4_eq] at hcs2
    have h1 : (∫ y in Q, (w n y - u.toFun y a)) ^ 4 ≤
        ((L : ℝ) ^ 2) ^ 3 * ∫ y in Q, (w n y - u.toFun y a) ^ 4 := by
      calc
        (∫ y in Q, (w n y - u.toFun y a)) ^ 4
          = ((∫ y in Q, (w n y - u.toFun y a)) ^ 2) ^ 2 := by ring
        _ ≤ ((L : ℝ) ^ 2 * ∫ y in Q, (w n y - u.toFun y a) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = ((L : ℝ) ^ 2) ^ 2 * (∫ y in Q, (w n y - u.toFun y a) ^ 2) ^ 2 := by ring
        _ ≤ ((L : ℝ) ^ 2) ^ 2 * ((L : ℝ) ^ 2 * ∫ y in Q, (w n y - u.toFun y a) ^ 4) :=
          mul_le_mul_of_nonneg_left hcs2 (by positivity)
        _ = ((L : ℝ) ^ 2) ^ 3 * ∫ y in Q, (w n y - u.toFun y a) ^ 4 := by ring
    rw [havg_eq, mul_pow]
    have hcancel : (L : ℝ) ^ 2 * ((((L : ℝ) ^ 2)⁻¹) ^ 4 * ((L : ℝ) ^ 2) ^ 3) = 1 := by
      have hL2_ne : (L : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hL2_ne]
    calc
      (L : ℝ) ^ 2 * ((((L : ℝ) ^ 2)⁻¹) ^ 4 * (∫ y in Q, (w n y - u.toFun y a)) ^ 4)
        ≤ (L : ℝ) ^ 2 * ((((L : ℝ) ^ 2)⁻¹) ^ 4 *
            (((L : ℝ) ^ 2) ^ 3 * ∫ y in Q, (w n y - u.toFun y a) ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = ((L : ℝ) ^ 2 * ((((L : ℝ) ^ 2)⁻¹) ^ 4 * ((L : ℝ) ^ 2) ^ 3)) *
            ∫ y in Q, (w n y - u.toFun y a) ^ 4 := by ring
      _ = ∫ y in Q, (w n y - u.toFun y a) ^ 4 := by rw [hcancel, one_mul]
      _ ≤ 1 := herr_u
  -- Combine with `smooth_poincare_pow_four_supercellOpen`
  have hpoinc := smooth_poincare_pow_four_supercellOpen hL (hw_smooth n)
  dsimp only at hpoinc
  have hint_pow4 : ∀ {f : Vec 2 → ℝ}, MemLp f 4 μ → Integrable (fun x => (f x) ^ 4) μ := by
    intro f hf
    have h := hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h
  have hu4_le :
      (∫ x in Q, (u.toFun x a) ^ 4) ≤
        8 * (∫ x in Q, (w n x - u.toFun x a) ^ 4) +
          64 * (∫ x in Q, (w n x - avg) ^ 4) +
          64 * ((L : ℝ) ^ 2 * avg ^ 4) := by
    have hpt : ∀ x, (u.toFun x a) ^ 4 ≤
        8 * (w n x - u.toFun x a) ^ 4 + 64 * (w n x - avg) ^ 4 + 64 * avg ^ 4 := by
      intro x
      have hdecomp : u.toFun x a = -(w n x - u.toFun x a) + ((w n x - avg) + avg) := by ring
      have h1 := add_pow_four_le_eight (-(w n x - u.toFun x a)) ((w n x - avg) + avg)
      have h2 := add_pow_four_le_eight (w n x - avg) avg
      rw [← hdecomp] at h1
      have hneg : (-(w n x - u.toFun x a)) ^ 4 = (w n x - u.toFun x a) ^ 4 := by ring
      linarith
    have hint1 : Integrable (fun x => 8 * (w n x - u.toFun x a) ^ 4) μ :=
      (hint_pow4 (hwn_lp4.sub (u.memLp a))).const_mul 8
    have hint2 : Integrable (fun x => 64 * (w n x - avg) ^ 4) μ :=
      (hint_pow4 (hwn_lp4.sub (memLp_const avg))).const_mul 64
    have hint3 : Integrable (fun _ : Vec 2 => 64 * avg ^ 4) μ := integrable_const _
    have hint12 : Integrable (fun x => 8 * (w n x - u.toFun x a) ^ 4 + 64 * (w n x - avg) ^ 4) μ :=
      hint1.add hint2
    have hmono : (∫ x in Q, (u.toFun x a) ^ 4) ≤
        ∫ x in Q, (8 * (w n x - u.toFun x a) ^ 4 + 64 * (w n x - avg) ^ 4 + 64 * avg ^ 4) :=
      integral_mono (hint_pow4 (u.memLp a)) (hint12.add hint3) hpt
    rw [integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, setIntegral_const, hvolQ_real, smul_eq_mul] at hmono
    linarith
  have hd_le : ∀ b : Fin 2,
      (∫ x in Q, ((fderiv ℝ (w n) x) (basisVec b)) ^ 4) ≤
        8 * (∫ x in Q, ((fderiv ℝ (w n) x) (basisVec b) - u.gradient x a b) ^ 4) +
          8 * (∫ x in Q, (u.gradient x a b) ^ 4) := by
    intro b
    have hpt : ∀ x, ((fderiv ℝ (w n) x) (basisVec b)) ^ 4 ≤
        8 * ((fderiv ℝ (w n) x) (basisVec b) - u.gradient x a b) ^ 4 +
          8 * (u.gradient x a b) ^ 4 := by
      intro x
      have hdecomp : (fderiv ℝ (w n) x) (basisVec b) =
          ((fderiv ℝ (w n) x) (basisVec b) - u.gradient x a b) + u.gradient x a b := by ring
      have h1 := add_pow_four_le_eight
        ((fderiv ℝ (w n) x) (basisVec b) - u.gradient x a b) (u.gradient x a b)
      rw [← hdecomp] at h1
      linarith
    have hint1 : Integrable (fun x =>
        8 * ((fderiv ℝ (w n) x) (basisVec b) - u.gradient x a b) ^ 4) μ :=
      (hint_pow4 ((hdwn_lp4 b).sub (u.gradient_memLp a b))).const_mul 8
    have hint2 : Integrable (fun x => 8 * (u.gradient x a b) ^ 4) μ :=
      (hint_pow4 (u.gradient_memLp a b)).const_mul 8
    have hmono : (∫ x in Q, ((fderiv ℝ (w n) x) (basisVec b)) ^ 4) ≤
        ∫ x in Q, (8 * ((fderiv ℝ (w n) x) (basisVec b) - u.gradient x a b) ^ 4 +
          8 * (u.gradient x a b) ^ 4) :=
      integral_mono (hint_pow4 (hdwn_lp4 b)) (hint1.add hint2) hpt
    rwa [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hmono
  have hd0_le := hd_le 0
  have hd1_le := hd_le 1
  rw [integral_add (hint_pow4 (hdwn_lp4 0)) (hint_pow4 (hdwn_lp4 1))] at hpoinc
  rw [integral_add (hint_pow4 (u.gradient_memLp a 0)) (hint_pow4 (u.gradient_memLp a 1))]
  have hL4_nn : 0 ≤ (L : ℝ) ^ 4 := by positivity
  nlinarith

/-- Mean-zero normalization of a periodic Sobolev corrector on $(0, L)^2$:
subtracts the cell average of `u.toFun` so that $\int_{(0, L)^2} \tilde{u}_a(x)\,dx = 0$
while keeping `u.gradient` unchanged. -/
noncomputable def SobolevPeriodicCorrector2D.normalizeZeroMean {L : ℕ}
    (u : SobolevPeriodicCorrector2D L) : SobolevPeriodicCorrector2D L :=
  u.subConst (fun a => ((L : ℝ) ^ 2)⁻¹ * ∫ y in supercellOpen 2 L, u.toFun y a)

@[simp] theorem SobolevPeriodicCorrector2D.normalizeZeroMean_gradient {L : ℕ}
    (u : SobolevPeriodicCorrector2D L) :
    u.normalizeZeroMean.gradient = u.gradient := rfl

theorem SobolevPeriodicCorrector2D.integral_normalizeZeroMean_eq_zero {L : ℕ} (hL : 1 ≤ L)
    (u : SobolevPeriodicCorrector2D L) (a : Fin 2) :
    (∫ x in supercellOpen 2 L, u.normalizeZeroMean.toFun x a) = 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  let Q := supercellOpen 2 (L : ℝ)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  change (∫ x in Q, (u.toFun x a - ((L : ℝ) ^ 2)⁻¹ * ∫ y in Q, u.toFun y a)) = 0
  rw [integral_sub ((u.memLp a).integrable (by norm_num)) (integrable_const _),
    setIntegral_const, Measure.real, volume_toReal_supercellOpen 2 hLpos.le, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity : (L : ℝ) ^ 2 ≠ 0), sub_self]

/-! ## Maps to the general and registry corrector types -/

section Bridge

open GClosure.Homogenization

/-- A two-dimensional Sobolev corrector as a general periodic corrector (`p = 4`). -/
noncomputable def SobolevPeriodicCorrector2D.toVariational {L : ℕ} (hL : 1 ≤ L)
    (φ : SobolevPeriodicCorrector2D L) : Variational.PeriodicCorrector 2 2 4 L :=
  Variational.PeriodicCorrector.ofCellMemLp hL φ.toFun φ.gradient φ.periodic_toFun
    φ.periodic_gradient φ.memLp (fun a i => φ.gradient_memLp a i) φ.hasWeakGradient

@[simp] theorem SobolevPeriodicCorrector2D.toVariational_gradient {L : ℕ} (hL : 1 ≤ L)
    (φ : SobolevPeriodicCorrector2D L) : (φ.toVariational hL).gradient = φ.gradient := rfl

/-- A general periodic corrector (`p = 4`, `n = m = 2`) as a two-dimensional one. -/
noncomputable def SobolevPeriodicCorrector2D.ofVariational {L : ℕ} (hL : 1 ≤ L)
    (φ : Variational.PeriodicCorrector 2 2 4 L) : SobolevPeriodicCorrector2D L :=
  SobolevPeriodicCorrector2D.ofPeriodicL4 hL φ.value φ.gradient φ.periodic_value
    φ.periodic_gradient (fun a => φ.value_memLp_cube a) (fun a b => φ.gradient_memLp_cube a b)
    φ.hasWeakGradient

@[simp] theorem SobolevPeriodicCorrector2D.ofVariational_gradient {L : ℕ} (hL : 1 ≤ L)
    (φ : Variational.PeriodicCorrector 2 2 4 L) :
    (SobolevPeriodicCorrector2D.ofVariational hL φ).gradient = φ.gradient := rfl

/-- A two-dimensional corrector as a registry corrector. -/
noncomputable def SobolevPeriodicCorrector2D.toRegistry {L : ℕ} (hL : 1 ≤ L)
    (φ : SobolevPeriodicCorrector2D L) : Registry.PeriodicSobolevCorrector 2 2 4 L :=
  Registry.PeriodicSobolevCorrector.ofVariational (φ.toVariational hL)

@[simp] theorem SobolevPeriodicCorrector2D.toRegistry_gradient {L : ℕ} (hL : 1 ≤ L)
    (φ : SobolevPeriodicCorrector2D L) : (φ.toRegistry hL).val.2 = φ.gradient := rfl

/-- A registry corrector as a two-dimensional corrector. -/
noncomputable def SobolevPeriodicCorrector2D.ofRegistry {L : ℕ} (hL : 1 ≤ L)
    (φ : Registry.PeriodicSobolevCorrector 2 2 4 L) : SobolevPeriodicCorrector2D L :=
  SobolevPeriodicCorrector2D.ofVariational hL φ.toVariational

@[simp] theorem SobolevPeriodicCorrector2D.ofRegistry_gradient {L : ℕ} (hL : 1 ≤ L)
    (φ : Registry.PeriodicSobolevCorrector 2 2 4 L) :
    (SobolevPeriodicCorrector2D.ofRegistry hL φ).gradient = φ.val.2 := rfl

end Bridge

end GClosure.Foundations
