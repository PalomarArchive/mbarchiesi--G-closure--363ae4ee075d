module

public import GClosure.LocalClosure.GammaBasics
public import GClosure.LocalClosure.DomainIndependence
public import GClosure.Homogenization.InteriorStrongConvergence
public import GClosure.Analysis.Compactness.EllipticPdes.Analysis.SmoothCutoff

@[expose] public section

/-!
# Uniform bounds for recovery sequences on boxes

Contraction toward the center of the box bounds the full value norm by an interior value norm
and the gradient norm. Interior strong convergence and energy coercivity then give an eventual
bound depending only on the norm of the limit and the energy bound.
-/

open MeasureTheory Set Filter Topology Metric GClosure.Foundations GClosure.Homogenization
open GClosure.Homogenization.Variational
  (abs_sub_le_ray_integral_of_contDiff gradAbsSum gradAbsSum_nonneg continuous_gradAbsSum
    lintegral_mul_rpow_le hasWeakGradientOn_univ_mul_of_tsupport_subset
    fderiv_normed_convolution_apply_of_hasWeakGradient eLpNorm_normed_convolution_le)
open scoped ENNReal NNReal Pointwise Convolution

namespace GClosure.Registry

variable {n : ℕ} {p : ℝ≥0∞}

private def contract (c : Vec n) (r : ℝ) : Vec n → Vec n :=
  affMap r ((1 - r) • c)

private theorem mem_openBox_contract {a b c x : Vec n} {r : ℝ}
    (hc : c ∈ openBox a b) (hx : x ∈ openBox a b) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    contract c r x ∈ openBox a b := by
  intro i
  change a i < r * x i + (1 - r) * c i ∧ r * x i + (1 - r) * c i < b i
  rcases eq_or_lt_of_le hr with rfl | hr0
  · simpa using hc i
  have hl := mul_lt_mul_of_pos_left (hx i).1 hr0
  have hu := mul_lt_mul_of_pos_left (hx i).2 hr0
  have hl' := mul_le_mul_of_nonneg_left (hc i).1.le (sub_nonneg.mpr hr')
  have hu' := mul_le_mul_of_nonneg_left (hc i).2.le (sub_nonneg.mpr hr')
  constructor <;> linarith

private noncomputable def contractionFactor (n : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 / 2 : ℝ) ^ n)⁻¹) ^ (1 / p.toReal)

private theorem contractionFactor_ne_top (n : ℕ) (p : ℝ≥0∞) :
    contractionFactor n p ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

private theorem lintegral_contract_le {c : Vec n} {A S : Set (Vec n)} {r : ℝ}
    (hr : (1 / 2 : ℝ) ≤ r) (hAS : contract c r '' A ⊆ S) (F : Vec n → ℝ≥0∞) :
    ∫⁻ x in A, F (contract c r x) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n)⁻¹) * ∫⁻ x in S, F x := by
  rw [contract, lintegral_comp_affMap (by linarith : 0 < r)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (pow_le_pow_left₀
    (by norm_num) hr n))) (lintegral_mono_set hAS)

private theorem smooth_contraction_error (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {a b c : Vec n} (hc : c ∈ openBox a b) {R : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ openBox a b, contract c (1 / 2) x - x ∈ ball (0 : Vec n) R)
    {f : Vec n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    eLpNorm (fun x => f (contract c (1 / 2) x) - f x) p (volume.restrict (openBox a b)) ≤
      ENNReal.ofReal R * contractionFactor n p *
        ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ f x (basisVec i)) p
          (volume.restrict (openBox a b)) := by
  let A := openBox a b
  let q := gradAbsSum f
  let P := p.toReal
  let D := fun (x : Vec n) (t : ℝ) => x + t • (contract c (1 / 2) x - x)
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hP : 0 < P := ENNReal.toReal_pos hp0 hpt
  have hP1 : 1 ≤ P := by simpa [P] using ENNReal.toReal_mono hpt hp
  have hD (x : Vec n) (t : ℝ) : D x t = contract c (1 - t / 2) x := by
    ext i
    change x i + t * ((1 / 2 : ℝ) * x i + (1 - 1 / 2) * c i - x i) =
      (1 - t / 2) * x i + (1 - (1 - t / 2)) * c i
    ring
  have hq := continuous_gradAbsSum hf
  have hK : Continuous (fun z : Vec n × ℝ => ‖q (D z.1 z.2)‖ₑ) :=
    continuous_enorm.comp (hq.comp (by dsimp [D, contract, affMap]; fun_prop))
  have hF : Continuous (fun x => f (contract c (1 / 2) x) - f x) := by
    have := hf.continuous
    dsimp [contract, affMap]
    fun_prop
  have hmass : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ) = 1 := by simp [μ, Real.volume_Ioc]
  have hptwise (x : Vec n) (hx : x ∈ A) :
      ‖f (contract c (1 / 2) x) - f x‖ₑ ^ P ≤
        ENNReal.ofReal R ^ P * ∫⁻ t, ‖q (D x t)‖ₑ ^ P ∂μ := by
    have h := abs_sub_le_ray_integral_of_contDiff hf x hR (hbound x hx)
    have heq : x + (contract c (1 / 2) x - x) = contract c (1 / 2) x := by abel
    rw [heq] at h
    change |f (contract c (1 / 2) x) - f x| ≤ R * ∫ t, q (D x t) ∂μ at h
    have h₁ : ‖f (contract c (1 / 2) x) - f x‖ₑ ≤
        ENNReal.ofReal R * ∫⁻ t, ‖q (D x t)‖ₑ ∂μ := by
      rw [Real.enorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal h).trans ?_
      have hnonneg : 0 ≤ ∫ t, q (D x t) ∂μ :=
        integral_nonneg fun t => gradAbsSum_nonneg f (D x t)
      rw [ENNReal.ofReal_mul hR.le, ← Real.enorm_of_nonneg hnonneg]
      exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
    have hJ := lintegral_mul_rpow_le hP1 (w := fun _ => 1) (F := fun t => ‖q (D x t)‖ₑ)
      aemeasurable_const ((hK.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable)
      hmass
    refine (ENNReal.rpow_le_rpow h₁ hP.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le]
    exact mul_le_mul_right (by simpa only [one_mul] using hJ) _
  have hI : (∫⁻ x in A, ‖f (contract c (1 / 2) x) - f x‖ₑ ^ P) ≤
      ENNReal.ofReal R ^ P * ENNReal.ofReal (((1 / 2 : ℝ) ^ n)⁻¹) *
        ∫⁻ x in A, ‖q x‖ₑ ^ P := by
    have hmeas : AEMeasurable (Function.uncurry fun x t => ‖q (D x t)‖ₑ ^ P)
        ((volume.restrict A).prod μ) :=
      (ENNReal.continuous_rpow_const.comp hK).measurable.aemeasurable
    calc
      _ ≤ ∫⁻ x in A, ENNReal.ofReal R ^ P * ∫⁻ t, ‖q (D x t)‖ₑ ^ P ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem (measurableSet_openBox a b)).mono hptwise)
      _ = ENNReal.ofReal R ^ P * ∫⁻ t, (∫⁻ x in A, ‖q (D x t)‖ₑ ^ P) ∂μ := by
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hP.le ENNReal.ofReal_ne_top),
          lintegral_lintegral_swap hmeas]
      _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_right ?_ _
        calc
          _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (((1 / 2 : ℝ) ^ n)⁻¹) * (∫⁻ x in A, ‖q x‖ₑ ^ P) ∂μ := by
            refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
            simp_rw [hD]
            have hlo : (1 / 2 : ℝ) ≤ 1 - t / 2 := by linarith [ht.2]
            have hhi : 1 - t / 2 ≤ 1 := by linarith [ht.1]
            refine lintegral_contract_le (c := c) (A := A) (S := A) hlo ?_ (fun x => ‖q x‖ₑ ^ P)
            rintro _ ⟨x, hx, rfl⟩
            exact mem_openBox_contract hc hx ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hlo) hhi
          _ = _ := by simp [μ, Real.volume_Ioc]
  have hgrad : eLpNorm q p (volume.restrict A) ≤
      ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ f x (basisVec i)) p (volume.restrict A) := by
    have heq : q = ∑ i : Fin n, fun x => ‖fderiv ℝ f x (basisVec i)‖ := by
      ext x
      simp only [q, gradAbsSum, Finset.sum_apply, basisVec, Real.norm_eq_abs]
    rw [heq]
    refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => (eLpNorm_norm _ ?_).le)
    exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  refine le_trans ?_ (mul_le_mul_right hgrad _)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hq.aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow hI (one_div_nonneg.mpr hP.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hP.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hP.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP.ne', ENNReal.rpow_one]
  rfl

private theorem eLpNorm_contraction_le (hpt : p ≠ ⊤)
    {c : Vec n} {A S : Set (Vec n)} (hAS : contract c (1 / 2) '' A ⊆ S)
    {f : Vec n → ℝ} (hf : AEStronglyMeasurable f (volume.restrict S)) :
    eLpNorm (fun x => f (contract c (1 / 2) x)) p (volume.restrict A) ≤
      contractionFactor n p * eLpNorm f p (volume.restrict S) := by
  have hr : 0 < (1 / 2 : ℝ) := by norm_num
  have hmap := map_affMap_volume_restrict hr ((1 - (1 / 2 : ℝ)) • c) A
  have hfi := hf.mono_measure (Measure.restrict_mono_set volume hAS)
  have he := eLpNorm_comp_of_map_eq_smul (p := p) (g := f)
    (measurable_affMap (1 / 2) ((1 - (1 / 2 : ℝ)) • c)).aemeasurable hpt hmap hfi
  calc
    _ = ENNReal.ofReal (((1 / 2 : ℝ) ^ n)⁻¹) ^ (1 / p).toReal *
        eLpNorm f p (volume.restrict (contract c (1 / 2) '' A)) := he
    _ ≤ _ := by
      rw [contractionFactor, ENNReal.toReal_div, ENNReal.toReal_one]
      exact mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hAS)) _

private theorem smooth_value_bound (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {a b c : Vec n} (hc : c ∈ openBox a b) {V : Set (Vec n)}
    (hV : contract c (1 / 2) '' openBox a b ⊆ V) {R : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ openBox a b, contract c (1 / 2) x - x ∈ ball (0 : Vec n) R)
    {f : Vec n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    eLpNorm f p (volume.restrict (openBox a b)) ≤
      contractionFactor n p * (eLpNorm f p (volume.restrict V) +
        ENNReal.ofReal R * ∑ i : Fin n,
          eLpNorm (fun x => fderiv ℝ f x (basisVec i)) p (volume.restrict (openBox a b))) := by
  let g : Vec n → ℝ := fun x => f (contract c (1 / 2) x)
  calc
    eLpNorm f p (volume.restrict (openBox a b))
        ≤ eLpNorm g p (volume.restrict (openBox a b)) +
          eLpNorm (g - f) p (volume.restrict (openBox a b)) := by
      have h := eLpNorm_sub_le (f := g) (g := g - f) (μ := volume.restrict (openBox a b)) hp
      rwa [sub_sub_cancel] at h
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc]
      refine add_le_add (eLpNorm_contraction_le hpt hV hf.continuous.aestronglyMeasurable) ?_
      have heq : g - f = fun x => f (contract c (1 / 2) x) - f x := rfl
      rw [heq, mul_comm (contractionFactor n p) (ENNReal.ofReal R)]
      exact smooth_contraction_error hp hpt hc hR hbound hf

private theorem tendsto_eLpNorm_of_sub {μ : Measure (Vec n)} [Fact (1 ≤ p)]
    {f : ℕ → Vec n → ℝ} {g : Vec n → ℝ} (hf : ∀ j, MemLp (f j) p μ) (hg : MemLp g p μ)
    (hfg : Tendsto (fun j => eLpNorm (f j - g) p μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) p μ) atTop (𝓝 (eLpNorm g p μ)) := by
  have h := ENNReal.tendsto_ofReal
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 hfg).norm
  have h₁ : ∀ j, ENNReal.ofReal ‖(hf j).toLp (f j)‖ = eLpNorm (f j) p μ := by
    intro j
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hf j).eLpNorm_ne_top]
  have h₂ : ENNReal.ofReal ‖hg.toLp g‖ = eLpNorm g p μ := by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
  simpa only [h₁, h₂] using h

private theorem exists_box_smooth_approximation [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {U A K : Set (Vec n)} (hU : IsOpen U) (hA : IsOpen A) (hK : IsCompact K)
    (hAK : A ⊆ K) (hKU : K ⊆ U) (v : W1pFunction U p) :
    ∃ f : ℕ → Vec n → ℝ, (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) ∧
      (∀ S ⊆ A, Tendsto (fun j => eLpNorm (f j) p (volume.restrict S)) atTop
        (𝓝 (eLpNorm v.toFun p (volume.restrict S)))) ∧
      ∀ i : Fin n, Tendsto
        (fun j => eLpNorm (fun x => fderiv ℝ (f j) x (basisVec i)) p (volume.restrict A)) atTop
        (𝓝 (eLpNorm (fun x => v.grad x i) p (volume.restrict A))) := by
  have hp : 1 ≤ p := Fact.out
  obtain ⟨χ, hχ, hχc, hχU, hχ₁, -⟩ :=
    EllipticPdes.exists_contDiff_one_on_compact hK hU hKU
  let w := v.mulContDiffHasCompactSupport hp hχ hχc
  have hw : HasWeakGradientOn univ w.toFun w.grad :=
    hasWeakGradientOn_univ_mul_of_tsupport_subset hp v hχ hχc hχU
  have hzero (x : Vec n) (hx : x ∉ U) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχU h))
  have hzero' (x : Vec n) (hx : x ∉ U) : fderiv ℝ χ x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hx (hχU h))
  have hg : MemLp w.toFun p volume := by
    have heq : U.indicator w.toFun = w.toFun := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx, w, hzero]
    exact heq ▸ (memLp_indicator_iff_restrict hU.measurableSet).2 w.memLp
  have hG (i : Fin n) : MemLp (fun x => w.grad x i) p volume := by
    have heq : U.indicator (fun x => w.grad x i) = fun x => w.grad x i := by
      funext x
      by_cases hx : x ∈ U <;> simp [hx, w, hzero, hzero']
    exact heq ▸ (memLp_indicator_iff_restrict hU.measurableSet).2 (w.gradMemLp i)
  let ρ := fun j : ℕ => EllipticPdes.mollifier (E := Vec n) one_pos j
  have hρ : Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0) :=
    EllipticPdes.tendsto_rOut_mollifier one_pos
  let mollify (g : Vec n → ℝ) (j : ℕ) :=
    (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hM {g : Vec n → ℝ} (hg : MemLp g p volume) (S : Set (Vec n)) :
      Tendsto (fun j => eLpNorm (mollify g j) p (volume.restrict S)) atTop
        (𝓝 (eLpNorm g p (volume.restrict S))) := by
    refine tendsto_eLpNorm_of_sub (fun j => ?_) (hg.restrict S) ?_
    · refine MemLp.restrict (s := S) ?_
      exact lt_of_le_of_lt (eLpNorm_normed_convolution_le hp hpt (ρ j) hg.aestronglyMeasurable)
        hg.eLpNorm_lt_top
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (EllipticPdes.Embedding.tendsto_eLpNorm_normed_convolution_sub hp hpt hg hρ)
        (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)
  have hχA (x : Vec n) (hx : x ∈ A) : χ x = 1 := hχ₁ x (hAK hx)
  have hdχA (x : Vec n) (hx : x ∈ A) : fderiv ℝ χ x = 0 := by
    have he : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (hA.eventually_mem hx).mono hχA
    simpa using he.fderiv_eq (𝕜 := ℝ)
  refine ⟨mollify w.toFun, fun j => EllipticPdes.contDiff_normed_convolution (ρ j)
    (hg.locallyIntegrable hp), ?_, ?_⟩
  · intro S hS
    have heq : w.toFun =ᵐ[volume.restrict S] v.toFun := by
      exact ae_restrict_of_ae_restrict_of_subset hS
        ((ae_restrict_mem hA.measurableSet).mono fun x hx => by simp [w, hχA x hx])
    simpa only [eLpNorm_congr_ae heq] using hM hg S
  · intro i
    have heq (j : ℕ) :
        (fun x => fderiv ℝ (mollify w.toFun j) x (basisVec i)) =
          mollify (fun x => w.grad x i) j := funext fun x =>
      fderiv_normed_convolution_apply_of_hasWeakGradient (hg.locallyIntegrable hp) hw (ρ j) x i
    have hae : (fun x => w.grad x i) =ᵐ[volume.restrict A] fun x => v.grad x i :=
      (ae_restrict_mem hA.measurableSet).mono fun x hx => by simp [w, hχA x hx, hdχA x hx]
    simpa only [heq, eLpNorm_congr_ae hae] using hM (hG i) A

private theorem value_bound_inside_box [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {U : Set (Vec n)} (hU : IsOpen U) {a b c : Vec n} (hc : c ∈ openBox a b)
    {K V : Set (Vec n)} (hK : IsCompact K) (hAK : openBox a b ⊆ K) (hKU : K ⊆ U)
    (hV : contract c (1 / 2) '' openBox a b ⊆ V) (hVA : V ⊆ openBox a b)
    {R : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ openBox a b, contract c (1 / 2) x - x ∈ ball (0 : Vec n) R)
    (v : W1pFunction U p) :
    eLpNorm v.toFun p (volume.restrict (openBox a b)) ≤
      contractionFactor n p * (eLpNorm v.toFun p (volume.restrict V) +
        ENNReal.ofReal R * ∑ i : Fin n,
          eLpNorm (fun x => v.grad x i) p (volume.restrict (openBox a b))) := by
  obtain ⟨f, hf, hv, hg⟩ :=
    exists_box_smooth_approximation hpt hU (isOpen_openBox a b) hK hAK hKU v
  exact le_of_tendsto_of_tendsto (hv _ Set.Subset.rfl)
    (ENNReal.Tendsto.const_mul ((hv V hVA).add (ENNReal.Tendsto.const_mul
      (tendsto_finsetSum Finset.univ fun i _ => hg i) (Or.inr ENNReal.ofReal_ne_top)))
      (Or.inr (contractionFactor_ne_top n p)))
    (Eventually.of_forall fun j => smooth_value_bound Fact.out hpt hc hV hR hbound (hf j))

/-- The value norm on a box is controlled by the interior value norm and the full gradient norm. -/
theorem exists_box_value_bound {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) {U : Set (Vec n)} (hU : IsOpenBox U) :
    ∃ V K : Set (Vec n), ∃ A L : ℝ≥0∞,
      IsOpen V ∧ IsCompact K ∧ V ⊆ K ∧ K ⊆ U ∧ A ≠ ⊤ ∧ L ≠ ⊤ ∧
      ∀ v : W1pFunction U p,
        eLpNorm v.toFun p (volume.restrict U) ≤ A * (eLpNorm v.toFun p (volume.restrict V) +
          L * ∑ i : Fin n, eLpNorm (fun x => v.grad x i) p (volume.restrict U)) := by
  obtain ⟨a, b, hab, rfl⟩ := hU
  let U := openBox a b
  let c : Vec n := fun i => (a i + b i) / 2
  have hc : c ∈ U := by
    intro i
    change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i
    constructor <;> linarith [hab i]
  obtain ⟨R, hR⟩ := (isBounded_openBox a b).subset_ball c
  have hR₀ : 0 < R := by simpa using hR hc
  have hdisplacement (x : Vec n) (hx : x ∈ U) :
      contract c (1 / 2) x - x ∈ ball (0 : Vec n) R := by
    have he : contract c (1 / 2) x - x = (1 / 2 : ℝ) • (c - x) := by
      ext i
      change (1 / 2 : ℝ) * x i + (1 - 1 / 2) * c i - x i = 1 / 2 * (c i - x i)
      ring
    rw [he, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hxR : ‖c - x‖ < R := by
      rw [← dist_eq_norm, dist_comm]
      exact hR hx
    linarith
  let δ (j : ℕ) : ℝ := (1 / 4) * (1 / ((j : ℝ) + 1))
  let lo (j : ℕ) : Vec n := fun i => a i + δ j * (b i - a i)
  let hi (j : ℕ) : Vec n := fun i => b i - δ j * (b i - a i)
  let S (j : ℕ) := openBox (lo j) (hi j)
  let K (j : ℕ) := Icc (lo j) (hi j)
  have hδ₀ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδmono : Antitone δ := by
    intro j k hjk
    dsimp [δ]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hjk 1)) (by norm_num)
  have hδle (j : ℕ) : δ j ≤ 1 / 4 := (hδmono (Nat.zero_le j)).trans (by norm_num [δ])
  have hSK (j : ℕ) : S j ⊆ K j := fun x hx =>
    ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
  have hKU (j : ℕ) : K j ⊆ U := by
    intro x hx i
    have hl := hx.1 i
    have hu := hx.2 i
    have hpos := mul_pos (hδ₀ j) (sub_pos.mpr (hab i))
    have ha : a i < lo j i := by dsimp [lo]; linarith
    have hb : hi j i < b i := by dsimp [hi]; linarith
    exact ⟨ha.trans_le hl, hu.trans_lt hb⟩
  have hcS (j : ℕ) : c ∈ S j := by
    intro i
    have h := mul_le_mul_of_nonneg_right (hδle j) (sub_nonneg.mpr (hab i).le)
    change a i + δ j * (b i - a i) < (a i + b i) / 2 ∧
      (a i + b i) / 2 < b i - δ j * (b i - a i)
    constructor <;> linarith [hab i]
  have hSmono : Monotone S := by
    intro j k hjk x hx i
    have h := mul_le_mul_of_nonneg_right (hδmono hjk) (sub_nonneg.mpr (hab i).le)
    exact ⟨(add_le_add_right h _).trans_lt (hx i).1, (hx i).2.trans_le (sub_le_sub_left h _)⟩
  have hhalf : contract c (1 / 2) '' U ⊆ S 0 := by
    rintro _ ⟨x, hx, rfl⟩ i
    have hxi := hx i
    change a i + δ 0 * (b i - a i) < 1 / 2 * x i + (1 - 1 / 2) * ((a i + b i) / 2) ∧
      1 / 2 * x i + (1 - 1 / 2) * ((a i + b i) / 2) < b i - δ 0 * (b i - a i)
    have hδ : δ 0 = 1 / 4 := by norm_num [δ]
    rw [hδ]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hUnion : (⋃ j, S j) = U := by
    refine le_antisymm (iUnion_subset fun j => (hSK j).trans (hKU j)) ?_
    intro x hx
    have hδlim : Tendsto δ atTop (𝓝 0) := by
      simpa only [δ, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4 : ℝ)
    have hev : ∀ᶠ j in atTop, ∀ i, lo j i < x i ∧ x i < hi j i := by
      refine Filter.eventually_all.2 fun i => ?_
      have hLo : Tendsto (fun j => lo j i) atTop (𝓝 (a i)) := by
        simpa only [lo, zero_mul, add_zero] using tendsto_const_nhds.add (hδlim.mul_const (b i - a i))
      have hHi : Tendsto (fun j => hi j i) atTop (𝓝 (b i)) := by
        simpa only [hi, zero_mul, sub_zero] using tendsto_const_nhds.sub (hδlim.mul_const (b i - a i))
      exact (hLo.eventually (gt_mem_nhds (hx i).1)).and (hHi.eventually (lt_mem_nhds (hx i).2))
    obtain ⟨j, hj⟩ := hev.exists
    exact mem_iUnion.2 ⟨j, hj⟩
  refine ⟨S 0, K 0, contractionFactor n p, ENNReal.ofReal R, isOpen_openBox _ _,
    isCompact_Icc, hSK 0, hKU 0, contractionFactor_ne_top n p, ENNReal.ofReal_ne_top, ?_⟩
  intro v
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hSbound (j : ℕ) := value_bound_inside_box hpt (isOpen_openBox a b) (hcS j)
    (K := K j) (V := S 0) isCompact_Icc (hSK j) (hKU j)
    ((Set.image_mono ((hSK j).trans (hKU j))).trans hhalf) (hSmono (Nat.zero_le j))
    hR₀ (fun x hx => hdisplacement x (hKU j (hSK j hx))) v
  let M := contractionFactor n p * (eLpNorm v.toFun p (volume.restrict (S 0)) +
    ENNReal.ofReal R * ∑ i : Fin n, eLpNorm (fun x => v.grad x i) p (volume.restrict U))
  have hSbound' (j : ℕ) : eLpNorm v.toFun p (volume.restrict (S j)) ≤ M := by
    refine (hSbound j).trans (mul_le_mul_right
      (add_le_add (le_refl _) (mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _)) _)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume ((hSK j).trans (hKU j)))
  change eLpNorm v.toFun p (volume.restrict U) ≤ M
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt v.memLp.aestronglyMeasurable]
  apply (ENNReal.rpow_le_rpow_iff hpR).mp
  rw [one_div, ENNReal.rpow_inv_rpow hpR.ne']
  change (∫⁻ x in U, ‖v.toFun x‖ₑ ^ p.toReal) ≤ M ^ p.toReal
  rw [← hUnion, setLIntegral_iUnion_of_directed _ hSmono.directed_le]
  refine iSup_le fun j => ?_
  have hr := ENNReal.rpow_le_rpow (hSbound' j) hpR.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt
    (v.memLp.mono_measure (Measure.restrict_mono_set volume
      ((hSK j).trans (hKU j)))).aestronglyMeasurable,
    one_div, ENNReal.rpow_inv_rpow hpR.ne'] at hr
  exact hr

end GClosure.Registry
