module

public import GClosure.Homogenization.TorusLipschitzTruncation
public import GClosure.Homogenization.UniformComparison
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open GClosure.Foundations GClosure.Compactness
open scoped ENNReal NNReal Topology symmDiff Function

namespace GClosure.Homogenization.Variational

/-! ## 1. Weak $L^2$ Convergence of Bounded Sequences Implies Weak $L^p$ Convergence -/

/-- Characterization of convergence in `WeakSpace ℝ E`: a sequence converges in the weak
topology if and only if every continuous linear functional $\ell \in \mathrm{StrongDual}\,\mathbb{R}\,E$
converges along the sequence. -/
lemma tendsto_toWeakSpace_iff {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {l : Filter ι} {f : ι → E} {x : E} :
    Tendsto (fun i => toWeakSpace ℝ E (f i)) l (𝓝 (toWeakSpace ℝ E x)) ↔
      ∀ ℓ : StrongDual ℝ E, Tendsto (fun i => ℓ (f i)) l (𝓝 (ℓ x)) := by
  let B := (topDualPairing ℝ E).flip
  have hind : IsInducing (fun (x : WeakBilin B) (y : StrongDual ℝ E) => B x y) := ⟨rfl⟩
  exact (hind.tendsto_nhds_iff (f := fun i => (toWeakSpace ℝ E (f i) : WeakBilin B))
    (y := (toWeakSpace ℝ E x : WeakBilin B))).trans tendsto_pi_nhds

/-- Finite disjoint union identity for `indicatorConstLp`. -/
lemma sum_indicatorConstLp_eq_biUnion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} {f : ℕ → Set α} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) (c : ℝ) (s : Finset ℕ) :
    (∑ i ∈ s, indicatorConstLp p (hf i) (measure_ne_top μ (f i)) c) =
      indicatorConstLp p (s.measurableSet_biUnion fun i _ => hf i)
        (measure_ne_top μ (⋃ i ∈ s, f i)) c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hdisj : Disjoint (f a) (⋃ i ∈ s, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi => hd (by rintro rfl; exact ha hi)
    have h_ind := indicatorConstLp_disjoint_union (μ := μ) (p := p) (hf a)
      (s.measurableSet_biUnion fun i _ => hf i)
      (measure_ne_top μ (f a)) (measure_ne_top μ (⋃ i ∈ s, f i)) hdisj c
    rw [Finset.sum_insert ha, ih, ← h_ind]
    congr 1
    exact (Finset.set_biUnion_insert a s f).symm

/-- Set function assigning to each measurable set $E$ its evaluation $\ell(\mathbf{1}_E)$ under
$\ell \in (L^p(\mu))^*$, and $0$ to non-measurable sets. -/
noncomputable def lpDualSetFun {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (ℓ : StrongDual ℝ (Lp ℝ p μ)) (E : Set α) : ℝ := by
  classical
  exact if hE : MeasurableSet E then
    ℓ (indicatorConstLp p hE (measure_ne_top μ E) (1 : ℝ))
  else 0

lemma lpDualSetFun_of_measurable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (ℓ : StrongDual ℝ (Lp ℝ p μ))
    {E : Set α} (hE : MeasurableSet E) :
    lpDualSetFun μ ℓ E = ℓ (indicatorConstLp p hE (measure_ne_top μ E) (1 : ℝ)) := by
  classical
  unfold lpDualSetFun
  exact dite_eq_left_of_eq_true (eq_true hE)

lemma lpDualSetFun_of_not_measurable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (ℓ : StrongDual ℝ (Lp ℝ p μ))
    {E : Set α} (hE : ¬MeasurableSet E) :
    lpDualSetFun μ ℓ E = 0 := by
  classical
  unfold lpDualSetFun
  exact dite_eq_right_of_eq_false (eq_false hE)

/-- Auxiliary definition: for any finite measure $\mu$, $1 \le p < \infty$, and continuous linear
functional $\ell \in \mathrm{StrongDual}\,\mathbb{R}\,(\mathrm{Lp}\,\mathbb{R}\,p\,\mu)$, the set
function $E \mapsto \ell(\mathrm{indicatorConstLp}\,p\,hE\,(\mathrm{measure\_ne\_top}\,\mu\,E)\,1)$
defines a $\sigma$-additive `SignedMeasure` on $\alpha$. -/
noncomputable def signedMeasureOfLpDual {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (ℓ : StrongDual ℝ (Lp ℝ p μ)) : SignedMeasure α where
  measureOf' := lpDualSetFun μ ℓ
  empty' := by
    rw [lpDualSetFun_of_measurable μ ℓ MeasurableSet.empty]
    have h0 : indicatorConstLp p MeasurableSet.empty (measure_ne_top μ ∅) (1 : ℝ) = 0 :=
      indicatorConstLp_empty
    rw [h0, map_zero]
  not_measurable' _ hE := lpDualSetFun_of_not_measurable μ ℓ hE
  m_iUnion' f hf hd := by
    let U : Set α := ⋃ i, f i
    have hU : MeasurableSet U := MeasurableSet.iUnion hf
    let Us : Finset ℕ → Set α := fun s => ⋃ i ∈ s, f i
    have hUs : ∀ s, MeasurableSet (Us s) := fun s => s.measurableSet_biUnion fun i _ => hf i
    have h_symm : Tendsto (fun s : Finset ℕ => μ (Us s ∆ U)) atTop (𝓝 0) := by
      have hsub : ∀ s : Finset ℕ, Us s ⊆ U := fun s x hx => by
        rcases mem_iUnion₂.mp hx with ⟨i, _, hxi⟩
        exact mem_iUnion.mpr ⟨i, hxi⟩
      have hsymm_eq : ∀ s : Finset ℕ, μ (Us s ∆ U) = μ U - ∑ i ∈ s, μ (f i) := by
        intro s
        have hsd : Us s ∆ U = U \ Us s := symmDiff_of_le (hsub s)
        rw [hsd, measure_sdiff (hsub s) (hUs s).nullMeasurableSet (measure_ne_top μ (Us s)),
          measure_biUnion_finset (hd.set_pairwise ↑s) (fun i _ => hf i)]
      simp_rw [hsymm_eq]
      have hsum_vm := (μ.toENNRealVectorMeasure).m_iUnion hf hd
      have hsum_μ : HasSum (fun i => μ (f i)) (μ U) := by
        rw [Measure.toENNRealVectorMeasure_apply_measurable hU] at hsum_vm
        refine hsum_vm.congr_fun fun i => ?_
        exact (Measure.toENNRealVectorMeasure_apply_measurable (hf i)).symm
      have htend := ENNReal.Tendsto.sub (tendsto_const_nhds : Tendsto (fun _ => μ U) atTop (𝓝 (μ U)))
        hsum_μ (Or.inl (measure_ne_top μ U))
      simpa only [tsub_self] using htend
    have h_lp_tendsto : Tendsto
        (fun s : Finset ℕ => indicatorConstLp p (hUs s) (measure_ne_top μ (Us s)) (1 : ℝ))
        atTop (𝓝 (indicatorConstLp p hU (measure_ne_top μ U) (1 : ℝ))) :=
      tendsto_indicatorConstLp_set hp_top h_symm
    have h_lp_hasSum : HasSum
        (fun i => indicatorConstLp p (hf i) (measure_ne_top μ (f i)) (1 : ℝ))
        (indicatorConstLp p hU (measure_ne_top μ U) (1 : ℝ)) := by
      rw [HasSum]
      refine h_lp_tendsto.congr fun s => ?_
      exact (sum_indicatorConstLp_eq_biUnion μ hf hd 1 s).symm
    have h_mapped := h_lp_hasSum.map ℓ ℓ.continuous
    rw [lpDualSetFun_of_measurable μ ℓ hU]
    refine h_mapped.congr_fun fun i => ?_
    exact lpDualSetFun_of_measurable μ ℓ (hf i)

lemma signedMeasureOfLpDual_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (ℓ : StrongDual ℝ (Lp ℝ p μ)) {E : Set α} (hE : MeasurableSet E) :
    signedMeasureOfLpDual μ hp_top ℓ E =
      ℓ (indicatorConstLp p hE (measure_ne_top μ E) (1 : ℝ)) :=
  lpDualSetFun_of_measurable μ ℓ hE

/-- The signed measure `signedMeasureOfLpDual μ hp_top ℓ` is absolutely continuous with respect
to `μ.toENNRealVectorMeasure`, and hence represented by its Radon–Nikodym derivative
`w = (signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ ∈ L¹(μ)`. -/
lemma signedMeasureOfLpDual_absolutelyContinuous {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (ℓ : StrongDual ℝ (Lp ℝ p μ)) :
    signedMeasureOfLpDual μ hp_top ℓ ≪ᵥ μ.toENNRealVectorMeasure := by
  intro E hE
  by_cases hm : MeasurableSet E
  · have hμE : μ E = 0 := by simpa [Measure.toENNRealVectorMeasure_apply_measurable hm] using hE
    rw [signedMeasureOfLpDual_apply μ hp_top ℓ hm]
    have h0 : indicatorConstLp p hm (measure_ne_top μ E) (1 : ℝ) = 0 := by
      rw [← norm_eq_zero]
      have hle : ‖indicatorConstLp p hm (measure_ne_top μ E) (1 : ℝ)‖ ≤
          ‖(1 : ℝ)‖ * μ.real E ^ (1 / p.toReal) := norm_indicatorConstLp_le
      have hp1 : 1 ≤ p := Fact.out
      have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
      have hp_pos : 0 < 1 / p.toReal := div_pos one_pos (ENNReal.toReal_pos hp0 hp_top)
      have hreal0 : μ.real E = 0 := by simp [Measure.real, hμE]
      rw [hreal0, Real.zero_rpow hp_pos.ne', mul_zero] at hle
      exact le_antisymm hle (norm_nonneg _)
    rw [h0, map_zero]
  · exact VectorMeasure.not_measurable _ hm

/-- Every simple function on a finite measure space belongs to $L^p(\mu)$. -/
lemma simpleFunc_memLp {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {p : ℝ≥0∞} (φ : SimpleFunc α ℝ) : MemLp φ p μ := by
  let B : ℝ := (φ.range.sup (fun y => ‖y‖₊) : ℝ≥0)
  refine MemLp.of_bound φ.measurable.aestronglyMeasurable B (Eventually.of_forall fun x => ?_)
  exact_mod_cast Finset.le_sup (f := fun y : ℝ => ‖y‖₊) (φ.mem_range_self x)

/-- Every bounded measurable function multiplied by an $L^1(\mu)$ function is integrable. -/
lemma integrable_mul_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f w : α → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M)
    (hw : Integrable w μ) :
    Integrable (fun x => f x * w x) μ := by
  refine (hw.norm.const_mul (max M 0)).mono'
    (hf_meas.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hf_bdd x).trans (le_max_left M 0)) (norm_nonneg (w x))

/-- Every simple function `φ : SimpleFunc α ℝ` multiplied by an $L^1(\mu)$ function is integrable. -/
lemma integrable_simpleFunc_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : SimpleFunc α ℝ) {w : α → ℝ} (hw : Integrable w μ) :
    Integrable (fun x => φ x * w x) μ := by
  let B : ℝ := (φ.range.sup (fun y => ‖y‖₊) : ℝ≥0)
  refine integrable_mul_of_bdd φ.measurable (M := B) (fun x => ?_) hw
  rw [← Real.norm_eq_abs]
  exact_mod_cast Finset.le_sup (f := fun y : ℝ => ‖y‖₊) (φ.mem_range_self x)

/-- Radon–Nikodym integral representation of $\ell \in (L^p(\mu))^*$ on simple functions. -/
lemma apply_toLp_simpleFunc_eq_integral_rnDeriv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (ℓ : StrongDual ℝ (Lp ℝ p μ)) (φ : SimpleFunc α ℝ) (hφ : MemLp φ p μ) :
    ℓ (hφ.toLp φ) =
      ∫ x, φ x * (signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ x ∂μ := by
  let s := signedMeasureOfLpDual μ hp_top ℓ
  let w := s.rnDeriv μ
  have hw_int : Integrable w μ := SignedMeasure.integrable_rnDeriv s μ
  have h_rn := SignedMeasure.withDensityᵥ_rnDeriv_eq s μ
    (signedMeasureOfLpDual_absolutelyContinuous μ hp_top ℓ)
  induction φ using SimpleFunc.induction with
  | @const c t ht =>
    have h_ind_eq : hφ.toLp (SimpleFunc.piecewise t ht (SimpleFunc.const α c) (SimpleFunc.const α 0)) =
        c • indicatorConstLp p ht (measure_ne_top μ t) (1 : ℝ) := by
      ext1
      refine (MemLp.coeFn_toLp _).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul c (indicatorConstLp p ht (measure_ne_top μ t) (1 : ℝ))).symm
      refine EventuallyEq.trans ?_ (indicatorConstLp_coeFn.const_smul c).symm
      filter_upwards with x
      simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const, Pi.smul_apply, smul_eq_mul]
      by_cases hxt : x ∈ t <;> simp [hxt]
    rw [h_ind_eq, map_smul, smul_eq_mul, ← signedMeasureOfLpDual_apply μ hp_top ℓ ht]
    have hs_eq : s t = ∫ x in t, w x ∂μ := by
      rw [← h_rn, withDensityᵥ_apply hw_int ht]
    rw [hs_eq, ← integral_const_mul, ← integral_indicator ht]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
    by_cases hxt : x ∈ t <;> simp [hxt, w, s]
  | @add φ₁ φ₂ _ h₁ h₂ =>
    have hφ₁ : MemLp φ₁ p μ := simpleFunc_memLp μ φ₁
    have hφ₂ : MemLp φ₂ p μ := simpleFunc_memLp μ φ₂
    have htoLp_add : hφ.toLp ⇑(φ₁ + φ₂) = hφ₁.toLp φ₁ + hφ₂.toLp φ₂ := by
      ext1
      refine (MemLp.coeFn_toLp _).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_add (hφ₁.toLp φ₁) (hφ₂.toLp φ₂)).symm
      filter_upwards [MemLp.coeFn_toLp hφ₁, MemLp.coeFn_toLp hφ₂] with x hx1 hx2
      simp [hx1, hx2]
    rw [htoLp_add, map_add, h₁ hφ₁, h₂ hφ₂,
      ← integral_add (integrable_simpleFunc_mul φ₁ hw_int)
        (integrable_simpleFunc_mul φ₂ hw_int)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp [w, s]
    ring

/-- Radon–Nikodym integral representation of $\ell \in (L^p(\mu))^*$ on bounded measurable functions:
for any measurable $f : \alpha \to \mathbb{R}$ with $|f(x)| \le M$,
$$\ell(hf.\mathrm{toLp}\,f) = \int x, f(x)\,\bigl(\mathrm{signedMeasureOfLpDual}\,\mu\,hp_{\mathrm{top}}\,\ell\bigr).\mathrm{rnDeriv}\,\mu\,x\,d\mu(x).$$ -/
lemma apply_toLp_eq_integral_rnDeriv_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (ℓ : StrongDual ℝ (Lp ℝ p μ)) {f : α → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) (hf_lp : MemLp f p μ) :
    ℓ (hf_lp.toLp f) =
      ∫ x, f x * (signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ x ∂μ := by
  let s := signedMeasureOfLpDual μ hp_top ℓ
  let w := s.rnDeriv μ
  have hw_int : Integrable w μ := SignedMeasure.integrable_rnDeriv s μ
  let approx : ℕ → SimpleFunc α ℝ :=
    SimpleFunc.approxOn f hf_meas Set.univ 0 (Set.mem_univ 0)
  have h_approx_lp : ∀ n, MemLp (approx n) p μ :=
    fun n => SimpleFunc.memLp_approxOn hf_meas hf_lp (Set.mem_univ 0) MemLp.zero n
  have h_tendsto_lp : Tendsto (fun n => (h_approx_lp n).toLp (approx n)) atTop (𝓝 (hf_lp.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    refine SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf_meas (Set.mem_univ 0) hp_top ?_ ?_
    · filter_upwards with x using subset_closure (Set.mem_univ _)
    · simpa using hf_lp.eLpNorm_lt_top
  have h_lhs : Tendsto (fun n => ℓ ((h_approx_lp n).toLp (approx n))) atTop (𝓝 (ℓ (hf_lp.toLp f))) :=
    (ℓ.continuous.tendsto (hf_lp.toLp f)).comp h_tendsto_lp
  have h_rhs : Tendsto (fun n => ∫ x, approx n x * w x ∂μ) atTop (𝓝 (∫ x, f x * w x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * max M 0) * ‖w x‖) ?_ ?_ ?_ ?_
    · exact fun n => ((approx n).measurable.aestronglyMeasurable).mul hw_int.aestronglyMeasurable
    · exact hw_int.norm.const_mul (2 * max M 0)
    · intro n
      filter_upwards with x
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (w x))
      have h1 := SimpleFunc.norm_approxOn_zero_le hf_meas (Set.mem_univ (0 : ℝ)) x n
      have hfx : ‖f x‖ ≤ max M 0 := by
        rw [Real.norm_eq_abs]
        exact (hf_bdd x).trans (le_max_left M 0)
      linarith
    · filter_upwards with x
      have hpt : Tendsto (fun n => approx n x) atTop (𝓝 (f x)) :=
        SimpleFunc.tendsto_approxOn hf_meas (Set.mem_univ 0) (by simp)
      exact hpt.mul tendsto_const_nhds
  have h_eq : (fun n => ℓ ((h_approx_lp n).toLp (approx n))) =
      fun n => ∫ x, approx n x * w x ∂μ := by
    funext n
    exact apply_toLp_simpleFunc_eq_integral_rnDeriv μ hp_top ℓ (approx n) (h_approx_lp n)
  rw [h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

/-- **Weak $L^2$ Convergence of Bounded Sequences Implies Weak $L^p$ Convergence**:
On a finite measure space $(\alpha, \mu)$ with $1 \le p < \infty$, if $f_k : \alpha \to \mathbb{R}$
and $f : \alpha \to \mathbb{R}$ are measurable, uniformly bounded ($|f_k(x)| \le M$ and $|f(x)| \le M$),
and $f_k \rightharpoonup f$ weakly in $L^2(\mu)$ (`TendstoWeaklyL2On μ f_k f`), then
`toWeakSpace ℝ (Lp ℝ p μ) ((hf_k k).toLp (f_k k)) → toWeakSpace ℝ (Lp ℝ p μ) (hf.toLp f)`. -/
theorem tendsto_weakSpace_Lp_of_tendstoWeaklyL2On_of_bdd {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {f_seq : ℕ → α → ℝ} {f : α → ℝ}
    (hf_seq_meas : ∀ k, Measurable (f_seq k)) (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M)
    (hf_seq_bdd : ∀ k x, |f_seq k x| ≤ M) (hf_bdd : ∀ x, |f x| ≤ M)
    (hf_seq_lp : ∀ k, MemLp (f_seq k) p μ) (hf_lp : MemLp f p μ)
    (hwL2 : TendstoWeaklyL2On μ f_seq f) :
    Tendsto (fun k => toWeakSpace ℝ (Lp ℝ p μ) ((hf_seq_lp k).toLp (f_seq k)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) (hf_lp.toLp f))) := by
  rw [tendsto_toWeakSpace_iff]
  intro ℓ
  let s := signedMeasureOfLpDual μ hp_top ℓ
  let w := s.rnDeriv μ
  have hw_int : Integrable w μ := SignedMeasure.integrable_rnDeriv s μ
  have h_seq_eq : ∀ k, ℓ ((hf_seq_lp k).toLp (f_seq k)) = ∫ x, f_seq k x * w x ∂μ :=
    fun k => apply_toLp_eq_integral_rnDeriv_of_bdd μ hp_top ℓ (hf_seq_meas k) (hf_seq_bdd k) (hf_seq_lp k)
  have h_lim_eq : ℓ (hf_lp.toLp f) = ∫ x, f x * w x ∂μ :=
    apply_toLp_eq_integral_rnDeriv_of_bdd μ hp_top ℓ hf_meas hf_bdd hf_lp
  simp_rw [h_seq_eq, h_lim_eq]
  let w_clamp : ℕ → α → ℝ := fun N x => max (-(N : ℝ)) (min (N : ℝ) (w x))
  have hw_clamp_meas : ∀ N, AEStronglyMeasurable (w_clamp N) μ :=
    fun N => aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hw_int.aestronglyMeasurable)
  have hw_clamp_bdd : ∀ N x, ‖w_clamp N x‖ ≤ (N : ℝ) := by
    intro N x
    rw [Real.norm_eq_abs]
    dsimp [w_clamp]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_left _ _)⟩
  have hw_clamp_lp2 : ∀ N, MemLp (w_clamp N) 2 μ :=
    fun N => MemLp.of_bound (hw_clamp_meas N) (N : ℝ) (Eventually.of_forall (hw_clamp_bdd N))
  have hw_clamp_diff_tendsto : Tendsto (fun N => ∫ x, |w x - w_clamp N x| ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : α, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * ‖w x‖) ?_ (hw_int.norm.const_mul 2) ?_ ?_
    · exact fun N => (hw_int.aestronglyMeasurable.sub (hw_clamp_meas N)).norm
    · intro N
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_abs]
      have h_le_wx : |w_clamp N x| ≤ |w x| := by
        dsimp [w_clamp]
        rw [abs_le]
        constructor
        · by_cases h1 : -(N : ℝ) ≤ min (N : ℝ) (w x)
          · rw [max_eq_right h1]
            exact le_min (by linarith [abs_nonneg (w x)]) (neg_abs_le (w x))
          · rw [max_eq_left (le_of_not_ge h1)]
            have h2 : min (N : ℝ) (w x) < -(N : ℝ) := not_le.mp h1
            have hwx_le_N : w x ≤ (N : ℝ) := by
              by_contra hnot
              have hmin : min (N : ℝ) (w x) = (N : ℝ) := min_eq_left (le_of_not_ge hnot)
              rw [hmin] at h2
              have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
              linarith
            have hmin : min (N : ℝ) (w x) = w x := min_eq_right hwx_le_N
            rw [hmin] at h2
            linarith [neg_abs_le (w x)]
        · exact max_le (by linarith [abs_nonneg (w x)]) (le_trans (min_le_right _ _) (le_abs_self (w x)))
      calc
        |w x - w_clamp N x| ≤ |w x| + |w_clamp N x| := abs_sub _ _
        _ ≤ |w x| + |w x| := add_le_add le_rfl h_le_wx
        _ = 2 * ‖w x‖ := by rw [Real.norm_eq_abs]; ring
    · filter_upwards with x
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |w x|
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
      have hwx_le : |w x| ≤ (N : ℝ) := le_trans (le_of_lt hN₀) (Nat.cast_le.mpr hN)
      rcases abs_le.mp hwx_le with ⟨hlo, hhi⟩
      have h_eq : w_clamp N x = w x := by
        dsimp [w_clamp]
        rw [min_eq_right hhi, max_eq_right hlo]
      simp [h_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  have h_N_ev := (Metric.tendsto_atTop.mp hw_clamp_diff_tendsto) (ε / (3 * (M + 1)))
    (div_pos hε (by positivity))
  rcases h_N_ev with ⟨N, hN⟩
  have hN_int : ∫ x, |w x - w_clamp N x| ∂μ < ε / (3 * (M + 1)) := by
    have hd := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  have hwL2_N := hwL2 (w_clamp N) (hw_clamp_lp2 N)
  rcases (Metric.tendsto_atTop.mp hwL2_N) (ε / 3) hε3 with ⟨K₀, hK₀⟩
  refine ⟨K₀, fun k hk => ?_⟩
  have hk_L2 : |(∫ x, f_seq k x * w_clamp N x ∂μ) - ∫ x, f x * w_clamp N x ∂μ| < ε / 3 := by
    simpa [Real.dist_eq] using hK₀ k hk
  have hint_fk_w : Integrable (fun x => f_seq k x * w x) μ :=
    integrable_mul_of_bdd (hf_seq_meas k) (hf_seq_bdd k) hw_int
  have hint_f_w : Integrable (fun x => f x * w x) μ :=
    integrable_mul_of_bdd hf_meas hf_bdd hw_int
  have hint_w_clamp : Integrable (w_clamp N) μ := (hw_clamp_lp2 N).integrable one_le_two
  have hint_fk_wc : Integrable (fun x => f_seq k x * w_clamp N x) μ := by
    refine (hint_w_clamp.norm.const_mul (max M 0)).mono'
      ((hf_seq_meas k).aestronglyMeasurable.mul (hw_clamp_meas N))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hf_seq_bdd k x).trans (le_max_left M 0)) (norm_nonneg _)
  have hint_f_wc : Integrable (fun x => f x * w_clamp N x) μ := by
    refine (hint_w_clamp.norm.const_mul (max M 0)).mono'
      (hf_meas.aestronglyMeasurable.mul (hw_clamp_meas N))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hf_bdd x).trans (le_max_left M 0)) (norm_nonneg _)
  have hint_diff : Integrable (fun x => |w x - w_clamp N x|) μ :=
    (hw_int.sub hint_w_clamp).norm
  have h_err_fk : |(∫ x, f_seq k x * w x ∂μ) - ∫ x, f_seq k x * w_clamp N x ∂μ| < ε / 3 := by
    rw [← integral_sub hint_fk_w hint_fk_wc]
    calc
      |∫ x, (f_seq k x * w x - f_seq k x * w_clamp N x) ∂μ|
        ≤ ∫ x, |f_seq k x * w x - f_seq k x * w_clamp N x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, M * |w x - w_clamp N x| ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hint_diff.const_mul M) (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right (hf_seq_bdd k x) (abs_nonneg _)
      _ = M * ∫ x, |w x - w_clamp N x| ∂μ := integral_const_mul M _
      _ ≤ (M + 1) * ∫ x, |w x - w_clamp N x| ∂μ := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          exact integral_nonneg fun _ => abs_nonneg _
      _ < (M + 1) * (ε / (3 * (M + 1))) :=
          mul_lt_mul_of_pos_left hN_int (by positivity)
      _ = ε / 3 := by field_simp
  have h_err_f : |(∫ x, f x * w_clamp N x ∂μ) - ∫ x, f x * w x ∂μ| < ε / 3 := by
    rw [← integral_sub hint_f_wc hint_f_w]
    calc
      |∫ x, (f x * w_clamp N x - f x * w x) ∂μ|
        ≤ ∫ x, |f x * w_clamp N x - f x * w x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, M * |w x - w_clamp N x| ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hint_diff.const_mul M) (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [← mul_sub, abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hf_bdd x) (abs_nonneg _)
      _ = M * ∫ x, |w x - w_clamp N x| ∂μ := integral_const_mul M _
      _ ≤ (M + 1) * ∫ x, |w x - w_clamp N x| ∂μ := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          exact integral_nonneg fun _ => abs_nonneg _
      _ < (M + 1) * (ε / (3 * (M + 1))) :=
          mul_lt_mul_of_pos_left hN_int (by positivity)
      _ = ε / 3 := by field_simp
  rw [Real.dist_eq]
  calc
    |(∫ x, f_seq k x * w x ∂μ) - ∫ x, f x * w x ∂μ|
      = |((∫ x, f_seq k x * w x ∂μ) - ∫ x, f_seq k x * w_clamp N x ∂μ) +
          ((∫ x, f_seq k x * w_clamp N x ∂μ) - ∫ x, f x * w_clamp N x ∂μ) +
          ((∫ x, f x * w_clamp N x ∂μ) - ∫ x, f x * w x ∂μ)| := by ring_nf
    _ ≤ |(∫ x, f_seq k x * w x ∂μ) - ∫ x, f_seq k x * w_clamp N x ∂μ| +
          |(∫ x, f_seq k x * w_clamp N x ∂μ) - ∫ x, f x * w_clamp N x ∂μ| +
          |(∫ x, f x * w_clamp N x ∂μ) - ∫ x, f x * w x ∂μ| := by
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring


/-! ## 2. Componentwise Weak Convergence in the Sobolev Data Product -/

section Componentwise

variable {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
@[simp] lemma SobolevMap.lpData_fst (u : SobolevMap m n U p) (a : Fin m) :
    u.lpData.1 a = (u a).memLp.toLp (u a).toFun := rfl

omit [Fact (1 ≤ p)] in
@[simp] lemma SobolevMap.lpData_snd (u : SobolevMap m n U p) (a : Fin m) (i : Fin n) :
    u.lpData.2 a i = ((u a).gradMemLp i).toLp (fun x => (u a).grad x i) := rfl

/-- Decomposition of a continuous linear functional on the finite product
`SobolevData m n U p` into the sum of its restrictions to the coordinate copies of `Lᵖ`. -/
lemma strongDual_sobolevData_eq (ℓ : StrongDual ℝ (SobolevData m n U p))
    (x : SobolevData m n U p) :
    ℓ x = ∑ a, ((ℓ.comp (ContinuousLinearMap.inl ℝ _ _)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin m => Lp ℝ p (volume.restrict U)) a)) (x.1 a) +
      ∑ a, ∑ i, (((ℓ.comp (ContinuousLinearMap.inr ℝ _ _)).comp
        (ContinuousLinearMap.single ℝ
          (fun _ : Fin m => Fin n → Lp ℝ p (volume.restrict U)) a)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin n => Lp ℝ p (volume.restrict U)) i))
          (x.2 a i) := by
  have h1 := ContinuousLinearMap.sum_comp_single (R := ℝ)
    (φ := fun _ : Fin m => Lp ℝ p (volume.restrict U))
    (L := ℓ.comp (ContinuousLinearMap.inl ℝ _ _)) (v := x.1)
  have h2 := ContinuousLinearMap.sum_comp_single (R := ℝ)
    (φ := fun _ : Fin m => Fin n → Lp ℝ p (volume.restrict U))
    (L := ℓ.comp (ContinuousLinearMap.inr ℝ _ _)) (v := x.2)
  rw [← ℓ.comp_inl_add_comp_inr x, ← h1, ← h2]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (ContinuousLinearMap.sum_comp_single (R := ℝ)
    (φ := fun _ : Fin n => Lp ℝ p (volume.restrict U)) (v := x.2 a) _).symm

/-- **Componentwise criterion for `WeaklyConverges`**: if every value component and every
gradient entry converges weakly in `Lᵖ(U)`, then the Sobolev data converge in the weak topology
of the finite product `SobolevData m n U p`. -/
theorem weaklyConverges_of_forall_component {v : ℕ → SobolevMap m n U p}
    {u : SobolevMap m n U p}
    (hval : ∀ a, Tendsto (fun k => toWeakSpace ℝ (Lp ℝ p (volume.restrict U))
      ((v k a).memLp.toLp (v k a).toFun)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict U)) ((u a).memLp.toLp (u a).toFun))))
    (hgrad : ∀ a i, Tendsto (fun k => toWeakSpace ℝ (Lp ℝ p (volume.restrict U))
      (((v k a).gradMemLp i).toLp (fun x => (v k a).grad x i))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict U))
        (((u a).gradMemLp i).toLp (fun x => (u a).grad x i))))) :
    WeaklyConverges v u := by
  unfold WeaklyConverges
  rw [tendsto_toWeakSpace_iff]
  intro ℓ
  rw [show (fun k => ℓ (v k).lpData) = fun k => _ from
    funext fun k => strongDual_sobolevData_eq ℓ (v k).lpData, strongDual_sobolevData_eq ℓ u.lpData]
  refine Tendsto.add (tendsto_finsetSum _ fun a _ => ?_)
    (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun i _ => ?_)
  · exact tendsto_toWeakSpace_iff.mp (hval a) _
  · exact tendsto_toWeakSpace_iff.mp (hgrad a i) _

/-- Converse of `weaklyConverges_of_forall_component` for value components. -/
theorem WeaklyConverges.tendsto_value {v : ℕ → SobolevMap m n U p} {u : SobolevMap m n U p}
    (h : WeaklyConverges v u) (a : Fin m) :
    Tendsto (fun k => toWeakSpace ℝ (Lp ℝ p (volume.restrict U))
      ((v k a).memLp.toLp (v k a).toFun)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict U)) ((u a).memLp.toLp (u a).toFun))) := by
  unfold WeaklyConverges at h
  rw [tendsto_toWeakSpace_iff] at h ⊢
  intro ℓ
  exact h (ℓ.comp ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin m => Lp ℝ p (volume.restrict U)) a).comp
    (ContinuousLinearMap.fst ℝ _ _)))

/-- Converse of `weaklyConverges_of_forall_component` for gradient entries. -/
theorem WeaklyConverges.tendsto_grad {v : ℕ → SobolevMap m n U p} {u : SobolevMap m n U p}
    (h : WeaklyConverges v u) (a : Fin m) (i : Fin n) :
    Tendsto (fun k => toWeakSpace ℝ (Lp ℝ p (volume.restrict U))
      (((v k a).gradMemLp i).toLp (fun x => (v k a).grad x i))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict U))
        (((u a).gradMemLp i).toLp (fun x => (u a).grad x i)))) := by
  unfold WeaklyConverges at h
  rw [tendsto_toWeakSpace_iff] at h ⊢
  intro ℓ
  exact h (ℓ.comp (((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin n => Lp ℝ p (volume.restrict U)) i).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin m => Fin n → Lp ℝ p (volume.restrict U)) a)).comp
    (ContinuousLinearMap.snd ℝ _ _)))

/-- `WeaklyConverges` is equivalent to componentwise weak `Lᵖ` convergence of the values and
of all gradient entries. -/
theorem weaklyConverges_iff_forall_component {v : ℕ → SobolevMap m n U p}
    {u : SobolevMap m n U p} :
    WeaklyConverges v u ↔
      (∀ a, Tendsto (fun k => toWeakSpace ℝ (Lp ℝ p (volume.restrict U))
        ((v k a).memLp.toLp (v k a).toFun)) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict U)) ((u a).memLp.toLp (u a).toFun)))) ∧
      (∀ a i, Tendsto (fun k => toWeakSpace ℝ (Lp ℝ p (volume.restrict U))
        (((v k a).gradMemLp i).toLp (fun x => (v k a).grad x i))) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict U))
          (((u a).gradMemLp i).toLp (fun x => (u a).grad x i))))) :=
  ⟨fun h => ⟨h.tendsto_value, h.tendsto_grad⟩,
    fun h => weaklyConverges_of_forall_component h.1 h.2⟩

end Componentwise

/-! ## 3. An a.e. Version of the Weak `L²`-to-Weak `Lᵖ` Upgrade -/

/-- Version of `tendsto_weakSpace_Lp_of_tendstoWeaklyL2On_of_bdd` with only almost-everywhere
bounds and no measurability assumption beyond `MemLp`. -/
theorem tendsto_weakSpace_Lp_of_tendstoWeaklyL2On_of_ae_bdd {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {f_seq : ℕ → α → ℝ} {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_seq_bdd : ∀ k, ∀ᵐ x ∂μ, |f_seq k x| ≤ M) (hf_bdd : ∀ᵐ x ∂μ, |f x| ≤ M)
    (hf_seq_lp : ∀ k, MemLp (f_seq k) p μ) (hf_lp : MemLp f p μ)
    (hwL2 : TendstoWeaklyL2On μ f_seq f) :
    Tendsto (fun k => toWeakSpace ℝ (Lp ℝ p μ) ((hf_seq_lp k).toLp (f_seq k)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) (hf_lp.toLp f))) := by
  let clampM : ℝ → ℝ := fun t => max (-M) (min M t)
  have hclamp_cont : Continuous clampM :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_abs : ∀ t, |clampM t| ≤ M := fun t => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ t, |t| ≤ M → clampM t = t := fun t ht => by
    rw [abs_le] at ht
    simp only [clampM]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let g_seq : ℕ → α → ℝ := fun k x =>
    clampM ((hf_seq_lp k).aestronglyMeasurable.mk (f_seq k) x)
  let g : α → ℝ := fun x => clampM (hf_lp.aestronglyMeasurable.mk f x)
  have hg_seq_meas : ∀ k, Measurable (g_seq k) := fun k =>
    hclamp_cont.measurable.comp
      (hf_seq_lp k).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_meas : Measurable g :=
    hclamp_cont.measurable.comp hf_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_seq_ae : ∀ k, g_seq k =ᵐ[μ] f_seq k := fun k => by
    filter_upwards [(hf_seq_lp k).aestronglyMeasurable.ae_eq_mk, hf_seq_bdd k] with x hx hb
    simp only [g_seq]
    rw [← hx]
    exact hclamp_eq _ hb
  have hg_ae : g =ᵐ[μ] f := by
    filter_upwards [hf_lp.aestronglyMeasurable.ae_eq_mk, hf_bdd] with x hx hb
    simp only [g]
    rw [← hx]
    exact hclamp_eq _ hb
  have hg_seq_lp : ∀ k, MemLp (g_seq k) p μ := fun k => (hf_seq_lp k).ae_eq (hg_seq_ae k).symm
  have hg_lp : MemLp g p μ := hf_lp.ae_eq hg_ae.symm
  have hw : TendstoWeaklyL2On μ g_seq g := by
    intro ψ hψ
    have h := hwL2 ψ hψ
    have hlim : (∫ x, g x * ψ x ∂μ) = ∫ x, f x * ψ x ∂μ :=
      integral_congr_ae (hg_ae.mul (EventuallyEq.refl _ ψ))
    rw [hlim]
    refine h.congr fun k => ?_
    exact integral_congr_ae ((hg_seq_ae k).mul (EventuallyEq.refl _ ψ)).symm
  have key := tendsto_weakSpace_Lp_of_tendstoWeaklyL2On_of_bdd μ hp_top hg_seq_meas hg_meas hM
    (fun k x => hclamp_abs _) (fun x => hclamp_abs _) hg_seq_lp hg_lp hw
  have e1 : ∀ k, (hf_seq_lp k).toLp (f_seq k) = (hg_seq_lp k).toLp (g_seq k) := fun k =>
    MemLp.toLp_congr _ _ (hg_seq_ae k).symm
  have e2 : hf_lp.toLp f = hg_lp.toLp g := MemLp.toLp_congr _ _ hg_ae.symm
  simp_rw [e1, e2]
  exact key

/-- Extraction of a common weakly convergent subsequence in `L²(μ)` for a finite family of
sequences with uniformly bounded `L²` integrals. -/
theorem exists_weakL2_subseq_of_bounded_finite {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) {f : ι → ℕ → α → ℝ} (hf : ∀ i k, MemLp (f i k) 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i k, ∫ x, (f i k x) ^ 2 ∂μ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : ι → α → ℝ), StrictMono φ ∧ (∀ i, MemLp (g i) 2 μ) ∧
      ∀ i, TendstoWeaklyL2On μ (fun k => f i (φ k)) (g i) := by
  classical
  suffices H : ∀ s : Finset ι, ∃ (φ : ℕ → ℕ) (g : ι → α → ℝ), StrictMono φ ∧
      (∀ i ∈ s, MemLp (g i) 2 μ) ∧ ∀ i ∈ s, TendstoWeaklyL2On μ (fun k => f i (φ k)) (g i) by
    obtain ⟨φ, g, hφ, hg, hw⟩ := H Finset.univ
    exact ⟨φ, g, hφ, fun i => hg i (Finset.mem_univ i), fun i => hw i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, fun _ => 0, strictMono_id, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨φ, g, hφ, hg, hw⟩ := ih
    obtain ⟨ψ, gLim, hψ, hgLim, -, hwa⟩ := exists_weakL2_subseq_of_bounded μ
      (f := fun k => f a (φ k)) (fun k => hf a (φ k)) hC (fun k => hb a (φ k))
    refine ⟨φ ∘ ψ, Function.update g a gLim, hφ.comp hψ, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using hgLim
      · have hne : i ≠ a := fun h => ha (h ▸ hi)
        rw [Function.update_of_ne hne]
        exact hg i hi
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using hwa
      · have hne : i ≠ a := fun h => ha (h ▸ hi)
        rw [Function.update_of_ne hne]
        exact (hw i hi).comp_strictMono hψ

/-! ## 4. The Anchored Bounded-Slope Class and its Compactness -/

/-- The class `K_M` of the paper on the unit cube `Q = (0,1)ⁿ`: maps vanishing at the center
`x₀ = (1/2, …, 1/2)`, `M`-Lipschitz on `Q` (sup norm on `ℝⁿ`), with every gradient entry
bounded by `M` at every point of `Q`. -/
def IsAnchoredBoundedSlope {m n : ℕ} {p : ℝ≥0∞} (M : ℝ) (u : SobolevMap m n (cube n 1) p) :
    Prop :=
  (∀ a, (u a).toFun (fun _ => (1/2 : ℝ)) = 0) ∧
  (∀ a, ∀ x ∈ cube n 1, ∀ y ∈ cube n 1, |(u a).toFun x - (u a).toFun y| ≤ M * ‖x - y‖) ∧
  (∀ a i, ∀ x ∈ cube n 1, |(u a).grad x i| ≤ M)

lemma mem_cube_one_iff {n : ℕ} {x : Vec n} : x ∈ cube n 1 ↔ ∀ i, 0 < x i ∧ x i < 1 :=
  Iff.rfl

lemma center_mem_cube (n : ℕ) : (fun _ : Fin n => (1/2 : ℝ)) ∈ cube n 1 :=
  mem_cube_one_iff.mpr fun _ => ⟨by norm_num, by norm_num⟩

lemma norm_sub_le_one_of_mem_cube {n : ℕ} {x y : Vec n} (hx : x ∈ cube n 1)
    (hy : y ∈ cube n 1) : ‖x - y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have h1 := mem_cube_one_iff.mp hx i
  have h2 := mem_cube_one_iff.mp hy i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma IsAnchoredBoundedSlope.abs_value_le {m n : ℕ} {p : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    {u : SobolevMap m n (cube n 1) p} (hu : IsAnchoredBoundedSlope M u) (a : Fin m)
    {x : Vec n} (hx : x ∈ cube n 1) : |(u a).toFun x| ≤ M := by
  have h := hu.2.1 a x hx _ (center_mem_cube n)
  rw [hu.1 a, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right hM (norm_sub_le_one_of_mem_cube hx (center_mem_cube n)))

/-- The zero map belongs to the anchored bounded-slope class. -/
noncomputable def zeroSobolevMap (m n : ℕ) (p : ℝ≥0∞) : SobolevMap m n (cube n 1) p :=
  fun _ =>
    { toFun := fun _ => 0
      grad := fun _ => 0
      memLp := MemLp.zero'
      gradMemLp := fun _ => MemLp.zero'
      hasWeakGradient := by
        intro i φ _ _ _
        simp }

lemma isAnchoredBoundedSlope_zero {m n : ℕ} {p : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) :
    IsAnchoredBoundedSlope M (zeroSobolevMap m n p) := by
  refine ⟨fun a => rfl, fun a x _ y _ => ?_, fun a i x _ => ?_⟩
  · show |(0 : ℝ) - 0| ≤ M * ‖x - y‖
    rw [sub_zero, abs_zero]
    exact mul_nonneg hM (norm_nonneg _)
  · show |(0 : ℝ)| ≤ M
    rw [abs_zero]
    exact hM

/-- **Gradient extraction and identification.** If maps of the class converge pointwise on the
cube to `w`, then along a subsequence all gradient entries converge weakly in `L²(Q)` to a field
`D`, bounded by `M` everywhere, which is a weak gradient of `w` on `Q`. -/
theorem exists_subseq_hasWeakGradientOn_limit {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M : ℝ} (hM : 0 ≤ M)
    {v : ℕ → SobolevMap m n (cube n 1) p} (hv : ∀ j, IsAnchoredBoundedSlope M (v j))
    {w : Fin m → Vec n → ℝ}
    (hconv : ∀ a, ∀ x ∈ cube n 1, Tendsto (fun j => (v j a).toFun x) atTop (𝓝 (w a x))) :
    ∃ (ψ : ℕ → ℕ) (D : Fin m → Vec n → Vec n), StrictMono ψ ∧
      (∀ a i, MemLp (fun x => D a x i) 2 (volume.restrict (cube n 1))) ∧
      (∀ a i x, |D a x i| ≤ M) ∧
      (∀ a i, TendstoWeaklyL2On (volume.restrict (cube n 1))
        (fun j x => (v (ψ j) a).grad x i) (fun x => D a x i)) ∧
      (∀ a, HasWeakGradientOn (cube n 1) (w a) (D a)) := by
  classical
  set μ := volume.restrict (cube n 1) with hμ
  have hcube_meas : MeasurableSet (cube n 1) := measurableSet_supercellOpen n 1
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
  let DS : Fin m × Fin n → ℕ → Vec n → ℝ := fun ai j =>
    (cube n 1).indicator (fun x => (v j ai.1).grad x ai.2)
  have hDS_bdd : ∀ ai j x, |DS ai j x| ≤ M := by
    intro ai j x
    by_cases hx : x ∈ cube n 1
    · simp only [DS, Set.indicator_of_mem hx]
      exact (hv j).2.2 ai.1 ai.2 x hx
    · simp only [DS, Set.indicator_of_notMem hx, abs_zero]
      exact hM
  have hDS_meas : ∀ ai j, AEStronglyMeasurable (DS ai j) μ := fun ai j =>
    (((v j ai.1).gradMemLp ai.2).aestronglyMeasurable).indicator hcube_meas
  have hDS_lp : ∀ ai j, MemLp (DS ai j) 2 μ := fun ai j =>
    MemLp.of_bound (hDS_meas ai j) M (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hDS_bdd ai j x)
  have hDS_int : ∀ ai j, ∫ x, (DS ai j x) ^ 2 ∂μ ≤ M ^ 2 * μ.real univ := by
    intro ai j
    calc ∫ x, (DS ai j x) ^ 2 ∂μ ≤ ∫ _x, M ^ 2 ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x => ?_)
          have h := abs_le.mp (hDS_bdd ai j x)
          exact sq_le_sq' h.1 h.2
      _ = M ^ 2 * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  obtain ⟨ψ, D0, hψ, hD0_lp, hD0_w⟩ := exists_weakL2_subseq_of_bounded_finite μ hDS_lp
    (by positivity) hDS_int
  let D : Fin m → Vec n → Vec n := fun a x i => max (-M) (min M (D0 (a, i) x))
  have hD_bdd : ∀ a i x, |D a x i| ≤ M := fun a i x => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hD_ae : ∀ a i, (fun x => D a x i) =ᵐ[μ] D0 (a, i) := by
    intro a i
    have h := ae_eq_clamped_of_tendstoWeaklyL2OnN hM (du := fun _ => 0)
      (U := (∅ : Set (Vec n))) MeasurableSet.empty
      (fun j => hDS_meas (a, i) (ψ j)) (fun j x => hDS_bdd (a, i) (ψ j) x) (hD0_lp (a, i))
      (memLp_const 0) (hD0_w (a, i)) (fun x hx => absurd hx (Set.notMem_empty x))
    filter_upwards [h] with x hx
    simpa [D] using hx
  have hD_lp : ∀ a i, MemLp (fun x => D a x i) 2 μ := fun a i =>
    (hD0_lp (a, i)).ae_eq (hD_ae a i).symm
  have hD_w : ∀ a i, TendstoWeaklyL2On μ (fun j x => (v (ψ j) a).grad x i)
      (fun x => D a x i) := by
    intro a i φ hφ
    have h := hD0_w (a, i) φ hφ
    have hlim : (∫ x, D a x i * φ x ∂μ) = ∫ x, D0 (a, i) x * φ x ∂μ :=
      integral_congr_ae ((hD_ae a i).mul (EventuallyEq.refl _ φ))
    rw [hlim]
    refine h.congr fun j => integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hcube_meas] with x hx
    simp only [DS, Set.indicator_of_mem hx]
  have hD_grad : ∀ a, HasWeakGradientOn (cube n 1) (w a) (D a) := by
    intro a i φ hφ hφc hsub
    have hφ' : Continuous (fun x => (fderiv ℝ φ x) (basisVec i)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hφ'c : HasCompactSupport (fun x => (fderiv ℝ φ x) (basisVec i)) :=
      hφc.fderiv_apply (𝕜 := ℝ) (basisVec i)
    have hφ'_int : Integrable (fun x => (fderiv ℝ φ x) (basisVec i)) μ :=
      (hφ'.integrable_of_hasCompactSupport hφ'c).restrict
    have hφ_lp : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
    have hk : ∀ j, (∫ x in cube n 1, (v (ψ j) a).toFun x * (fderiv ℝ φ x) (basisVec i)) =
        -∫ x in cube n 1, (v (ψ j) a).grad x i * φ x := fun j =>
      (v (ψ j) a).hasWeakGradient i φ hφ hφc hsub
    have hlhs : Tendsto
        (fun j => ∫ x in cube n 1, (v (ψ j) a).toFun x * (fderiv ℝ φ x) (basisVec i))
        atTop (𝓝 (∫ x in cube n 1, w a x * (fderiv ℝ φ x) (basisVec i))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => M * ‖(fderiv ℝ φ x) (basisVec i)‖)
        (fun j => (v (ψ j) a).memLp.aestronglyMeasurable.mul hφ'.aestronglyMeasurable)
        (hφ'_int.norm.const_mul M) (fun j => ?_) ?_
      · filter_upwards [ae_restrict_mem hcube_meas] with x hx
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hv (ψ j)).abs_value_le hM a hx) (norm_nonneg _)
      · filter_upwards [ae_restrict_mem hcube_meas] with x hx
        exact ((hconv a x hx).comp hψ.tendsto_atTop).mul tendsto_const_nhds
    have hrhs : Tendsto (fun j => -∫ x in cube n 1, (v (ψ j) a).grad x i * φ x)
        atTop (𝓝 (-∫ x in cube n 1, D a x i * φ x)) := (hD_w a i φ hφ_lp).neg
    exact tendsto_nhds_unique (hlhs.congr fun j => hk j) hrhs
  exact ⟨ψ, D, hψ, hD_lp, hD_bdd, hD_w, hD_grad⟩

/-- **Weak convergence from pointwise convergence inside the class.** If maps of the class
converge pointwise on the cube to a map `u` of the class, then a subsequence converges to `u` in
the weak topology of `SobolevData` (`WeaklyConverges`). -/
theorem exists_subseq_weaklyConverges_of_tendsto {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {M : ℝ} (hM : 0 ≤ M)
    {v : ℕ → SobolevMap m n (cube n 1) p} (hv : ∀ j, IsAnchoredBoundedSlope M (v j))
    {u : SobolevMap m n (cube n 1) p} (hu : IsAnchoredBoundedSlope M u)
    (hconv : ∀ a, ∀ x ∈ cube n 1,
      Tendsto (fun j => (v j a).toFun x) atTop (𝓝 ((u a).toFun x))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ WeaklyConverges (fun j => v (ψ j)) u := by
  set μ := volume.restrict (cube n 1) with hμ
  have hcube_meas : MeasurableSet (cube n 1) := measurableSet_supercellOpen n 1
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
  obtain ⟨ψ, D, hψ, hD_lp, -, hD_w, hD_grad⟩ :=
    exists_subseq_hasWeakGradientOn_limit hM hv (w := fun a => (u a).toFun) hconv
  refine ⟨ψ, hψ, weaklyConverges_of_forall_component (fun a => ?_) (fun a i => ?_)⟩
  · have hw : TendstoWeaklyL2On μ (fun j => (v (ψ j) a).toFun) (u a).toFun := by
      intro φ hφ
      have hφ_int : Integrable φ μ := hφ.integrable one_le_two
      refine tendsto_integral_of_dominated_convergence (fun x => M * ‖φ x‖)
        (fun j => (v (ψ j) a).memLp.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
        (hφ_int.norm.const_mul M) (fun j => ?_) ?_
      · filter_upwards [ae_restrict_mem hcube_meas] with x hx
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hv (ψ j)).abs_value_le hM a hx) (norm_nonneg _)
      · filter_upwards [ae_restrict_mem hcube_meas] with x hx
        exact ((hconv a x hx).comp hψ.tendsto_atTop).mul tendsto_const_nhds
    exact tendsto_weakSpace_Lp_of_tendstoWeaklyL2On_of_ae_bdd μ hp_top hM
      (fun j => by
        filter_upwards [ae_restrict_mem hcube_meas] with x hx
        exact (hv (ψ j)).abs_value_le hM a hx)
      (by
        filter_upwards [ae_restrict_mem hcube_meas] with x hx
        exact hu.abs_value_le hM a hx)
      (fun j => (v (ψ j) a).memLp) (u a).memLp hw
  · have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hae : (fun x => D a x i) =ᵐ[μ] (fun x => (u a).grad x i) :=
      HasWeakPartialDerivOn.ae_eq (isOpen_supercellOpen n 1)
        (IntegrableOn.locallyIntegrableOn (s := cube n 1) (μ := volume)
          ((hD_lp a i).integrable one_le_two))
        (IntegrableOn.locallyIntegrableOn (s := cube n 1) (μ := volume)
          (((u a).gradMemLp i).integrable hp1))
        (hD_grad a i) ((u a).hasWeakGradient i)
    have hw : TendstoWeaklyL2On μ (fun j x => (v (ψ j) a).grad x i)
        (fun x => (u a).grad x i) := by
      intro φ hφ
      have h := hD_w a i φ hφ
      have hlim : (∫ x, (u a).grad x i * φ x ∂μ) = ∫ x, D a x i * φ x ∂μ :=
        integral_congr_ae (hae.mul (EventuallyEq.refl _ φ)).symm
      show Tendsto _ atTop (𝓝 (∫ x, (u a).grad x i * φ x ∂μ))
      rw [hlim]
      exact h
    exact tendsto_weakSpace_Lp_of_tendstoWeaklyL2On_of_ae_bdd μ hp_top hM
      (fun j => by
        filter_upwards [ae_restrict_mem hcube_meas] with x hx
        exact (hv (ψ j)).2.2 a i x hx)
      (by
        filter_upwards [ae_restrict_mem hcube_meas] with x hx
        exact hu.2.2 a i x hx)
      (fun j => (v (ψ j) a).gradMemLp i) ((u a).gradMemLp i) hw

/-- **Sequential compactness of the anchored bounded-slope class** (Arzelà–Ascoli plus weak
compactness of the gradients): every sequence in the class has a subsequence converging
uniformly on the cube to a map of the class. -/
theorem exists_subseq_tendsto_of_isAnchoredBoundedSlope {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M : ℝ} (hM : 0 ≤ M)
    {v : ℕ → SobolevMap m n (cube n 1) p} (hv : ∀ j, IsAnchoredBoundedSlope M (v j)) :
    ∃ (u : SobolevMap m n (cube n 1) p) (ψ : ℕ → ℕ), IsAnchoredBoundedSlope M u ∧
      StrictMono ψ ∧ ∀ ε > 0, ∀ᶠ j in atTop, ∀ a, ∀ x ∈ cube n 1,
        |(v (ψ j) a).toFun x - (u a).toFun x| ≤ ε := by
  classical
  have hcube_meas : MeasurableSet (cube n 1) := measurableSet_supercellOpen n 1
  have : IsFiniteMeasure (volume.restrict (cube n 1)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
  have hMnn : ((Real.toNNReal M : ℝ≥0) : ℝ) = M := Real.coe_toNNReal M hM
  -- Step 1: Lipschitz extensions of the values to the whole space.
  have hext : ∀ j a, ∃ g : Vec n → ℝ, LipschitzWith (Real.toNNReal M) g ∧
      EqOn (v j a).toFun g (cube n 1) := by
    intro j a
    refine LipschitzOnWith.extend_real (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [Real.dist_eq, dist_eq_norm, hMnn]
    exact (hv j).2.1 a x hx y hy
  choose g hg_lip hg_eq using hext
  let Ω := Set.Icc (0 : Vec n) 1
  have hcube_sub : cube n 1 ⊆ Ω := fun x hx =>
    Set.mem_Icc.mpr ⟨Pi.le_def.mpr fun i => (hx i).1.le, Pi.le_def.mpr fun i => (hx i).2.le⟩
  let c0 : Ω := ⟨fun _ => (1/2 : ℝ), hcube_sub (center_mem_cube n)⟩
  let G : ℕ → (Ω →ᵇ (Fin m → ℝ)) := fun j =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x a => g j a x,
        continuous_pi fun a => (hg_lip j a).continuous.comp continuous_subtype_val⟩
  have hD : ∀ x : Ω, dist x c0 ≤ 1 := by
    intro x
    rw [Subtype.dist_eq]
    refine (dist_pi_le_iff zero_le_one).mpr fun i => ?_
    have hx := Set.mem_Icc.mp x.2
    have h0 : 0 ≤ (x : Vec n) i := hx.1 i
    have h1 : (x : Vec n) i ≤ 1 := hx.2 i
    show dist ((x : Vec n) i) (1/2 : ℝ) ≤ 1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hGmem : ∀ j, G j ∈ anchoredLipschitzSet Ω (Fin m → ℝ) c0 M := by
    intro j
    refine ⟨?_, fun x y => ?_⟩
    · funext a
      show g j a (fun _ => (1/2 : ℝ)) = 0
      rw [← hg_eq j a (center_mem_cube n)]
      exact (hv j).1 a
    · refine (dist_pi_le_iff (mul_nonneg hM dist_nonneg)).mpr fun a => ?_
      show dist (g j a x) (g j a y) ≤ M * dist x y
      have h := (hg_lip j a).dist_le_mul x y
      rw [hMnn, ← Subtype.dist_eq] at h
      exact h
  obtain ⟨Glim, hGlim, φ, hφ, hGconv⟩ :=
    isSeqCompact_anchoredLipschitzSet Ω (Fin m → ℝ) c0 M 1 hM hD hGmem
  -- Step 2: the limit values, extended as globally Lipschitz functions.
  have hlimext : ∀ a, ∃ w : Vec n → ℝ, LipschitzWith (Real.toNNReal M) w ∧
      ∀ x (hx : x ∈ Ω), w x = Glim ⟨x, hx⟩ a := by
    intro a
    let w0 : Vec n → ℝ := fun x => if hx : x ∈ Ω then Glim ⟨x, hx⟩ a else 0
    obtain ⟨w, hw_lip, hw_eq⟩ := LipschitzOnWith.extend_real (f := w0) (s := Ω)
      (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M) fun x hx y hy => by
        simp only [w0, hx, hy, ↓reduceDIte]
        rw [hMnn]
        have h := hGlim.2 ⟨x, hx⟩ ⟨y, hy⟩
        rw [Subtype.dist_eq] at h
        exact (dist_le_pi_dist _ _ a).trans h)
    refine ⟨w, hw_lip, fun x hx => ?_⟩
    rw [← hw_eq hx]
    simp only [w0, hx, ↓reduceDIte]
  choose w hw_lip hw_eq using hlimext
  have hw_cube : ∀ a x (hx : x ∈ cube n 1), w a x = Glim ⟨x, hcube_sub hx⟩ a :=
    fun a x hx => hw_eq a x _
  have hw_center : ∀ a, w a (fun _ => (1/2 : ℝ)) = 0 := by
    intro a
    rw [hw_cube a _ (center_mem_cube n)]
    exact congrFun hGlim.1 a
  have hw_lip' : ∀ a x y, |w a x - w a y| ≤ M * ‖x - y‖ := by
    intro a x y
    have h := (hw_lip a).dist_le_mul x y
    rwa [hMnn, Real.dist_eq, dist_eq_norm] at h
  have hw_bdd : ∀ a, ∀ x ∈ cube n 1, |w a x| ≤ M := by
    intro a x hx
    have h := hw_lip' a x (fun _ => 1/2)
    rw [hw_center, sub_zero] at h
    exact h.trans (mul_le_of_le_one_right hM
      (norm_sub_le_one_of_mem_cube hx (center_mem_cube n)))
  -- Step 3: uniform convergence along `φ`.
  have hunif : ∀ ε > 0, ∀ᶠ j in atTop, ∀ a, ∀ x ∈ cube n 1,
      |(v (φ j) a).toFun x - w a x| ≤ ε := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hGconv ε hε] with j hj a x hx
    have h1 := (BoundedContinuousFunction.dist_coe_le_dist (f := G (φ j)) (g := Glim)
      ⟨x, hcube_sub hx⟩).trans hj.le
    have h2 := (dist_le_pi_dist _ _ a).trans h1
    rw [hw_cube a x hx, hg_eq (φ j) a hx]
    rw [Real.dist_eq] at h2
    exact h2
  have hpt : ∀ a, ∀ x ∈ cube n 1,
      Tendsto (fun j => (v (φ j) a).toFun x) atTop (𝓝 (w a x)) := by
    intro a x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif (ε / 2) (by linarith)] with j hj
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hj a x hx) (by linarith)
  -- Step 4: gradients.
  obtain ⟨ψ, D, hψ, hD_lp, hD_bdd, -, hD_grad⟩ :=
    exists_subseq_hasWeakGradientOn_limit hM (fun j => hv (φ j)) hpt
  let u : SobolevMap m n (cube n 1) p := fun a =>
    { toFun := w a
      grad := D a
      memLp := MemLp.of_bound (hw_lip a).continuous.aestronglyMeasurable M (by
        filter_upwards [ae_restrict_mem hcube_meas] with x hx
        rw [Real.norm_eq_abs]
        exact hw_bdd a x hx)
      gradMemLp := fun i => MemLp.of_bound (hD_lp a i).aestronglyMeasurable M
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hD_bdd a i x)
      hasWeakGradient := hD_grad a }
  refine ⟨u, φ ∘ ψ, ⟨fun a => hw_center a, fun a x _ y _ => hw_lip' a x y,
    fun a i x _ => hD_bdd a i x⟩, hφ.comp hψ, fun ε hε => ?_⟩
  exact hψ.tendsto_atTop.eventually (hunif ε hε)

/-! ## 5. Lemma 4.1 for the Variational Model -/

/-- The values of a map of the anchored bounded-slope class, as a bounded continuous function on
the open unit cube. This induces the uniform pseudometric on the class. -/
noncomputable def anchoredValueBCF {m n : ℕ} {p : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (u : {u : SobolevMap m n (cube n 1) p // IsAnchoredBoundedSlope M u}) :
    ↥(cube n 1) →ᵇ (Fin m → ℝ) :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x a => (u.1 a).toFun x,
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun x y => by
        show dist (fun a => (u.1 a).toFun (x : Vec n)) (fun a => (u.1 a).toFun (y : Vec n)) ≤
          (Real.toNNReal M : ℝ) * dist x y
        rw [Real.coe_toNNReal M hM]
        refine (dist_pi_le_iff (mul_nonneg hM dist_nonneg)).mpr fun a => ?_
        rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
        exact u.2.2.1 a x x.2 y y.2).continuous⟩
    M (fun x y => by
      show dist (fun a => (u.1 a).toFun (x : Vec n)) (fun a => (u.1 a).toFun (y : Vec n)) ≤ M
      refine (dist_pi_le_iff hM).mpr fun a => ?_
      rw [Real.dist_eq]
      exact (u.2.2.1 a x x.2 y y.2).trans
        (mul_le_of_le_one_right hM (norm_sub_le_one_of_mem_cube x.2 y.2)))

lemma abs_sub_le_dist_anchoredValueBCF {m n : ℕ} {p : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (u v : {u : SobolevMap m n (cube n 1) p // IsAnchoredBoundedSlope M u}) (a : Fin m)
    {x : Vec n} (hx : x ∈ cube n 1) :
    |(u.1 a).toFun x - (v.1 a).toFun x| ≤
      dist (anchoredValueBCF hM u) (anchoredValueBCF hM v) := by
  have h := (dist_le_pi_dist _ _ a).trans (BoundedContinuousFunction.dist_coe_le_dist
    (f := anchoredValueBCF hM u) (g := anchoredValueBCF hM v) ⟨x, hx⟩)
  rw [Real.dist_eq] at h
  exact h

lemma dist_anchoredValueBCF_le {m n : ℕ} {p : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    {u v : {u : SobolevMap m n (cube n 1) p // IsAnchoredBoundedSlope M u}} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ a, ∀ x ∈ cube n 1, |(u.1 a).toFun x - (v.1 a).toFun x| ≤ ε) :
    dist (anchoredValueBCF hM u) (anchoredValueBCF hM v) ≤ ε :=
  (BoundedContinuousFunction.dist_le hε).mpr fun x => (dist_pi_le_iff hε).mpr fun a => by
    rw [Real.dist_eq]
    exact h a x x.2

/-- Compactness of the anchored class for the uniform pseudometric on values.
Both the uniform comparison of Lemma 4.1 and the finite cover in (7.2) use this topology. -/
theorem isSeqCompact_anchoredValues {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M : ℝ} (hM : 0 ≤ M) :
    let X := {u : SobolevMap m n (cube n 1) p // IsAnchoredBoundedSlope M u}
    let : PseudoMetricSpace X := PseudoMetricSpace.induced (anchoredValueBCF hM) inferInstance
    IsSeqCompact (univ : Set X) := by
  intro X inst
  have hdist : ∀ u v : X, dist u v = dist (anchoredValueBCF hM u) (anchoredValueBCF hM v) :=
    fun _ _ => rfl
  intro s _
  obtain ⟨u, ψ, hu, hψ, hunif⟩ :=
    exists_subseq_tendsto_of_isAnchoredBoundedSlope hM (fun j => (s j).2)
  refine ⟨⟨u, hu⟩, mem_univ _, ψ, hψ, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hunif (ε / 2) (by linarith)] with j hj
  rw [Function.comp_apply, hdist]
  exact lt_of_le_of_lt (dist_anchoredValueBCF_le hM (by linarith) hj) (by linarith)

/-- One finite energy bound works for every density with the same upper growth constant
on the entire anchored bounded-slope class. -/
theorem exists_uniform_functional_bound_of_isAnchoredBoundedSlope {m n : ℕ} {p : ℝ≥0∞}
    (C_f M : ℝ) :
    ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ ∀ f : PeriodicDensity m n, HasUpperPGrowth f p C_f →
      ∀ u : SobolevMap m n (cube n 1) p, IsAnchoredBoundedSlope M u →
      functional f (cube n 1) u ≤ T := by
  let B : ℝ := Real.sqrt (∑ _a : Fin m, ∑ _i : Fin n, M ^ 2)
  let c : ℝ := max C_f 0 * (1 + B ^ p.toReal)
  refine ⟨ENNReal.ofReal c * volume (cube n 1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_volume_unitCube n), fun f hf_up u hu => ?_⟩
  unfold functional integralEnergy
  calc (∫⁻ x in cube n 1, ENNReal.ofReal (f.toFun x (u.gradient x)))
      ≤ ∫⁻ _x in cube n 1, ENNReal.ofReal c := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hf_up,
          ae_restrict_mem (measurableSet_supercellOpen n 1)] with x hx hxc
        refine ENNReal.ofReal_le_ofReal ((hx (u.gradient x)).trans ?_)
        have hfrob : frobeniusNorm (u.gradient x) ≤ B := by
          unfold frobeniusNorm
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => ?_)
          have h := abs_le.mp (hu.2.2 a i x hxc)
          exact sq_le_sq' h.1 h.2
        have hpow : frobeniusNorm (u.gradient x) ^ p.toReal ≤ B ^ p.toReal :=
          Real.rpow_le_rpow (frobeniusNorm_nonneg _) hfrob ENNReal.toReal_nonneg
        have h1 : 0 ≤ 1 + frobeniusNorm (u.gradient x) ^ p.toReal :=
          add_nonneg zero_le_one (Real.rpow_nonneg (frobeniusNorm_nonneg _) _)
        calc C_f * (1 + frobeniusNorm (u.gradient x) ^ p.toReal)
            ≤ max C_f 0 * (1 + frobeniusNorm (u.gradient x) ^ p.toReal) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) h1
          _ ≤ c := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    _ = ENNReal.ofReal c * volume (cube n 1) := setLIntegral_const _ _

/-- Under upper `p`-growth, the limit energy is uniformly bounded on the anchored
bounded-slope class. -/
theorem exists_functional_bound_of_isAnchoredBoundedSlope {m n : ℕ} {p : ℝ≥0∞}
    {f : PeriodicDensity m n} {C_f : ℝ} (hf_up : HasUpperPGrowth f p C_f) (M : ℝ) :
    ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ ∀ u : SobolevMap m n (cube n 1) p, IsAnchoredBoundedSlope M u →
      functional f (cube n 1) u ≤ T := by
  obtain ⟨T, hT, hbound⟩ := exists_uniform_functional_bound_of_isAnchoredBoundedSlope
    (m := m) (n := n) (p := p) C_f M
  exact ⟨T, hT, hbound f hf_up⟩

/-- **Lemma 4.1 (`lem:epiliminf`, uniform comparison for bounded Lipschitz maps) for the variational
model.** If `fSeq k` Γ-converges to `f` (only the liminf half is used) and `f` has upper
`p`-growth, then there are tolerances `η k > 0`, `η k → 0`, such that for every `k` and every
anchored map `u` with slope bounded by `M`, some anchored map `v` with slope bounded by `M` is
`η k`-close to `u` uniformly on the cube and satisfies `F(v) ≤ F_k(u) + η k`. No growth
assumption on the densities `fSeq k` is needed. -/
theorem sobolev_uniform_epiliminf {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp : 1 < p)
    (hp_top : p ≠ ⊤)
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {C_f : ℝ}
    (hf_up : HasUpperPGrowth f p C_f)
    (hΓ : SequentialGammaConverges p fSeq f) {M : ℝ} (hM : 0 ≤ M) :
    ∃ η : ℕ → ℝ, (∀ k, 0 < η k) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ k, ∀ u : SobolevMap m n (cube n 1) p, IsAnchoredBoundedSlope M u →
        ∃ v : SobolevMap m n (cube n 1) p, IsAnchoredBoundedSlope M v ∧
          (∀ a, ∀ x ∈ cube n 1, |(v a).toFun x - (u a).toFun x| ≤ η k) ∧
          functional f (cube n 1) v ≤
            functional (fSeq k) (cube n 1) u + ENNReal.ofReal (η k) := by
  classical
  let X := {u : SobolevMap m n (cube n 1) p // IsAnchoredBoundedSlope M u}
  let : PseudoMetricSpace X := PseudoMetricSpace.induced (anchoredValueBCF hM) inferInstance
  have hdist : ∀ u v : X, dist u v = dist (anchoredValueBCF hM u) (anchoredValueBCF hM v) :=
    fun _ _ => rfl
  obtain ⟨T, hT_top, hT⟩ := exists_functional_bound_of_isAnchoredBoundedSlope hf_up M
  have hK : IsSeqCompact (univ : Set X) := isSeqCompact_anchoredValues hM
  have h_liminf : ∀ u : X, u ∈ (univ : Set X) → ∀ (s : ℕ → X) (σ : ℕ → ℕ), StrictMono σ →
      (∀ j, s j ∈ (univ : Set X)) → Tendsto (fun j => s j) atTop (𝓝 u) →
      ∀ ε > 0, ∃ᶠ j in atTop, (functional f (cube n 1) u.1).toReal ≤
        (min (functional (fSeq (σ j)) (cube n 1) (s j).1) T).toReal + ε := by
    intro u _ s σ hσ _ hs ε hε
    have hpt : ∀ a, ∀ x ∈ cube n 1,
        Tendsto (fun j => ((s j).1 a).toFun x) atTop (𝓝 ((u.1 a).toFun x)) := by
      intro a x hx
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [Metric.tendsto_nhds.mp hs δ hδ] with j hj
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (abs_sub_le_dist_anchoredValueBCF hM (s j) u a hx) hj
    obtain ⟨ψ, hψ, hW⟩ :=
      exists_subseq_weaklyConverges_of_tendsto hp_top hM (fun j => (s j).2) u.2 hpt
    have hΓψ := hΓ.liminf u.1 (fun j => (s (ψ j)).1) (σ ∘ ψ) (hσ.comp hψ) hW
    by_contra hneg
    rw [not_frequently] at hneg
    have hneg' := hψ.tendsto_atTop.eventually hneg
    set Fu := functional f (cube n 1) u.1 with hFu
    have hFu_le : Fu.toReal ≤ T.toReal := ENNReal.toReal_mono hT_top (hT u.1 u.2)
    have hbound : ∀ᶠ j in atTop, functional (fSeq ((σ ∘ ψ) j)) (cube n 1) (s (ψ j)).1 ≤
        ENNReal.ofReal (Fu.toReal - ε) := by
      filter_upwards [hneg'] with j hj
      set A := functional (fSeq (σ (ψ j))) (cube n 1) (s (ψ j)).1 with hA
      have hj' : (min A T).toReal + ε < Fu.toReal := lt_of_not_ge hj
      have hAT : A < T := by
        by_contra hge
        push Not at hge
        rw [min_eq_right hge] at hj'
        linarith
      rw [min_eq_left hAT.le] at hj'
      show A ≤ ENNReal.ofReal (Fu.toReal - ε)
      rw [← ENNReal.ofReal_toReal (ne_top_of_lt hAT)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hlim_le : Filter.liminf
        (fun j => functional (fSeq ((σ ∘ ψ) j)) (cube n 1) (s (ψ j)).1) atTop ≤
          ENNReal.ofReal (Fu.toReal - ε) :=
      liminf_le_of_frequently_le' hbound.frequently
    obtain ⟨j0, hj0⟩ := hneg'.exists
    have hpos : 0 ≤ Fu.toReal - ε := by
      have h1 : (min (functional (fSeq (σ (ψ j0))) (cube n 1) (s (ψ j0)).1) T).toReal + ε <
          Fu.toReal := lt_of_not_ge hj0
      have h2 : 0 ≤ (min (functional (fSeq (σ (ψ j0))) (cube n 1) (s (ψ j0)).1) T).toReal :=
        ENNReal.toReal_nonneg
      linarith
    have h3 := ENNReal.toReal_le_of_le_ofReal hpos (hΓψ.trans hlim_le)
    linarith
  obtain ⟨η, hη_pos, hη_lim, hη⟩ := lemma_4_1_uniform_epiliminf hK
    (⟨zeroSobolevMap m n p, isAnchoredBoundedSlope_zero hM⟩ : X) (mem_univ _)
    (fun k (u : X) => (min (functional (fSeq k) (cube n 1) u.1) T).toReal)
    (fun u : X => (functional f (cube n 1) u.1).toReal)
    (fun _ _ _ => ENNReal.toReal_nonneg) h_liminf
  refine ⟨η, hη_pos, hη_lim, fun k u hu => ?_⟩
  obtain ⟨⟨v, hv⟩, -, hdist_vu, hF⟩ := hη k ⟨u, hu⟩ (mem_univ _)
  refine ⟨v, hv, fun a x hx =>
    (abs_sub_le_dist_anchoredValueBCF hM ⟨v, hv⟩ ⟨u, hu⟩ a hx).trans hdist_vu, ?_⟩
  set A := functional (fSeq k) (cube n 1) u with hA
  by_cases hAT : T ≤ A
  · exact (hT v hv).trans (hAT.trans le_self_add)
  · push Not at hAT
    have hF' : (functional f (cube n 1) v).toReal ≤ (min A T).toReal + η k := hF
    rw [min_eq_left hAT.le] at hF'
    have hFv_top : functional f (cube n 1) v ≠ ⊤ := ne_top_of_le_ne_top hT_top (hT v hv)
    calc functional f (cube n 1) v
        = ENNReal.ofReal (functional f (cube n 1) v).toReal := (ENNReal.ofReal_toReal hFv_top).symm
      _ ≤ ENNReal.ofReal (A.toReal + η k) := ENNReal.ofReal_le_ofReal hF'
      _ = A + ENNReal.ofReal (η k) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (hη_pos k).le,
          ENNReal.ofReal_toReal (ne_top_of_lt hAT)]

end GClosure.Homogenization.Variational
