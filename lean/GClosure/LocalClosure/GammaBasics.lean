module

public import GClosure.LocalClosure.Literature
public import GClosure.LocalClosure.Inclusion
public import GClosure.Homogenization.MultiTileGluing

@[expose] public section

/-!
# Elementary properties of `GammaConvergesOn` and of `InGrowthClassOn`

Hypothesis-free facts used in Section 6:
* `GammaConvergesOn.subseq`, `GammaConvergesOn.of_eventually_eq`,
  `GammaConvergesOn.limit_unique`, `GammaConvergesOn.congr_limit`;
* affine test maps `affinePair` and `GammaConvergesOn.lintegral_eq_of_limits`;
* class lemmas for `InGrowthClassOn`;
* basic facts on open boxes (`IsOpenBox`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 1. Γ-convergence: subsequences, tails, uniqueness -/

section Gamma

variable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec n)}

/-- `Γ`-convergence passes to subsequences. -/
theorem GammaConvergesOn.subseq {fSeq : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (h : GammaConvergesOn p U fSeq f) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    GammaConvergesOn p U (fun k => fSeq (σ k)) f := by
  refine ⟨fun u v τ hτ hv => h.1 u v (σ ∘ τ) (hσ.comp hτ) hv, fun u => ?_⟩
  obtain ⟨v, hv, hle⟩ := h.2 u
  refine ⟨fun k => v (σ k), hv.comp hσ.tendsto_atTop, ?_⟩
  refine le_trans ?_ hle
  exact Tendsto.limsup_comp_le_limsup
    (u := fun k => integralFunctional (fSeq k) U (v k).val.2) hσ.tendsto_atTop

/-- `Γ`-convergence only depends on the tail of the sequence of functionals. -/
theorem GammaConvergesOn.of_eventually_functional_eq
    {fSeq fSeq' : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hE : ∀ᶠ k in atTop, ∀ G : Vec n → Mat m n,
      integralFunctional (fSeq' k) U G = integralFunctional (fSeq k) U G)
    (h : GammaConvergesOn p U fSeq f) : GammaConvergesOn p U fSeq' f := by
  refine ⟨fun u v σ hσ hv => ?_, fun u => ?_⟩
  · have hE' := hσ.tendsto_atTop.eventually hE
    have heq : liminf (fun k => integralFunctional (fSeq' (σ k)) U (v k).val.2) atTop =
        liminf (fun k => integralFunctional (fSeq (σ k)) U (v k).val.2) atTop :=
      liminf_congr (hE'.mono fun k hk => hk _)
    rw [heq]
    exact h.1 u v σ hσ hv
  · obtain ⟨v, hv, hle⟩ := h.2 u
    refine ⟨v, hv, ?_⟩
    have heq : limsup (fun k => integralFunctional (fSeq' k) U (v k).val.2) atTop =
        limsup (fun k => integralFunctional (fSeq k) U (v k).val.2) atTop :=
      limsup_congr (hE.mono fun k hk => hk _)
    rw [heq]
    exact hle

/-- `Γ`-convergence only depends on the tail of the sequence of densities. -/
theorem GammaConvergesOn.of_eventually_eq
    {fSeq fSeq' : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hE : ∀ᶠ k in atTop, fSeq' k = fSeq k)
    (h : GammaConvergesOn p U fSeq f) : GammaConvergesOn p U fSeq' f :=
  h.of_eventually_functional_eq (hE.mono fun k hk G => by rw [hk])

/-- Uniqueness of the `Γ`-limit: two `Γ`-limits of the same sequence have the same functional
on every Sobolev map. -/
theorem GammaConvergesOn.limit_unique
    {fSeq : ℕ → Vec n → Mat m n → ℝ} {f g : Vec n → Mat m n → ℝ}
    (hf : GammaConvergesOn p U fSeq f) (hg : GammaConvergesOn p U fSeq g)
    (u : SobolevPair m n U p) :
    integralFunctional f U u.val.2 = integralFunctional g U u.val.2 := by
  have key : ∀ {f g : Vec n → Mat m n → ℝ}, GammaConvergesOn p U fSeq f →
      GammaConvergesOn p U fSeq g →
      integralFunctional f U u.val.2 ≤ integralFunctional g U u.val.2 := by
    intro f g hf hg
    obtain ⟨v, hv, hle⟩ := hg.2 u
    have h1 := hf.1 u v id strictMono_id hv
    exact h1.trans ((liminf_le_limsup (f := atTop)
      (u := fun k => integralFunctional (fSeq k) U (v k).val.2)).trans hle)
  exact le_antisymm (key hf hg) (key hg hf)

/-- Densities that agree almost everywhere on `U` give the same functional on `U`. -/
theorem integralFunctional_congr_ae {f g : Vec n → Mat m n → ℝ}
    (hfg : ∀ᵐ x ∂volume.restrict U, ∀ ξ, f x ξ = g x ξ) (G : Vec n → Mat m n) :
    integralFunctional f U G = integralFunctional g U G := by
  unfold integralFunctional
  exact lintegral_congr_ae (hfg.mono fun x hx => by simp only [hx])

/-- The `Γ`-limit may be replaced by a density that agrees with it almost everywhere on `U`. -/
theorem GammaConvergesOn.congr_limit
    {fSeq : ℕ → Vec n → Mat m n → ℝ} {f g : Vec n → Mat m n → ℝ}
    (hfg : ∀ᵐ x ∂volume.restrict U, ∀ ξ, f x ξ = g x ξ)
    (h : GammaConvergesOn p U fSeq f) : GammaConvergesOn p U fSeq g := by
  refine ⟨fun u v σ hσ hv => ?_, fun u => ?_⟩
  · rw [← integralFunctional_congr_ae hfg]
    exact h.1 u v σ hσ hv
  · obtain ⟨v, hv, hle⟩ := h.2 u
    exact ⟨v, hv, by rwa [← integralFunctional_congr_ae hfg]⟩

end Gamma

/-- An almost-everywhere statement on `Ω` holds almost everywhere on any subset `A ⊆ Ω`. -/
theorem ae_restrict_of_subset {n : ℕ} {P : Vec n → Prop} {A Ω : Set (Vec n)} (hA : A ⊆ Ω)
    (h : ∀ᵐ x ∂volume.restrict Ω, P x) : ∀ᵐ x ∂volume.restrict A, P x :=
  ae_restrict_of_ae_restrict_of_subset hA h

/-! ## 2. Affine test maps -/

section Affine

variable {m n : ℕ}

/-- On a bounded set, affine maps lie in `L^p`. -/
theorem memLp_affine_of_isBounded {U : Set (Vec n)} (hU : Bornology.IsBounded U)
    (p : ℝ≥0∞) (c : Vec n) :
    MemLp (fun x : Vec n => ∑ i, c i * x i) p (volume.restrict U) := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall (0 : Vec n)
  have hfin : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Vec n) R)) :=
    isFiniteMeasure_restrict.mpr (Metric.isBounded_closedBall.measure_lt_top).ne
  have hcont : Continuous (fun x : Vec n => ∑ i, c i * x i) := by fun_prop
  have hball : MemLp (fun x : Vec n => ∑ i, c i * x i) p
      (volume.restrict (Metric.closedBall (0 : Vec n) R)) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable (∑ i, |c i| * R) ?_
    refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    have h2 : ‖x‖ ≤ R := by simpa using hx
    rw [← Real.norm_eq_abs]
    exact h1.trans h2
  exact hball.mono_measure (Measure.restrict_mono hR le_rfl)

/-- The weak gradient of a linear function on any set is its (constant) coefficient vector. -/
theorem hasWeakGradientOn_linear (U : Set (Vec n)) (c : Vec n) :
    HasWeakGradientOn U (fun x : Vec n => ∑ i, c i * x i) (fun _ => c) := by
  have hf : ContDiff ℝ 1 (fun y : Vec n => ∑ i, c i * y i) := by fun_prop
  have h := GClosure.Homogenization.HasWeakGradientOn.of_contDiff (U := U) hf
  have hd : ∀ y, HasFDerivAt (fun y : Vec n => ∑ i, c i * y i)
      (∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) y := by
    intro y
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact (hasFDerivAt_apply i y).const_mul (c i)
  have heq : (fun (x : Vec n) (j : Fin n) =>
      (fderiv ℝ (fun y : Vec n => ∑ i, c i * y i) x) (basisVec j)) = fun _ => c := by
    funext x j
    rw [(hd x).fderiv]
    simp [basisVec, Pi.single_apply]
  rw [heq] at h
  exact h

/-- The affine map `x ↦ ξ x` as a Sobolev pair on a bounded set `U`. -/
noncomputable def affinePair (p : ℝ≥0∞) {U : Set (Vec n)} (hU : Bornology.IsBounded U)
    (ξ : Mat m n) : SobolevPair m n U p :=
  ⟨(fun x a => ∑ i, ξ a i * x i, fun _ => ξ),
    fun a => memLp_affine_of_isBounded hU p (fun i => ξ a i),
    fun a i => by
      have : IsFiniteMeasure (volume.restrict U) :=
        isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
      exact memLp_const (ξ a i),
    fun a => hasWeakGradientOn_linear U (fun i => ξ a i)⟩

@[simp] theorem affinePair_val_fst (p : ℝ≥0∞) {U : Set (Vec n)} (hU : Bornology.IsBounded U)
    (ξ : Mat m n) : (affinePair p hU ξ).val.1 = fun x a => ∑ i, ξ a i * x i := rfl

@[simp] theorem affinePair_val_snd (p : ℝ≥0∞) {U : Set (Vec n)} (hU : Bornology.IsBounded U)
    (ξ : Mat m n) : (affinePair p hU ξ).val.2 = fun _ => ξ := rfl

/-- The functional of the affine map `x ↦ ξ x`. -/
@[simp] theorem integralFunctional_affinePair (p : ℝ≥0∞) {U : Set (Vec n)}
    (hU : Bornology.IsBounded U) (f : Vec n → Mat m n → ℝ) (ξ : Mat m n) :
    integralFunctional f U (affinePair p hU ξ).val.2 = ∫⁻ x in U, ENNReal.ofReal (f x ξ) := rfl

/-- Two `Γ`-limits of the same sequence on a bounded set have the same integrals on affine
maps. -/
theorem GammaConvergesOn.lintegral_eq_of_limits {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec n)}
    (hU : Bornology.IsBounded U) {fSeq : ℕ → Vec n → Mat m n → ℝ} {f g : Vec n → Mat m n → ℝ}
    (hf : GammaConvergesOn p U fSeq f) (hg : GammaConvergesOn p U fSeq g) (ξ : Mat m n) :
    ∫⁻ x in U, ENNReal.ofReal (f x ξ) = ∫⁻ x in U, ENNReal.ofReal (g x ξ) :=
  hf.limit_unique hg (affinePair p hU ξ)

end Affine

/-! ## 3. The class `𝓕(α, p, Ω)` -/

section GrowthClass

variable {m n N : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}

/-- Mixtures of constituents in `𝓕(α, p)` with a measurable phase map are in `𝓕(α, p, Ω)`. -/
theorem inGrowthClassOn_mixtureDensity {W : Fin N → Mat m n → ℝ} {χ : Vec n → Fin N}
    (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) (hχ : Measurable χ) (Ω : Set (Vec n)) :
    InGrowthClassOn p α₁ α₂ α₃ Ω (mixtureDensity W χ) := by
  refine ⟨fun A => ?_, Filter.Eventually.of_forall fun x => hW (χ x)⟩
  have hm : Measurable (fun i : Fin N => W i A) := measurable_of_countable _
  exact (hm.comp hχ).aemeasurable

/-- `𝓕(α, p, Ω)` is stable under restriction to subsets. -/
theorem InGrowthClassOn.mono {Ω A : Set (Vec n)} {f : Vec n → Mat m n → ℝ}
    (h : InGrowthClassOn p α₁ α₂ α₃ Ω f) (hA : A ⊆ Ω) : InGrowthClassOn p α₁ α₂ α₃ A f :=
  ⟨fun B => (h.1 B).mono_measure (Measure.restrict_mono hA le_rfl),
    ae_restrict_of_ae_restrict_of_subset hA h.2⟩

/-- Homogeneous densities in `𝓕(α, p)` are in `𝓕(α, p, Ω)`. -/
theorem inGrowthClassOn_const {V : Mat m n → ℝ} (hV : InGrowthClass p α₁ α₂ α₃ V)
    (Ω : Set (Vec n)) : InGrowthClassOn p α₁ α₂ α₃ Ω (fun _ => V) :=
  ⟨fun _ => aemeasurable_const, Filter.Eventually.of_forall fun _ => hV⟩

/-- Pointwise bounds for densities in `𝓕(α, p, Ω)`. -/
theorem InGrowthClassOn.ae_bounds {Ω : Set (Vec n)} {f : Vec n → Mat m n → ℝ}
    (h : InGrowthClassOn p α₁ α₂ α₃ Ω f) (ξ : Mat m n) :
    ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x ξ ∧ f x ξ ≤ α₃ * (1 + matNorm ξ ^ p.toReal) :=
  h.2.mono fun _ hx => ⟨(hx.2.2.2.2 ξ).1, (hx.2.2.2.2 ξ).2.2⟩

/-- Measurability of the integrand of a density in `𝓕(α, p, Ω)` at a fixed matrix. -/
theorem InGrowthClassOn.aemeasurable_ofReal {Ω : Set (Vec n)} {f : Vec n → Mat m n → ℝ}
    (h : InGrowthClassOn p α₁ α₂ α₃ Ω f) (ξ : Mat m n) :
    AEMeasurable (fun x => ENNReal.ofReal (f x ξ)) (volume.restrict Ω) :=
  (h.1 ξ).ennreal_ofReal

/-- On a set of finite measure, the energy of a constant gradient is finite. -/
theorem InGrowthClassOn.lintegral_lt_top {Ω : Set (Vec n)} {f : Vec n → Mat m n → ℝ}
    (h : InGrowthClassOn p α₁ α₂ α₃ Ω f) (hΩ : volume Ω < ⊤) (ξ : Mat m n) :
    ∫⁻ x in Ω, ENNReal.ofReal (f x ξ) < ⊤ := by
  calc ∫⁻ x in Ω, ENNReal.ofReal (f x ξ)
      ≤ ∫⁻ _ in Ω, ENNReal.ofReal (α₃ * (1 + matNorm ξ ^ p.toReal)) :=
        lintegral_mono_ae ((h.ae_bounds ξ).mono fun _ hx => ENNReal.ofReal_le_ofReal hx.2)
    _ = ENNReal.ofReal (α₃ * (1 + matNorm ξ ^ p.toReal)) * volume Ω := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ

end GrowthClass

/-! ## 4. Open boxes -/

section Box

variable {n : ℕ}

theorem openBox_eq_pi (a b : Vec n) :
    openBox a b = Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)) := by
  ext x; simp [openBox]

theorem isOpen_openBox (a b : Vec n) : IsOpen (openBox a b) := by
  rw [openBox_eq_pi]; exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem measurableSet_openBox (a b : Vec n) : MeasurableSet (openBox a b) := by
  rw [openBox_eq_pi]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem isBounded_openBox (a b : Vec n) : Bornology.IsBounded (openBox a b) :=
  (Metric.isBounded_Icc a b).subset fun _ hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩

theorem volume_openBox (a b : Vec n) :
    volume (openBox a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [openBox_eq_pi, Real.volume_pi_Ioo]

/-- An open box with `a < b` componentwise is an `IsOpenBox`. -/
theorem isOpenBox_openBox {a b : Vec n} (hab : ∀ i, a i < b i) : IsOpenBox (openBox a b) :=
  ⟨a, b, hab, rfl⟩

/-- The unit cube is an open box. -/
theorem isOpenBox_supercellOpen (n : ℕ) : IsOpenBox (supercellOpen n 1) :=
  ⟨0, 1, fun _ => zero_lt_one, by ext x; simp [supercellOpen, openBox]⟩

namespace IsOpenBox

variable {U : Set (Vec n)}

theorem isOpen (h : IsOpenBox U) : IsOpen U := by
  obtain ⟨a, b, -, rfl⟩ := h; exact isOpen_openBox a b

theorem measurableSet (h : IsOpenBox U) : MeasurableSet U := by
  obtain ⟨a, b, -, rfl⟩ := h; exact measurableSet_openBox a b

theorem isBounded (h : IsOpenBox U) : Bornology.IsBounded U := by
  obtain ⟨a, b, -, rfl⟩ := h; exact isBounded_openBox a b

theorem nonempty (h : IsOpenBox U) : U.Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := h
  refine ⟨fun i => (a i + b i) / 2, fun i => ⟨?_, ?_⟩⟩ <;> linarith [hab i]

theorem volume_lt_top (h : IsOpenBox U) : volume U < ⊤ :=
  h.isBounded.measure_lt_top

theorem volume_pos (h : IsOpenBox U) : 0 < volume U := by
  obtain ⟨a, b, hab, rfl⟩ := h
  rw [volume_openBox, CanonicallyOrderedAdd.prod_pos]
  exact fun i _ => ENNReal.ofReal_pos.2 (sub_pos.2 (hab i))

theorem volume_ne_zero (h : IsOpenBox U) : volume U ≠ 0 := h.volume_pos.ne'

theorem volume_ne_top (h : IsOpenBox U) : volume U ≠ ⊤ := h.volume_lt_top.ne

end IsOpenBox

end Box

end GClosure.Registry
