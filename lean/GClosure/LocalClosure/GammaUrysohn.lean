module

public import GClosure.LocalClosure.Literature
public import GClosure.LocalClosure.Inclusion
public import GClosure.Homogenization.WeakConvergenceCriterion
public import GClosure.Homogenization.WeakSobolevComparison
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-!
# Urysohn property of sequential `Γ`-convergence

* Section 1 (functional analysis): weakly convergent sequences are bounded
  (`exists_norm_le_of_tendsto_weakSpace`); bounded sequences converging against a dense sequence of
  functionals converge weakly (`tendsto_weakSpace_of_bounded_of_denseRange`); the dual of
  `Lᵖ(μ)` (`1 < p < ∞`, `μ` finite and separable) and hence of `SobolevLpData m n U p` (`U`
  bounded) is separable (`separableSpace_strongDual_sobolevLpData`).
* Section 2: abstract subsequence principles for `liminf` (`le_liminf_of_forall_subseq`) and for
  recovery sequences with a uniform norm bound (`exists_recovery_of_forall_subseq`).
* Section 3: the `Γ`-liminf half of the Urysohn property in full generality
  (`gammaLiminf_of_forall_subseq`) and the Urysohn property under a uniform bound on the recovery
  sequences of the subsequences (`gammaConvergesOn_of_forall_subseq_of_bounded`).

The uniform bound cannot be dropped by the abstract argument alone: for arbitrary functionals on
a Hilbert space the Urysohn property of sequential weak `Γ`-convergence fails (the norm of the
recovery sequences of the subsequences may be forced to be non-uniform). Whether the
Urysohn property holds for integral functionals with arbitrary densities is not settled here;
for densities of the growth class it is proved in `UrysohnClass.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 1. Abstract functional analysis -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A weakly convergent sequence in a normed space is norm-bounded (Banach–Steinhaus applied in
the dual space, which is always complete). -/
theorem exists_norm_le_of_tendsto_weakSpace {x : ℕ → E} {x₀ : E}
    (hx : Tendsto (fun k => toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    ∃ R, ∀ k, ‖x k‖ ≤ R := by
  have hℓ := GClosure.Homogenization.Variational.tendsto_toWeakSpace_iff.mp hx
  let g : ℕ → StrongDual ℝ (StrongDual ℝ E) := fun k => NormedSpace.inclusionInDoubleDual ℝ E (x k)
  have hpt : ∀ ℓ : StrongDual ℝ E, ∃ C, ∀ k, ‖g k ℓ‖ ≤ C := by
    intro ℓ
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto (fun k => ℓ (x k)) (hℓ ℓ))
    exact ⟨C, fun k => hC _ ⟨k, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨C, fun k => ?_⟩
  have := (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).norm_map (x k)
  rw [← this]
  exact hC k

/-- **Weak convergence from a dense countable family of functionals**: a norm-bounded sequence
which converges against every member of a family with dense range in the dual converges
weakly. -/
theorem tendsto_weakSpace_of_bounded_of_denseRange {D : ℕ → StrongDual ℝ E}
    (hD : DenseRange D) {x : ℕ → E} {x₀ : E} {R : ℝ} (hR : ∀ k, ‖x k‖ ≤ R)
    (hconv : ∀ i, Tendsto (fun k => D i (x k)) atTop (𝓝 (D i x₀))) :
    Tendsto (fun k => toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E x₀)) := by
  rw [GClosure.Homogenization.Variational.tendsto_toWeakSpace_iff]
  intro ℓ
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M := max R ‖x₀‖ with hM
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hM0 : 0 ≤ M := le_max_of_le_left hR0
  set η := ε / (3 * (M + 1)) with hη
  have hηpos : 0 < η := div_pos hε (by positivity)
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hD ℓ η hηpos
  rw [dist_eq_norm] at hi
  have hbd : ∀ y : E, ‖y‖ ≤ M → |ℓ y - D i y| ≤ η * M := by
    intro y hy
    have h1 : ‖(ℓ - D i) y‖ ≤ ‖ℓ - D i‖ * ‖y‖ := (ℓ - D i).le_opNorm y
    rw [sub_apply, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul hi.le hy (norm_nonneg _) hηpos.le)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv i) (ε / 3) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hbd (x k) ((hR k).trans (le_max_left _ _))
  have h0 := hbd x₀ (le_max_right _ _)
  have h2 := hN k hk
  rw [Real.dist_eq] at h2 ⊢
  have hηM : η * M < ε / 3 := by
    have : η * M = ε / 3 * (M / (M + 1)) := by rw [hη]; field_simp
    rw [this]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  calc |ℓ (x k) - ℓ x₀|
      = |(ℓ (x k) - D i (x k)) + (D i (x k) - D i x₀) - (ℓ x₀ - D i x₀)| := by ring_nf
    _ ≤ |ℓ (x k) - D i (x k)| + |D i (x k) - D i x₀| + |ℓ x₀ - D i x₀| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- The dual of a product is separable if the duals of the factors are. -/
theorem separableSpace_strongDual_prod {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ A)]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ B)] :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (A × B)) :=
  (ContinuousLinearMap.coprodEquivL (S := ℝ) (𝕜 := ℝ) (E := A) (F := B) (G := ℝ)).surjective
    |>.denseRange.separableSpace (ContinuousLinearMap.coprodEquivL _).continuous

/-- The dual of a finite power is separable if the dual of the factor is. -/
theorem separableSpace_strongDual_pi {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ A)] :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (ι → A)) := by
  let Φ : (ι → StrongDual ℝ A) → StrongDual ℝ (ι → A) := fun ℓ =>
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => A) i).precomp ℝ (ℓ i)
  have hcont : Continuous Φ := continuous_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => A) i).precomp ℝ).continuous.comp
      (continuous_apply i)
  have hsurj : Function.Surjective Φ := by
    intro L
    refine ⟨fun i => L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => A) i), ?_⟩
    ext v
    simp only [Φ, sum_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    exact ContinuousLinearMap.sum_comp_single (L := L) (v := v)
  exact hsurj.denseRange.separableSpace hcont

/-- **Separability of the dual of `Lᵖ(μ)`**, `1 < p < ∞`, `μ` finite and separable: every
functional is integration against an `L^q` function (`apply_toLp_eq_integral_rnDeriv`), so the
dual is a continuous image of the separable space `L^q(μ)`. -/
theorem separableSpace_strongDual_Lp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [MeasureTheory.IsSeparable μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (Lp ℝ p μ)) := by
  set q := p.toReal.conjExponent with hq_def
  have hp1 : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
    simpa using this
  have hpq : p.toReal.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  set Q := ENNReal.ofReal q with hQ_def
  have hpQ : ENNReal.HolderConjugate p Q := by
    have := hpq.ennrealOfReal
    rwa [ENNReal.ofReal_toReal hp_top] at this
  have : ENNReal.HolderConjugate Q p := ENNReal.HolderConjugate.symm
  have : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  have : Fact (Q ≠ ⊤) := ⟨ENNReal.ofReal_ne_top⟩
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let T : Lp ℝ Q μ →L[ℝ] StrongDual ℝ (Lp ℝ p μ) := B.lpPairing μ Q p
  have hsurj : Function.Surjective T := by
    intro ℓ
    set w := (GClosure.Homogenization.Variational.signedMeasureOfLpDual μ hp_top ℓ).rnDeriv μ
    have hw : MemLp w Q μ :=
      GClosure.Homogenization.Variational.memLp_rnDeriv_signedMeasureOfLpDual μ hp_top hpq ℓ
    refine ⟨hw.toLp w, ?_⟩
    ext g
    have hrep := GClosure.Homogenization.Variational.apply_toLp_eq_integral_rnDeriv μ hp_top
      hpq ℓ (Lp.memLp g)
    rw [Lp.toLp_coeFn] at hrep
    rw [ContinuousLinearMap.lpPairing_eq_integral, hrep]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with x hx
    simp [B, hx, w, mul_comm]
  exact hsurj.denseRange.separableSpace T.continuous

/-- The dual of `SobolevLpData m n U p` is separable for `U` bounded and `1 < p < ∞`. -/
theorem separableSpace_strongDual_sobolevLpData {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (hU : Bornology.IsBounded U) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (SobolevLpData m n U p)) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  have := separableSpace_strongDual_Lp (volume.restrict U) hp hp_top
  have : TopologicalSpace.SeparableSpace
      (StrongDual ℝ (Fin n → Lp ℝ p (volume.restrict U))) := separableSpace_strongDual_pi
  have : TopologicalSpace.SeparableSpace
      (StrongDual ℝ (Fin m → Fin n → Lp ℝ p (volume.restrict U))) := separableSpace_strongDual_pi
  have : TopologicalSpace.SeparableSpace
      (StrongDual ℝ (Fin m → Lp ℝ p (volume.restrict U))) := separableSpace_strongDual_pi
  exact separableSpace_strongDual_prod

end Abstract

/-! ## 2. Abstract subsequence principles -/

/-- **Urysohn property of the lower limit**: if every subsequence has a further subsequence whose
`liminf` is at least `c`, then `c ≤ liminf`. -/
theorem le_liminf_of_forall_subseq {a : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ ρ : ℕ → ℕ, StrictMono ρ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      c ≤ liminf (fun k => a (ρ (τ k))) atTop) :
    c ≤ liminf a atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have hfreq : ∃ᶠ k in atTop, a k < b := frequently_lt_of_liminf_lt (by isBoundedDefault) hb1
  obtain ⟨ρ, hρ, hρb⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨τ, hτ, hc⟩ := h ρ hρ
  have : liminf (fun k => a (ρ (τ k))) atTop ≤ b :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun k => (hρb (τ k)).le)
  exact absurd (hc.trans this) (not_le.mpr hb2)

section AbstractRecovery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Abstract recovery sequences from subsequences, with a uniform bound.** Let `D` be a sequence
with dense range in the dual of `E`, `d : X → E`, and `F k : X → ℝ≥0∞`. If every subsequence
`σ` has a further subsequence `σ ∘ τ` admitting a sequence `w k` weakly converging to `d u`,
bounded in norm by a constant `R` independent of `σ`, with `limsup F (σ (τ k)) (w k) ≤ c`,
then the full sequence admits such a sequence. -/
theorem exists_recovery_of_forall_subseq {X : Type*} {D : ℕ → StrongDual ℝ E}
    (hD : DenseRange D) (d : X → E) (F : ℕ → X → ℝ≥0∞) (u : X) (c : ℝ≥0∞) (R : ℝ)
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ w : ℕ → X,
      Tendsto (fun k => toWeakSpace ℝ E (d (w k))) atTop (𝓝 (toWeakSpace ℝ E (d u))) ∧
      (∀ k, ‖d (w k)‖ ≤ R) ∧ limsup (fun k => F (σ (τ k)) (w k)) atTop ≤ c) :
    ∃ v : ℕ → X,
      Tendsto (fun k => toWeakSpace ℝ E (d (v k))) atTop (𝓝 (toWeakSpace ℝ E (d u))) ∧
      (∀ k, ‖d (v k)‖ ≤ max R ‖d u‖) ∧ limsup (fun k => F k (v k)) atTop ≤ c := by
  rcases eq_or_ne c ⊤ with hc | hc
  · exact ⟨fun _ => u, tendsto_const_nhds, fun _ => le_max_right _ _, hc ▸ le_top⟩
  set ε : ℕ → ℝ≥0∞ := fun r => ((r : ℝ≥0∞) + 1)⁻¹ with hε_def
  have hε0 : ∀ r, ε r ≠ 0 := fun r => ENNReal.inv_ne_zero.mpr (by simp)
  let Adm : ℕ → Set X := fun r =>
    {x | ‖d x‖ ≤ R ∧ ∀ i ≤ r, |D i (d x) - D i (d u)| ≤ 1 / ((r : ℝ) + 1)}
  have hstep : ∀ r, ∀ᶠ k in atTop, ∃ x ∈ Adm r, F k x < c + ε r := by
    intro r
    by_contra hne
    rw [not_eventually] at hne
    simp only [not_exists, not_and, not_lt] at hne
    obtain ⟨ρ, hρ, hρP⟩ := extraction_of_frequently_atTop hne
    obtain ⟨τ, -, w, hw, hwR, hlim⟩ := h ρ hρ
    have hℓ := GClosure.Homogenization.Variational.tendsto_toWeakSpace_iff.mp hw
    have hev : ∀ᶠ k in atTop, w k ∈ Adm r := by
      have hall : ∀ i ∈ Finset.range (r + 1), ∀ᶠ k in atTop,
          |D i (d (w k)) - D i (d u)| ≤ 1 / ((r : ℝ) + 1) := by
        intro i _
        have := (Metric.tendsto_nhds.mp (hℓ (D i))) (1 / ((r : ℝ) + 1)) (by positivity)
        filter_upwards [this] with k hk
        rw [Real.dist_eq] at hk
        exact hk.le
      filter_upwards [(Filter.eventually_all_finset _).mpr hall] with k hk
      exact ⟨hwR k, fun i hi => hk i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
    have hge : c + ε r ≤ limsup (fun k => F (ρ (τ k)) (w k)) atTop :=
      le_limsup_of_frequently_le' (hev.mono fun k hk => hρP (τ k) (w k) hk).frequently
    exact absurd (hge.trans hlim) (not_le.mpr (ENNReal.lt_add_right hc (hε0 r)))
  choose N hN using fun r => eventually_atTop.mp (hstep r)
  let K : ℕ → ℕ := fun r => (Finset.range (r + 1)).sup N + r
  have hNK : ∀ i r, i ≤ r → N i ≤ K r := fun i r hir =>
    (Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hir))).trans
      (Nat.le_add_right _ _)
  have hKr : ∀ r, r ≤ K r := fun r => Nat.le_add_left _ _
  have hKmono : Monotone K := by
    intro a b hab
    exact Nat.add_le_add (Finset.sup_mono (Finset.range_mono (by omega))) hab
  let rk : ℕ → ℕ := fun k => Nat.findGreatest (fun r => K r ≤ k) k
  have hrk_spec : ∀ k, K 0 ≤ k → K (rk k) ≤ k := fun k hk =>
    Nat.findGreatest_spec (P := fun r => K r ≤ k) (Nat.zero_le k) hk
  have hrk_ge : ∀ r k, K r ≤ k → r ≤ rk k := fun r k hk =>
    Nat.le_findGreatest ((hKr r).trans hk) hk
  let sel : ℕ → ℕ → X := fun r k => if hk : N r ≤ k then (hN r k hk).choose else u
  let v : ℕ → X := fun k => if K (rk k) ≤ k then sel (rk k) k else u
  have hv_good : ∀ k, K 0 ≤ k → v k ∈ Adm (rk k) ∧ F k (v k) < c + ε (rk k) := by
    intro k hk
    have h1 := hrk_spec k hk
    have h2 : N (rk k) ≤ k := (hNK _ _ le_rfl).trans h1
    simp only [v, h1, sel, h2, ite_true, dite_true]
    exact (hN (rk k) k h2).choose_spec
  have hv_norm : ∀ k, ‖d (v k)‖ ≤ max R ‖d u‖ := by
    intro k
    by_cases hk : K 0 ≤ k
    · exact (hv_good k hk).1.1.trans (le_max_left _ _)
    · have : ¬ K (rk k) ≤ k := fun h' => hk ((hKmono (Nat.zero_le _)).trans h')
      simp only [v, this, ite_false]
      exact le_max_right _ _
  refine ⟨v, ?_, hv_norm, ?_⟩
  · refine tendsto_weakSpace_of_bounded_of_denseRange hD hv_norm fun i => ?_
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨r₀, hr₀⟩ := exists_nat_one_div_lt hδ
    refine ⟨K (max i r₀), fun k hk => ?_⟩
    have hk0 : K 0 ≤ k := (hKmono (Nat.zero_le _)).trans hk
    have hge := hrk_ge _ _ hk
    have hadm := (hv_good k hk0).1.2 i ((le_max_left _ _).trans hge)
    have hr : (r₀ : ℝ) + 1 ≤ (rk k : ℝ) + 1 := by
      have : r₀ ≤ rk k := (le_max_right _ _).trans hge
      exact_mod_cast Nat.add_le_add_right this 1
    rw [Real.dist_eq]
    calc |D i (d (v k)) - D i (d u)| ≤ 1 / ((rk k : ℝ) + 1) := hadm
      _ ≤ 1 / ((r₀ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hr
      _ < δ := hr₀
  · refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨r₀, hr₀⟩ := ENNReal.exists_inv_nat_lt (a := (η : ℝ≥0∞)) (by simpa using hη.ne')
    refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop (K r₀)] with k hk
    have hk0 : K 0 ≤ k := (hKmono (Nat.zero_le _)).trans hk
    have hge := hrk_ge _ _ hk
    refine (hv_good k hk0).2.le.trans (add_le_add le_rfl ?_)
    calc ε (rk k) ≤ ε r₀ := by
          simp only [hε_def]
          exact ENNReal.inv_le_inv.mpr (by gcongr)
      _ ≤ (r₀ : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr le_self_add
      _ ≤ η := hr₀.le

end AbstractRecovery

/-! ## 3. Sequential `Γ`-convergence -/

section Gamma

variable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec n)}

/-- Subsequences of weakly convergent sequences converge weakly. -/
theorem SobolevWeaklyConverges.comp_strictMono {v : ℕ → SobolevPair m n U p}
    {u : SobolevPair m n U p} (hv : SobolevWeaklyConverges v u) {ρ : ℕ → ℕ}
    (hρ : StrictMono ρ) : SobolevWeaklyConverges (fun k => v (ρ k)) u :=
  hv.comp hρ.tendsto_atTop

/-- **Urysohn property, lower bound half** (no assumption on `p`, `U`, or the densities): if
every subsequence of `fSeq` has a further subsequence `Γ`-converging to `f` on `U`, then the
`Γ`-liminf inequality of `GammaConvergesOn p U fSeq f` holds. -/
theorem gammaLiminf_of_forall_subseq {fSeq : ℕ → Vec n → Mat m n → ℝ}
    {f : Vec n → Mat m n → ℝ}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      GammaConvergesOn p U (fun k => fSeq (σ (τ k))) f) :
    ∀ (u : SobolevPair m n U p) (v : ℕ → SobolevPair m n U p) (σ : ℕ → ℕ), StrictMono σ →
      SobolevWeaklyConverges v u →
      integralFunctional f U u.val.2 ≤
        Filter.liminf (fun k => integralFunctional (fSeq (σ k)) U (v k).val.2) Filter.atTop := by
  intro u v σ hσ hv
  refine le_liminf_of_forall_subseq fun ρ hρ => ?_
  obtain ⟨τ, hτ, hΓ⟩ := h (fun k => σ (ρ k)) (hσ.comp hρ)
  exact ⟨τ, hτ, hΓ.1 u (fun k => v (ρ (τ k))) id strictMono_id
    (hv.comp_strictMono (hρ.comp hτ))⟩

/-- **Urysohn property of `Γ`-convergence with uniformly bounded recovery sequences**,
`1 < p < ∞`, `U` bounded. Assume that every subsequence of `fSeq` has a further subsequence
`Γ`-converging to `f` on `U`, and that for every `u` the recovery sequences along these
subsequences can be taken bounded in `W^{1,p}(U)` by a constant `R` depending on `u` but not on
the subsequence. Then the whole sequence `Γ`-converges to `f` on `U`.

(The uniform bound is used to stay inside a ball of `W^{1,p}(U)`, on which the weak topology is
metrizable since the dual of `SobolevLpData m n U p` is separable.) -/
theorem gammaConvergesOn_of_forall_subseq_of_bounded (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hU : Bornology.IsBounded U) {fSeq : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hsub : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      GammaConvergesOn p U (fun k => fSeq (σ (τ k))) f)
    (hbdd : ∀ u : SobolevPair m n U p, ∃ R : ℝ, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ w : ℕ → SobolevPair m n U p,
        SobolevWeaklyConverges w u ∧ (∀ k, ‖(w k).lpData‖ ≤ R) ∧
        Filter.limsup (fun k => integralFunctional (fSeq (σ (τ k))) U (w k).val.2)
          Filter.atTop ≤ integralFunctional f U u.val.2) :
    GammaConvergesOn p U fSeq f := by
  refine ⟨gammaLiminf_of_forall_subseq hsub, fun u => ?_⟩
  have := separableSpace_strongDual_sobolevLpData (m := m) hp hp_top hU
  obtain ⟨R, hR⟩ := hbdd u
  obtain ⟨v, hv, -, hlim⟩ := exists_recovery_of_forall_subseq
    (TopologicalSpace.denseRange_denseSeq (StrongDual ℝ (SobolevLpData m n U p)))
    (fun x : SobolevPair m n U p => x.lpData)
    (fun k x => integralFunctional (fSeq k) U x.val.2) u (integralFunctional f U u.val.2) R hR
  exact ⟨v, hv, hlim⟩

/-- Every weakly convergent sequence of Sobolev pairs is bounded in `W^{1,p}`. -/
theorem SobolevWeaklyConverges.exists_bound {v : ℕ → SobolevPair m n U p}
    {u : SobolevPair m n U p} (hv : SobolevWeaklyConverges v u) :
    ∃ R, ∀ k, ‖(v k).lpData‖ ≤ R :=
  exists_norm_le_of_tendsto_weakSpace hv

end Gamma

end GClosure.Registry
