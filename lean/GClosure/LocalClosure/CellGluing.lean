module

public import GClosure.LocalClosure.EffectiveQuasiconvexity
public import GClosure.LocalClosure.Literature
public import GClosure.LocalClosure.LiteratureLocal
public import GClosure.LocalClosure.StrongRecovery
public import GClosure.LocalClosure.Localization
public import GClosure.LocalClosure.GammaBasics
public import GClosure.LocalClosure.BoxIdentification
public import GClosure.LocalClosure.Inclusion

@[expose] public section

/-!
# Gluing finitely many local realizations on disjoint cells

The gluing step in the proof of (ii) ⇒ (i) of Theorem 1.1 of `G_closure.tex` (Step 4 of the proof:
"For fixed ℓ … Combine these finitely many sequences …"). The only literature
hypothesis is `LocalizedGammaCompactnessStrong`.

Deviation from the paper: on the part of `Ω` not covered by the cells we put a fixed pure phase
`i₀` and take the localized `Γ`-limit of a subsequence (compactness), instead of the relaxation
theorem for a pure phase.

* `cellGlue`: gluing of finitely many maps on cells, with a default off the cells;
* `setIntegral_eq_sum_cells`: splitting of an integral over `Ω` along the cells;
* `exists_glued_realization`: the gluing theorem.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 1. Gluing of maps on finitely many cells -/

section Glue

variable {n : ℕ} {α : Type*} {R : ℕ} {B : ℕ → Set (Vec n)}

open scoped Classical in
/-- The map equal to `g r` on the cell `B r` (`r < R`; the first such `r`) and to `d` off the
cells. -/
noncomputable def cellGlue (R : ℕ) (B : ℕ → Set (Vec n)) (g : ℕ → Vec n → α) (d : Vec n → α)
    (x : Vec n) : α :=
  if h : ∃ r, r < R ∧ x ∈ B r then g (Classical.choose h) x else d x

theorem cellGlue_eq_of_mem (hdisj : ∀ r < R, ∀ r' < R, r ≠ r' → Disjoint (B r) (B r'))
    (g : ℕ → Vec n → α) (d : Vec n → α) {r : ℕ} (hr : r < R) {x : Vec n} (hx : x ∈ B r) :
    cellGlue R B g d x = g r x := by
  have h : ∃ r, r < R ∧ x ∈ B r := ⟨r, hr, hx⟩
  have hs := Classical.choose_spec h
  have hfind : Classical.choose h = r := by
    by_contra hne
    exact (hdisj _ hs.1 r hr hne).ne_of_mem hs.2 hx rfl
  unfold cellGlue
  rw [dite_eq_left_of_eq_true (eq_true h), hfind]

theorem cellGlue_eq_of_notMem (g : ℕ → Vec n → α) (d : Vec n → α) {x : Vec n}
    (hx : ∀ r < R, x ∉ B r) : cellGlue R B g d x = d x := by
  unfold cellGlue
  have h : ¬ ∃ r, r < R ∧ x ∈ B r := fun ⟨r, hr, hxr⟩ => hx r hr hxr
  rw [dite_eq_right_of_eq_false (eq_false h)]

theorem measurable_cellGlue [MeasurableSpace α]
    (hdisj : ∀ r < R, ∀ r' < R, r ≠ r' → Disjoint (B r) (B r'))
    (hB : ∀ r, MeasurableSet (B r)) {g : ℕ → Vec n → α} {d : Vec n → α}
    (hg : ∀ r < R, Measurable (g r)) (hd : Measurable d) : Measurable (cellGlue R B g d) := by
  intro s hs
  have hU : MeasurableSet (⋃ r ∈ Finset.range R, B r) :=
    Finset.measurableSet_biUnion _ fun r _ => hB r
  have heq : cellGlue R B g d ⁻¹' s =
      (⋃ r ∈ Finset.range R, B r ∩ g r ⁻¹' s) ∪ ((⋃ r ∈ Finset.range R, B r)ᶜ ∩ d ⁻¹' s) := by
    ext x
    by_cases hx : ∃ r, r < R ∧ x ∈ B r
    · obtain ⟨r, hr, hxr⟩ := hx
      have hxU : x ∈ ⋃ r ∈ Finset.range R, B r :=
        mem_iUnion₂.2 ⟨r, Finset.mem_range.2 hr, hxr⟩
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff,
        cellGlue_eq_of_mem hdisj g d hr hxr]
      constructor
      · intro h
        exact Or.inl (mem_iUnion₂.2 ⟨r, Finset.mem_range.2 hr, hxr, h⟩)
      · rintro (h | ⟨h, _⟩)
        · obtain ⟨r', hr', hxr', h'⟩ := mem_iUnion₂.1 h
          have h' : g r' x ∈ s := h'
          rw [← cellGlue_eq_of_mem hdisj g d (Finset.mem_range.1 hr') hxr',
            cellGlue_eq_of_mem hdisj g d hr hxr] at h'
          exact h'
        · exact absurd hxU h
    · have hx' : ∀ r < R, x ∉ B r := fun r hr hxr => hx ⟨r, hr, hxr⟩
      have hxU : x ∉ ⋃ r ∈ Finset.range R, B r := by
        intro h
        obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 h
        exact hx' r (Finset.mem_range.1 hr) hxr
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff,
        cellGlue_eq_of_notMem g d hx']
      constructor
      · intro h
        exact Or.inr ⟨hxU, h⟩
      · rintro (h | ⟨_, h⟩)
        · obtain ⟨r', hr', hxr', _⟩ := mem_iUnion₂.1 h
          exact absurd hxr' (hx' r' (Finset.mem_range.1 hr'))
        · exact h
  rw [heq]
  exact (Finset.measurableSet_biUnion _ fun r hr =>
    (hB r).inter (hg r (Finset.mem_range.1 hr) hs)).union (hU.compl.inter (hd hs))

end Glue

/-! ## 2. Splitting an integral along the cells -/

/-- Splitting of an integral over `Ω` into the integrals over finitely many pairwise disjoint
measurable cells contained in `Ω` and over the rest of `Ω`. -/
theorem setIntegral_eq_sum_cells {n : ℕ} {R : ℕ} {B : ℕ → Set (Vec n)} {Ω : Set (Vec n)}
    (hΩ : MeasurableSet Ω) (hB : ∀ r, MeasurableSet (B r)) (hBΩ : ∀ r < R, B r ⊆ Ω)
    (hdisj : ∀ r < R, ∀ r' < R, r ≠ r' → Disjoint (B r) (B r')) {g : Vec n → ℝ}
    (hgB : ∀ r < R, IntegrableOn g (B r))
    (hgO : IntegrableOn g (Ω \ ⋃ r ∈ Finset.range R, B r)) :
    ∫ x in Ω, g x = (∑ r ∈ Finset.range R, ∫ x in B r, g x) +
      ∫ x in Ω \ ⋃ r ∈ Finset.range R, B r, g x := by
  have hUΩ : (⋃ r ∈ Finset.range R, B r) ⊆ Ω :=
    iUnion₂_subset fun r hr => hBΩ r (Finset.mem_range.1 hr)
  have hU : MeasurableSet (⋃ r ∈ Finset.range R, B r) :=
    Finset.measurableSet_biUnion _ fun r _ => hB r
  have hgU : IntegrableOn g (⋃ r ∈ Finset.range R, B r) :=
    integrableOn_finset_iUnion.2 fun r hr => hgB r (Finset.mem_range.1 hr)
  conv_lhs => rw [← union_sdiff_cancel hUΩ]
  rw [setIntegral_union disjoint_sdiff_right (hΩ.diff hU) hgU hgO,
    integral_biUnion_finset _ (fun r _ => hB r) ?_ (fun r hr => hgB r (Finset.mem_range.1 hr))]
  intro r hr r' hr' hne
  exact hdisj r (Finset.mem_range.1 hr) r' (Finset.mem_range.1 hr') hne

/-! ## 3. The gluing theorem -/

/-- **Gluing of local realizations** (proof of Theorem 1.1, (ii) ⇒ (i), Step 4). Given
finitely many pairwise disjoint open boxes `B r = openBox (a r) (b r) ⊆ Ω` (`r < R`) and
densities `V r ∈ 𝒢_{t r}(B r)`, there are measurable phase maps `χ k` on `Ω`, a measurable field
of fraction vectors `θg` equal to `t r` on `B r`, and a density `Vg ∈ 𝓕(α, p, Ω)` equal to `V r`
on `B r`, quasiconvex a.e. on `Ω`, such that `χ k ⇀* θg` on `Ω` and `Vg` is the effective density
of `χ k` on `Ω`. Off the cells, `χ k` is the pure phase `i₀`, `θg` is the fraction vector of `i₀`,
and `Vg` is a localized `Γ`-limit given by compactness. The theorem `effectiveDensityQuasiconvex`
gives quasiconvexity of `Vg` on all of `Ω` up to a null set, so `_hVq` is redundant. -/
theorem exists_glued_realization {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ} (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) (i₀ : Fin N)
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (R : ℕ) (a b : ℕ → Vec n)
    (hbox : ∀ r < R, (∀ i, a r i < b r i) ∧ openBox (a r) (b r) ⊆ Ω)
    (hdisj : ∀ r < R, ∀ r' < R, r ≠ r' → Disjoint (openBox (a r) (b r)) (openBox (a r') (b r')))
    (V : ℕ → Mat m n → ℝ) (t : ℕ → Fin N → ℝ)
    (_hVq : ∀ r < R, IsQuasiconvex (V r)) (ht : ∀ r < R, IsFractionVector (t r))
    (hV : ∀ r < R, V r ∈ LocalizedGClass p α₁ α₂ α₃ W (openBox (a r) (b r)) (t r)) :
    ∃ (χ : ℕ → Vec n → Fin N) (θg : Vec n → Fin N → ℝ) (Vg : Vec n → Mat m n → ℝ),
      (∀ k, Measurable (χ k)) ∧
      (∀ i, Measurable (fun x => θg x i)) ∧ (∀ x, IsFractionVector (θg x)) ∧
      (∀ r < R, ∀ x ∈ openBox (a r) (b r), θg x = t r ∧ Vg x = V r) ∧
      InGrowthClassOn p α₁ α₂ α₃ Ω Vg ∧
      (∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (Vg x)) ∧
      PhaseWeakStarConverges Ω χ θg ∧ IsEffectiveDensity p W Ω χ Vg := by
  classical
  set B : ℕ → Set (Vec n) := fun r => openBox (a r) (b r) with hBdef
  have hBm : ∀ r, MeasurableSet (B r) := fun r => measurableSet_openBox _ _
  have hBΩ : ∀ r < R, B r ⊆ Ω := fun r hr => (hbox r hr).2
  -- Step 1: realizing sequences on the cells and the glued phase maps.
  have hex : ∀ r, ∃ χ : ℕ → Vec n → Fin N, r < R →
      (∀ k, Measurable (χ k)) ∧ PhaseWeakStarConverges (B r) χ (fun _ => t r) ∧
      ∀ A, IsOpen A → A ⊆ B r →
        GammaConvergesOn p A (fun k => mixtureDensity W (χ k)) (fun _ => V r) := by
    intro r
    by_cases hr : r < R
    · obtain ⟨_, χ, h1, h2, h3⟩ := hV r hr
      exact ⟨χ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ _ => i₀, fun h => absurd h hr⟩
  choose χr hχr using hex
  let χ : ℕ → Vec n → Fin N := fun k => cellGlue R B (fun r => χr r k) (fun _ => i₀)
  have hχB : ∀ k, ∀ r < R, ∀ x ∈ B r, χ k x = χr r k x := fun k r hr x hx =>
    cellGlue_eq_of_mem hdisj _ _ hr hx
  have hχO : ∀ k x, (∀ r < R, x ∉ B r) → χ k x = i₀ := fun k x hx =>
    cellGlue_eq_of_notMem _ _ hx
  have hχm : ∀ k, Measurable (χ k) := fun k =>
    measurable_cellGlue hdisj hBm (fun r hr => (hχr r hr).1 k) measurable_const
  let θg : Vec n → Fin N → ℝ := cellGlue R B (fun r _ => t r) (fun _ => Pi.single i₀ 1)
  have hθB : ∀ r < R, ∀ x ∈ B r, θg x = t r := fun r hr x hx =>
    cellGlue_eq_of_mem hdisj _ _ hr hx
  have hθO : ∀ x, (∀ r < R, x ∉ B r) → θg x = Pi.single i₀ 1 := fun x hx =>
    cellGlue_eq_of_notMem _ _ hx
  have hθm : Measurable θg :=
    measurable_cellGlue hdisj hBm (fun _ _ => measurable_const) measurable_const
  have hθfr : ∀ x, IsFractionVector (θg x) := by
    intro x
    by_cases hx : ∃ r, r < R ∧ x ∈ B r
    · obtain ⟨r, hr, hxr⟩ := hx
      rw [hθB r hr x hxr]
      exact ht r hr
    · rw [hθO x fun r hr hxr => hx ⟨r, hr, hxr⟩]
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      · simp
  -- Step 2: weak-star convergence on `Ω` (full sequence).
  have hws : PhaseWeakStarConverges Ω χ θg := by
    intro i ψ hψ
    set O := Ω \ ⋃ r ∈ Finset.range R, B r with hOdef
    have hOm : MeasurableSet O :=
      hΩ.measurableSet.diff (Finset.measurableSet_biUnion _ fun r _ => hBm r)
    have hO : ∀ x ∈ O, ∀ r < R, x ∉ B r := fun x hx r hr hxr =>
      hx.2 (mem_iUnion₂.2 ⟨r, Finset.mem_range.2 hr, hxr⟩)
    have hψB : ∀ r < R, IntegrableOn ψ (B r) := fun r hr => hψ.mono_set (hBΩ r hr)
    have hψO : IntegrableOn ψ O := hψ.mono_set sdiff_subset
    -- the left-hand side
    have hL : ∀ k, ∫ x in Ω ∩ χ k ⁻¹' {i}, ψ x =
        (∑ r ∈ Finset.range R, ∫ x in B r ∩ χr r k ⁻¹' {i}, ψ x) +
          ∫ x in O, ((Pi.single i₀ 1 : Fin N → ℝ) i) * ψ x := by
      intro k
      have hS : MeasurableSet (χ k ⁻¹' {i}) := hχm k (measurableSet_singleton i)
      rw [← setIntegral_indicator hS]
      rw [setIntegral_eq_sum_cells hΩ.measurableSet hBm hBΩ hdisj
        (fun r hr => (hψB r hr).indicator hS) (hψO.indicator hS)]
      congr 1
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_range.1 hr
        rw [← setIntegral_indicator ((hχr r hr').1 k (measurableSet_singleton i))]
        refine setIntegral_congr_fun (hBm r) fun x hx => ?_
        simp only [indicator, mem_preimage, mem_singleton_iff, hχB k r hr' x hx]
      · refine setIntegral_congr_fun hOm fun x hx => ?_
        simp only [indicator, mem_preimage, mem_singleton_iff, hχO k x (hO x hx)]
        by_cases hi : i₀ = i
        · subst hi; simp
        · simp [hi, Ne.symm hi]
    -- the limit
    have hR : ∫ x in Ω, θg x i * ψ x =
        (∑ r ∈ Finset.range R, ∫ x in B r, t r i * ψ x) +
          ∫ x in O, ((Pi.single i₀ 1 : Fin N → ℝ) i) * ψ x := by
      have hcB : ∀ r < R, EqOn (fun x => θg x i * ψ x) (fun x => t r i * ψ x) (B r) :=
        fun r hr x hx => by simp only [hθB r hr x hx]
      have hcO : EqOn (fun x => θg x i * ψ x) (fun x => ((Pi.single i₀ 1 : Fin N → ℝ) i) * ψ x) O :=
        fun x hx => by simp only [hθO x (hO x hx)]
      rw [setIntegral_eq_sum_cells hΩ.measurableSet hBm hBΩ hdisj
        (fun r hr => IntegrableOn.congr_fun ((hψB r hr).const_mul (t r i)) (hcB r hr).symm (hBm r))
        (IntegrableOn.congr_fun (hψO.const_mul _) hcO.symm hOm)]
      congr 1
      · refine Finset.sum_congr rfl fun r hr => ?_
        exact setIntegral_congr_fun (hBm r) (hcB r (Finset.mem_range.1 hr))
      · exact setIntegral_congr_fun hOm hcO
    simp_rw [hL, hR]
    refine Tendsto.add (tendsto_finsetSum _ fun r hr => ?_) tendsto_const_nhds
    have hr' := Finset.mem_range.1 hr
    have h := (hχr r hr').2.1 i ψ (hψB r hr')
    exact h
  -- Step 3: compactness on `Ω`.
  have hmix : ∀ k, InGrowthClassOn p α₁ α₂ α₃ Ω (mixtureDensity W (χ k)) := fun k =>
    inGrowthClassOn_mixtureDensity hW (hχm k) Ω
  obtain ⟨σ, f, hσ, hf, hconv⟩ := hcomp hp hp_top Ω hΩ hΩb _ hmix
  -- Step 4: identification of the limit on each cell.
  have hcell : ∀ r < R, ∀ᵐ x ∂volume.restrict (B r), ∀ ξ, f x ξ = V r ξ := by
    intro r hr
    refine ae_forall_eq_of_forall_ratBox_lintegral_eq (isOpen_openBox _ _)
      (isBounded_openBox _ _).measure_lt_top.ne (hf.mono (hBΩ r hr))
      (inGrowthClassOn_const (hV r hr).1 _) fun ξ c d hcd => ?_
    have h1 := (hconv _ (isOpen_ratBox c d) (hcd.trans (hBΩ r hr))).1
    have h2 : GammaConvergesOn p (ratBox c d) (fun k => mixtureDensity W (χ (σ k)))
        (fun _ => V r) := by
      refine GammaConvergesOn.congr (f := fun k => mixtureDensity W (χr r (σ k))) ?_
        (((hχr r hr).2.2 _ (isOpen_ratBox c d) hcd).subseq hσ)
      intro k G
      unfold integralFunctional
      refine setLIntegral_congr_fun (measurableSet_ratBox c d) fun x hx => ?_
      simp only [mixtureDensity, hχB (σ k) r hr x (hcd hx)]
    exact h1.lintegral_eq_of_limits (isBounded_ratBox c d) h2 ξ
  -- Step 5: the glued density.
  let Vg : Vec n → Mat m n → ℝ := cellGlue R B (fun r _ => V r) f
  have hVB : ∀ r < R, ∀ x ∈ B r, Vg x = V r := fun r hr x hx =>
    cellGlue_eq_of_mem hdisj _ _ hr hx
  have hVO : ∀ x, (∀ r < R, x ∉ B r) → Vg x = f x := fun x hx =>
    cellGlue_eq_of_notMem _ _ hx
  have hae : ∀ᵐ x ∂volume.restrict Ω, Vg x = f x := by
    have hall : ∀ᵐ x ∂volume, ∀ r ∈ Finset.range R, x ∈ B r → ∀ ξ, f x ξ = V r ξ :=
      (eventually_all_finset _).2 fun r hr =>
        (ae_restrict_iff' (hBm r)).1 (hcell r (Finset.mem_range.1 hr))
    filter_upwards [ae_restrict_of_ae hall] with x hx
    by_cases hxc : ∃ r, r < R ∧ x ∈ B r
    · obtain ⟨r, hr, hxr⟩ := hxc
      rw [hVB r hr x hxr]
      funext ξ
      exact (hx r (Finset.mem_range.2 hr) hxr ξ).symm
    · exact hVO x fun r hr hxr => hxc ⟨r, hr, hxr⟩
  have hVg : InGrowthClassOn p α₁ α₂ α₃ Ω Vg := by
    refine ⟨fun A => (hf.1 A).congr (hae.mono fun x hx => by simp only [hx]), ?_⟩
    filter_upwards [hf.2, hae] with x hx hxe
    rw [hxe]; exact hx
  have hqf : ∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (f x) :=
    effectiveDensityQuasiconvex m n p α₁ α₂ α₃ hp hp_top Ω hΩ hΩb _ f
      (fun k => hmix (σ k)) hf fun A hA hAΩ => (hconv A hA hAΩ).1
  -- Step 6: output the subsequence.
  refine ⟨fun k => χ (σ k), θg, Vg, fun k => hχm (σ k),
    fun i => (measurable_pi_apply i).comp hθm, hθfr,
    fun r hr x hx => ⟨hθB r hr x hx, hVB r hr x hx⟩, hVg, ?_, ?_, ?_⟩
  · filter_upwards [hqf, hae] with x hx hxe
    rw [hxe]; exact hx
  · intro i ψ hψ
    exact (hws i ψ hψ).comp hσ.tendsto_atTop
  · intro A hA hAΩ
    refine (hconv A hA hAΩ).1.congr_limit ?_
    filter_upwards [ae_restrict_of_subset hAΩ hae] with x hx ξ
    rw [hx]

end GClosure.Registry
