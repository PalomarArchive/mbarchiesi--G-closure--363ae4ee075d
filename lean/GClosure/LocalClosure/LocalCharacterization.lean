module

public import GClosure.LocalClosure.Literature
public import GClosure.LocalClosure.LiteratureLocal
public import GClosure.LocalClosure.StrongRecovery
public import GClosure.LocalClosure.CellApproximation
public import GClosure.LocalClosure.CellGluing
public import GClosure.LocalClosure.ReverseInclusion
public import GClosure.LocalClosure.QuasiconvexClosure
public import GClosure.LocalClosure.PeriodicWeakStar
public import GClosure.LocalClosure.Localization
public import GClosure.LocalClosure.BlowUp
public import GClosure.LocalClosure.BoxIdentification
public import GClosure.LocalClosure.GammaBasics
public import GClosure.LocalClosure.InclusionOpen

@[expose] public section

/-!
# Theorem 1.1: the local characterization of effective densities

Proof of the equivalence (i) ⇔ (ii) of Theorem 1.1 of `G_closure.tex` (Steps 3 and 4 of the proof
of Theorem 1.1), with H1 as the only literature hypothesis in (ii) ⇒ (i). The forward
implication uses `freezingLemma` and requires no literature hypothesis.

The implication (ii) ⇒ (i) deviates from the paper: instead of Lusin, Scorza–Dragoni and the
relaxation theorem we use
1. a piecewise-constant approximation of `θ` and of `W*` on grid cells
   (`exists_cell_approximation`), at points of the cells where `W*(y) ∈ G_{θ(y)}`;
2. for each level `ℓ`, the class identity `G_t = 𝒢_t(B)` on each cell and the gluing of the
   finitely many realizations (`exists_glued_realization`);
3. the convergence of the glued densities `V_ℓ → W*` (pointwise on a dense set of matrices,
   extended by the proved estimate `quasiconvexLocallyLipschitz`; then `quasiconvexStability`) and of the glued fractions
   `θ_ℓ → θ` in `L¹`;
4. a diagonal selection on rational boxes (`gammaDiagonalProperty`) and the localization lemma.

Main results:
* `exists_realization_of_ae_mem_periodicClosureClass_of_pos` and
  `exists_realization_of_ae_mem_periodicClosureClass`: (ii) ⇒ (i);
* `localGClosureEquivalence`: (i) ⇔ (ii).

The equivalence is false in the degenerate case `N = 0`, `Ω = ∅`
(condition (ii) holds vacuously, while there is no map `ℝⁿ → Fin 0`); our statements assume
`0 < N` (automatic when `Ω` is nonempty, see `exists_realization_of_ae_mem_periodicClosureClass`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- Convergence along the cells of a cell approximation: if `x` lies eventually in a cell, the
values of `G` at the selected points of the cells containing `x` converge to `G x`, and `F ℓ` is
the value of `G` at the selected point of any cell of level `ℓ` containing `x`, then
`F ℓ → G x`. -/
theorem tendsto_of_cellApprox {n : ℕ} {R : ℕ → ℕ} {a b y : ℕ → ℕ → Vec n} {x : Vec n}
    {G : Vec n → ℝ} {F : ℕ → ℝ}
    (hcov : ∀ᶠ ℓ in atTop, ∃ r < R ℓ, x ∈ openBox (a ℓ r) (b ℓ r))
    (happ : ∀ ε : ℝ, 0 < ε → ∀ᶠ ℓ in atTop, ∀ r < R ℓ,
      x ∈ openBox (a ℓ r) (b ℓ r) → |G (y ℓ r) - G x| < ε)
    (hF : ∀ ℓ, ∀ r < R ℓ, x ∈ openBox (a ℓ r) (b ℓ r) → F ℓ = G (y ℓ r)) :
    Tendsto F atTop (𝓝 (G x)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hcov, happ ε hε] with ℓ h1 h2
  obtain ⟨r, hr, hx⟩ := h1
  rw [Real.dist_eq, hF ℓ r hr hx]
  exact h2 r hr hx

/-- **Approximating realizations** (steps 1–3 of the proof of (ii) ⇒ (i)). Under (ii), there
are, for every level `ℓ`, phase maps `χ₂ ℓ k ⇀* θg ℓ` on `Ω` with effective density `Vg ℓ`,
where `Vg ℓ ∈ 𝓕(α, p, Ω)` is quasiconvex a.e., the `θg ℓ x` are fraction vectors, and
`Vg ℓ → W*`, `θg ℓ → θ` pointwise a.e. on `Ω`. -/
theorem exists_approximating_realizations {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) (i₀ : Fin N)
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {θ : Vec n → Fin N → ℝ} (hθm : ∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω))
    (hθ : ∀ᵐ x ∂volume.restrict Ω, IsFractionVector (θ x))
    {Wstar : Vec n → Mat m n → ℝ} (hWstar : InGrowthClassOn p α₁ α₂ α₃ Ω Wstar)
    (hmem : ∀ᵐ x ∂volume.restrict Ω, Wstar x ∈ PeriodicClosureClass p α₁ α₂ α₃ W (θ x)) :
    ∃ (χ₂ : ℕ → ℕ → Vec n → Fin N) (θg : ℕ → Vec n → Fin N → ℝ)
      (Vg : ℕ → Vec n → Mat m n → ℝ),
      (∀ ℓ k, Measurable (χ₂ ℓ k)) ∧ (∀ ℓ i, Measurable (fun x => θg ℓ x i)) ∧
      (∀ ℓ x, IsFractionVector (θg ℓ x)) ∧ (∀ ℓ, InGrowthClassOn p α₁ α₂ α₃ Ω (Vg ℓ)) ∧
      (∀ ℓ, ∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (Vg ℓ x)) ∧
      (∀ ℓ, PhaseWeakStarConverges Ω (χ₂ ℓ) (θg ℓ)) ∧
      (∀ ℓ, IsEffectiveDensity p W Ω (χ₂ ℓ) (Vg ℓ)) ∧
      (∀ᵐ x ∂volume.restrict Ω, ∀ ξ, Tendsto (fun ℓ => Vg ℓ x ξ) atTop (𝓝 (Wstar x ξ))) ∧
      (∀ᵐ x ∂volume.restrict Ω, ∀ i, Tendsto (fun ℓ => θg ℓ x i) atTop (𝓝 (θ x i))) := by
  classical
  have : TopologicalSpace.SeparableSpace (Mat m n) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Fin m → Fin n → ℝ))
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (Mat m n)
  -- the countably many functions to approximate
  set e : ℕ ⊕ ℕ ≃ ℕ := Equiv.natSumNatEquivNat with he
  set θc : ℕ → Vec n → ℝ := fun s x => if h : s < N then θ x ⟨s, h⟩ else 0 with hθc
  set g : ℕ → Vec n → ℝ := fun k => Sum.elim (fun s x => Wstar x (D s)) θc (e.symm k) with hgdef
  have hg1 : ∀ s x, g (e (Sum.inl s)) x = Wstar x (D s) := fun s x => by
    simp only [hgdef, Equiv.symm_apply_apply, Sum.elim_inl]
  have hg2 : ∀ (i : Fin N) x, g (e (Sum.inr (i : ℕ))) x = θ x i := fun i x => by
    simp only [hgdef, Equiv.symm_apply_apply, Sum.elim_inr, hθc, i.isLt, dite_true]
  have hgm : ∀ k, AEMeasurable (g k) (volume.restrict Ω) := by
    intro k
    obtain ⟨c, rfl⟩ := e.surjective k
    rcases c with s | s
    · have : g (e (Sum.inl s)) = fun x => Wstar x (D s) := funext (hg1 s)
      rw [this]; exact hWstar.1 (D s)
    · by_cases h : s < N
      · have : g (e (Sum.inr s)) = fun x => θ x ⟨s, h⟩ := funext (hg2 ⟨s, h⟩)
        rw [this]; exact hθm _
      · have : g (e (Sum.inr s)) = fun _ => 0 := by
          funext x
          simp only [hgdef, Equiv.symm_apply_apply, Sum.elim_inr, hθc, h, dite_false]
        rw [this]; exact aemeasurable_const
  -- the good points
  set P : Vec n → Prop := fun x =>
    Wstar x ∈ PeriodicClosureClass p α₁ α₂ α₃ W (θ x) ∧ IsFractionVector (θ x) with hPdef
  have hP : ∀ᵐ x ∂volume.restrict Ω, P x := by
    filter_upwards [hmem, hθ] with x h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨R, a, b, y, hcell, hdisj, hae⟩ := exists_cell_approximation hΩ hΩb g hgm P hP
  -- the glued realizations at each level
  have hex : ∀ ℓ, ∃ (χ : ℕ → Vec n → Fin N) (θg : Vec n → Fin N → ℝ)
      (Vg : Vec n → Mat m n → ℝ),
      (∀ k, Measurable (χ k)) ∧
      (∀ i, Measurable (fun x => θg x i)) ∧ (∀ x, IsFractionVector (θg x)) ∧
      (∀ r < R ℓ, ∀ x ∈ openBox (a ℓ r) (b ℓ r), θg x = θ (y ℓ r) ∧ Vg x = Wstar (y ℓ r)) ∧
      InGrowthClassOn p α₁ α₂ α₃ Ω Vg ∧
      (∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (Vg x)) ∧
      PhaseWeakStarConverges Ω χ θg ∧ IsEffectiveDensity p W Ω χ Vg := by
    intro ℓ
    exact exists_glued_realization hp hp_top hcomp hW i₀ hΩ hΩb (R ℓ) (a ℓ) (b ℓ)
      (fun r hr => ⟨(hcell ℓ r hr).1, (hcell ℓ r hr).2.1⟩) (hdisj ℓ)
      (fun r => Wstar (y ℓ r)) (fun r => θ (y ℓ r))
      (fun r hr => isQuasiconvex_of_mem_periodicClosureClass hp hp_top
        (periodicHomogenization_of_compactness m n p α₁ α₂ α₃ hcomp) hW
        (hcell ℓ r hr).2.2.2.2.2 (hcell ℓ r hr).2.2.2.2.1)
      (fun r hr => (hcell ℓ r hr).2.2.2.2.2)
      (fun r hr => by
        have hne : (openBox (a ℓ r) (b ℓ r)).Nonempty := ⟨y ℓ r, (hcell ℓ r hr).2.2.2.1⟩
        rw [localizedGClass_eq_periodicClosureClass hn hp hp_top hcomp hW
          (hcell ℓ r hr).2.2.2.2.2 (isOpen_openBox _ _) (isBounded_openBox _ _) hne]
        exact (hcell ℓ r hr).2.2.2.2.1)
  choose χ₂ θg Vg h1 h2 h3 h4 h5 h6 h7 h8 using hex
  -- pointwise convergence on the dense set of matrices
  have hconvV : ∀ s, ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun ℓ => Vg ℓ x (D s)) atTop (𝓝 (Wstar x (D s))) := by
    intro s
    filter_upwards [hae] with x hx
    have H := tendsto_of_cellApprox (G := g (e (Sum.inl s))) (F := fun ℓ => Vg ℓ x (D s))
      hx.1 (hx.2 _) (fun ℓ r hr hxr => by
        simp only [hg1, (h4 ℓ r hr x hxr).2])
    rw [hg1] at H
    exact H
  have hVconv : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ,
      Tendsto (fun ℓ => Vg ℓ x ξ) atTop (𝓝 (Wstar x ξ)) := by
    refine ae_forall_tendsto_of_dense hp.le hp_top.ne hp h5 hWstar h6
      (Set.countable_range D) hD ?_
    rintro ξ ⟨s, rfl⟩
    exact hconvV s
  have hθconv : ∀ᵐ x ∂volume.restrict Ω, ∀ i,
      Tendsto (fun ℓ => θg ℓ x i) atTop (𝓝 (θ x i)) := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [hae] with x hx
    have H := tendsto_of_cellApprox (G := g (e (Sum.inr (i : ℕ)))) (F := fun ℓ => θg ℓ x i)
      hx.1 (hx.2 _) (fun ℓ r hr hxr => by
        simp only [hg2, (h4 ℓ r hr x hxr).1])
    rw [hg2] at H
    exact H
  exact ⟨χ₂, θg, Vg, h1, h2, h3, h5, h6, h7, h8, hVconv, hθconv⟩

/-- `L¹` convergence of bounded fraction fields converging pointwise a.e. on a bounded set. -/
theorem tendsto_lintegral_abs_sub_of_ae_tendsto {n N : ℕ} {Ω : Set (Vec n)}
    (hΩb : Bornology.IsBounded Ω) {θg : ℕ → Vec n → Fin N → ℝ} {θ : Vec n → Fin N → ℝ}
    (hθgm : ∀ ℓ i, Measurable (fun x => θg ℓ x i)) (hθgf : ∀ ℓ x, IsFractionVector (θg ℓ x))
    (hθm : ∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω))
    (hθ : ∀ᵐ x ∂volume.restrict Ω, IsFractionVector (θ x))
    (hθconv : ∀ᵐ x ∂volume.restrict Ω, ∀ i, Tendsto (fun ℓ => θg ℓ x i) atTop (𝓝 (θ x i)))
    (i : Fin N) :
    Tendsto (fun ℓ => ∫⁻ x in Ω, ENNReal.ofReal |θg ℓ x i - θ x i|) atTop (𝓝 0) := by
  have hfin : volume Ω < ⊤ := hΩb.measure_lt_top
  have h := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict Ω)
    (F := fun ℓ x => ENNReal.ofReal |θg ℓ x i - θ x i|) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal 2)
    (fun ℓ => ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable ((hθgm ℓ i).aemeasurable.sub (hθm i))))
    (fun ℓ => by
      filter_upwards [hθ] with x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 := abs_le.1 ((hθgf ℓ x).abs_le_one i)
      have e2 := abs_le.1 (hx.abs_le_one i)
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    (by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
    (by
      filter_upwards [hθconv] with x hx
      have h1 : Tendsto (fun ℓ => |θg ℓ x i - θ x i|) atTop (𝓝 0) := by
        have := ((hx i).sub_const (θ x i)).abs
        simpa using this
      simpa using ENNReal.tendsto_ofReal h1)
  simpa only [lintegral_zero] using h

/-- **Theorem 1.1, implication (ii) ⇒ (i)**, for `0 < N`, relative to the literature hypothesis
`LocalizedGammaCompactnessStrong`. If
`W*(x, ·) ∈ G_{θ(x)}` for almost every `x ∈ Ω`, then `W*` is the localized effective density on
`Ω` of measurable phase maps `χ_k ⇀* θ`. -/
theorem exists_realization_of_ae_mem_periodicClosureClass_of_pos {m n N : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    (hN : 0 < N)
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {θ : Vec n → Fin N → ℝ} (hθm : ∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω))
    (hθ : ∀ᵐ x ∂volume.restrict Ω, IsFractionVector (θ x))
    {Wstar : Vec n → Mat m n → ℝ} (hWstar : InGrowthClassOn p α₁ α₂ α₃ Ω Wstar)
    (hmem : ∀ᵐ x ∂volume.restrict Ω, Wstar x ∈ PeriodicClosureClass p α₁ α₂ α₃ W (θ x)) :
    ∃ χ : ℕ → Vec n → Fin N, (∀ k, Measurable (χ k)) ∧
      PhaseWeakStarConverges Ω χ θ ∧ IsEffectiveDensity p W Ω χ Wstar := by
  obtain ⟨χ₂, θg, Vg, hχm, hθgm, hθgf, hVg, hVq, hws, heff, hVconv, hθconv⟩ :=
    exists_approximating_realizations hn hp hp_top hcomp hW ⟨0, hN⟩
      hΩ hΩb hθm hθ hWstar hmem
  -- Γ-convergence of the glued densities
  have hstep : ∀ A : Set (Vec n), IsOpen A → A ⊆ Ω → GammaConvergesOn p A Vg Wstar :=
    quasiconvexStability m n p α₁ α₂ α₃ hp hp_top Ω hΩ hΩb Vg Wstar hVg hWstar hVq hVconv
  -- thresholds for the weak-star convergence
  obtain ⟨Jw, hJw⟩ := exists_threshold_phaseWeakStarConverges_of_tendsto (χ := χ₂)
    (θseq := θg) (θ := θ) (fun ℓ i => (hθgm ℓ i).aemeasurable)
    (fun ℓ => ae_of_all _ fun x i => (hθgf ℓ x).abs_le_one i) hθm
    (by filter_upwards [hθ] with x hx i; exact hx.abs_le_one i)
    (tendsto_lintegral_abs_sub_of_ae_tendsto hΩb hθgm hθgf hθm hθ hθconv) hws
  -- thresholds on each rational box
  have hstep3 : ∀ c d : Fin n → ℚ, ∃ J : ℕ → ℕ, ∀ j : ℕ → ℕ, (∀ᶠ ℓ in atTop, J ℓ ≤ j ℓ) →
      ratBox c d ⊆ Ω →
        GammaConvergesOn p (ratBox c d) (fun ℓ => mixtureDensity W (χ₂ ℓ (j ℓ))) Wstar := by
    intro c d
    by_cases hcd : ∀ i, c i < d i
    · by_cases hsub : ratBox c d ⊆ Ω
      · have hB := isOpenBox_ratBox hcd
        obtain ⟨J, hJ⟩ := gammaDiagonalProperty m n p α₁ α₂ α₃ hp hp_top (ratBox c d) hB
          (fun ℓ k => mixtureDensity W (χ₂ ℓ k)) Vg Wstar
          (fun ℓ k => inGrowthClassOn_mixtureDensity hW (hχm ℓ k) _)
          (fun ℓ => (hVg ℓ).mono hsub) (hWstar.mono hsub)
          (fun ℓ => heff ℓ _ hB.isOpen hsub) (hstep _ hB.isOpen hsub)
        exact ⟨J, fun j hj _ => hJ j hj⟩
      · exact ⟨fun _ => 0, fun _ _ hs => absurd hs hsub⟩
    · refine ⟨fun _ => 0, fun j _ _ => ?_⟩
      rw [ratBox_eq_empty hcd]
      exact gammaConvergesOn_empty _ _
  -- diagonal choice over an enumeration of the rational boxes
  obtain ⟨e, he⟩ := exists_surjective_ratCorners n
  choose J hJ using fun s => hstep3 (e s).1 (e s).2
  set j : ℕ → ℕ := fun ℓ => max (Jw ℓ) ((Finset.range (ℓ + 1)).sup (fun s => J s ℓ)) with hjdef
  have hJj : ∀ s, ∀ᶠ ℓ in atTop, J s ℓ ≤ j ℓ := fun s =>
    eventually_atTop.2 ⟨s, fun ℓ hℓ => le_max_of_le_right
      (Finset.le_sup (f := fun s => J s ℓ) (Finset.mem_range.2 (Nat.lt_succ_of_le hℓ)))⟩
  have hbox : ∀ c d : Fin n → ℚ, ratBox c d ⊆ Ω →
      GammaConvergesOn p (ratBox c d) (fun k => mixtureDensity W (χ₂ k (j k))) Wstar := by
    intro c d hcd
    obtain ⟨s, hs⟩ := he (c, d)
    have H := hJ s j (hJj s)
    rw [hs] at H
    exact H hcd
  exact ⟨fun ℓ => χ₂ ℓ (j ℓ), fun ℓ => hχm ℓ (j ℓ),
    hJw j (Eventually.of_forall fun ℓ => le_max_left _ _),
    isEffectiveDensity_of_forall_ratBox hp hp_top hcomp hΩ hΩb hW (fun ℓ => hχm ℓ (j ℓ))
      hWstar hbox⟩

/-- On a nonempty open set, an a.e. field of fraction vectors forces `0 < N`. -/
theorem pos_of_ae_isFractionVector {n N : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    (hΩne : Ω.Nonempty) {θ : Vec n → Fin N → ℝ}
    (hθ : ∀ᵐ x ∂volume.restrict Ω, IsFractionVector (θ x)) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have hF : ∀ᵐ x ∂volume.restrict Ω, False := hθ.mono fun x hx => by
      have := hx.2
      simp at this
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hF
    exact absurd hF (hΩ.measure_pos volume hΩne).ne'
  · exact h

/-- **Theorem 1.1, implication (ii) ⇒ (i)** on a nonempty bounded open set `Ω`, relative to the
literature hypothesis `LocalizedGammaCompactnessStrong`. (Nonemptiness of `Ω` is only used to get `0 < N`.) -/
theorem exists_realization_of_ae_mem_periodicClosureClass {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {θ : Vec n → Fin N → ℝ} (hθm : ∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω))
    (hθ : ∀ᵐ x ∂volume.restrict Ω, IsFractionVector (θ x))
    {Wstar : Vec n → Mat m n → ℝ} (hWstar : InGrowthClassOn p α₁ α₂ α₃ Ω Wstar)
    (hmem : ∀ᵐ x ∂volume.restrict Ω, Wstar x ∈ PeriodicClosureClass p α₁ α₂ α₃ W (θ x)) :
    ∃ χ : ℕ → Vec n → Fin N, (∀ k, Measurable (χ k)) ∧
      PhaseWeakStarConverges Ω χ θ ∧ IsEffectiveDensity p W Ω χ Wstar :=
  exists_realization_of_ae_mem_periodicClosureClass_of_pos hn hp hp_top hcomp
    (pos_of_ae_isFractionVector hΩ hΩne hθ) hW hΩ hΩb hθm hθ hWstar hmem

/-- **Theorem 1.1, local characterization (i) ⇔ (ii)** (for `0 < N`), relative to the literature hypothesis
`LocalizedGammaCompactnessStrong`.
The assumption `0 < N` is necessary: for `N = 0` and `Ω = ∅`,
(ii) holds and (i) fails. -/
theorem localGClosureEquivalence {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    (hN : 0 < N)
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {θ : Vec n → Fin N → ℝ} (hθm : ∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω))
    (hθ : ∀ᵐ x ∂volume.restrict Ω, IsFractionVector (θ x))
    {Wstar : Vec n → Mat m n → ℝ} (hWstar : InGrowthClassOn p α₁ α₂ α₃ Ω Wstar) :
    (∃ χ : ℕ → Vec n → Fin N, (∀ k, Measurable (χ k)) ∧
        PhaseWeakStarConverges Ω χ θ ∧ IsEffectiveDensity p W Ω χ Wstar) ↔
      ∀ᵐ x ∂volume.restrict Ω, Wstar x ∈ PeriodicClosureClass p α₁ α₂ α₃ W (θ x) := by
  constructor
  · rintro ⟨χ, hχ, hweak, heff⟩
    exact ae_mem_periodicClosureClass_of_isEffectiveDensity hn hp hp_top hW
      hΩ hΩb hθm hθ hWstar hχ hweak heff
  · intro hmem
    exact exists_realization_of_ae_mem_periodicClosureClass_of_pos hn hp hp_top hcomp
      hN hW hΩ hΩb hθm hθ hWstar hmem

/-- **Theorem 1.1, local characterization (i) ⇔ (ii)** on a nonempty bounded open set `Ω`. -/
theorem localGClosureEquivalence_of_nonempty {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {θ : Vec n → Fin N → ℝ} (hθm : ∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω))
    (hθ : ∀ᵐ x ∂volume.restrict Ω, IsFractionVector (θ x))
    {Wstar : Vec n → Mat m n → ℝ} (hWstar : InGrowthClassOn p α₁ α₂ α₃ Ω Wstar) :
    (∃ χ : ℕ → Vec n → Fin N, (∀ k, Measurable (χ k)) ∧
        PhaseWeakStarConverges Ω χ θ ∧ IsEffectiveDensity p W Ω χ Wstar) ↔
      ∀ᵐ x ∂volume.restrict Ω, Wstar x ∈ PeriodicClosureClass p α₁ α₂ α₃ W (θ x) :=
  localGClosureEquivalence hn hp hp_top hcomp
    (pos_of_ae_isFractionVector hΩ hΩne hθ) hW hΩ hΩb hθm hθ hWstar

end GClosure.Registry
