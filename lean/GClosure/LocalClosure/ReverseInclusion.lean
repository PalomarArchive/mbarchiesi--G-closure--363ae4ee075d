module

public import GClosure.LocalClosure.GammaDiagonal
public import GClosure.LocalClosure.InclusionOpen
public import GClosure.LocalClosure.Localization
public import GClosure.LocalClosure.StrongRecovery
public import GClosure.LocalClosure.PeriodicWeakStar
public import GClosure.LocalClosure.QuasiconvexStability
public import GClosure.LocalClosure.PeriodicHomogenization

@[expose] public section

/-!
# Theorem 1.1: the reverse inclusion `G_θ ⊆ 𝒢_θ(Q)` and the class identity

Step 2 of the proof of Theorem 1.1 of `G_closure.tex` (with Lemma 6.2, `lem:diagonal`),
conditional on `LocalizedGammaCompactnessStrong`. The theorem
`periodicHomogenization_of_compactness` supplies the periodic homogenization step. The diagonal step uses the theorem `gammaDiagonalProperty`.

Let `V ∈ G_θ` be the pointwise limit of `V_ℓ = (W_{η_ℓ})_hom ∈ P_θ`. Rescaling the periodic
phase maps, `χ_{ℓ,j}(x) = η_ℓ((j+1) x)`, the periodic homogenization theorem gives
`W_{χ_{ℓ,j}} → V_ℓ` as `j → ∞`, quasiconvex stability gives `V_ℓ → V`, and the diagonal
property on each rational box, together with the diagonal selection for weak-star
convergence, gives a single diagonal sequence `χ_{ℓ, j_ℓ}` that works on every rational box
contained in `Q`. The localization lemma concludes.

Main results:
* `periodicClosureClass_subset_localizedGClass`: `G_θ ⊆ 𝒢_θ(Q)`;
* `localizedGClass_eq_periodicClosureClass`: `𝒢_θ(Ω) = G_θ` on every nonempty bounded open `Ω`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- Every sequence of functionals `Γ`-converges on the empty set (all functionals vanish). -/
theorem gammaConvergesOn_empty {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (fSeq : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ) :
    GammaConvergesOn p (∅ : Set (Vec n)) fSeq f := by
  have h0 : ∀ (g : Vec n → Mat m n → ℝ) (G : Vec n → Mat m n),
      integralFunctional g (∅ : Set (Vec n)) G = 0 := by
    intro g G
    simp [integralFunctional]
  refine ⟨fun u v σ _ _ => ?_, fun u => ⟨fun _ => u, tendsto_const_nhds, ?_⟩⟩
  · rw [h0]; exact zero_le
  · simp only [h0]
    simp

/-- **Theorem 1.1, reverse inclusion `G_θ ⊆ 𝒢_θ(Q)`** (Step 2 of the proof in the paper, with
Lemma 6.2), conditional
on `LocalizedGammaCompactnessStrong`. -/
theorem periodicClosureClass_subset_localizedGClass {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {W : Fin N → Mat m n → ℝ} {θ : Fin N → ℝ}
    (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) (hθ : IsFractionVector θ) :
    PeriodicClosureClass p α₁ α₂ α₃ W θ ⊆
      LocalizedGClass p α₁ α₂ α₃ W (supercellOpen n 1) θ := by
  intro V hV
  have hhom := periodicHomogenization_of_compactness m n p α₁ α₂ α₃ hcomp
  obtain ⟨hVcl, Vk, hVk, hlim⟩ := hV
  set Q : Set (Vec n) := supercellOpen n 1 with hQ
  have hQo : IsOpen Q := (isOpenBox_supercellOpen n).isOpen
  have hQb : Bornology.IsBounded Q := (isOpenBox_supercellOpen n).isBounded
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; have := hθ.2; simp at this
    · exact h
  -- the class of each `V_ℓ`
  have hVkcl : ∀ ℓ, InGrowthClass p α₁ α₂ α₃ (Vk ℓ) ∧ IsQuasiconvex (Vk ℓ) := fun ℓ =>
    inGrowthClass_and_isQuasiconvex_of_mem_periodicHomogenizedClass hp hp_top hhom hW hθ (hVk ℓ)
  choose η hηm hηper hηfr hηV using hVk
  -- doubly indexed phase maps and densities
  set χ : ℕ → ℕ → Vec n → Fin N := fun ℓ j x => η ℓ (((j + 1 : ℕ) : ℝ) • x) with hχ
  have hχm : ∀ ℓ j, Measurable (χ ℓ j) := fun ℓ j =>
    (hηm ℓ).comp (measurable_const_smul _)
  set f : ℕ → ℕ → Vec n → Mat m n → ℝ := fun ℓ j => mixtureDensity W (χ ℓ j) with hf
  set g : ℕ → Vec n → Mat m n → ℝ := fun ℓ _ => Vk ℓ with hg
  set h : Vec n → Mat m n → ℝ := fun _ => V with hh
  have hj1 : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  -- Step 1: periodic homogenization
  have hstep1 : ∀ ℓ (A : Set (Vec n)), IsOpen A → Bornology.IsBounded A →
      GammaConvergesOn p A (f ℓ) (g ℓ) := by
    intro ℓ A hA hAb
    have H := (hhom hp hp_top (mixtureDensity W (η ℓ))
      (isPeriodicCaratheodoryDensity_mixtureDensity hW (hηm ℓ) (hηper ℓ))
      (hasPGrowth_mixtureDensity hW hN (η ℓ))).2.2 (fun k => k + 1) hj1 A hA hAb
    have hgl : g ℓ = fun _ ξ => (homogenizedEnergy p (mixtureDensity W (η ℓ)) ξ).toReal :=
      funext fun _ => funext (hηV ℓ)
    rw [hgl]
    exact H
  -- Step 2: quasiconvex stability
  have hstep2 : ∀ A : Set (Vec n), IsOpen A → A ⊆ Q → GammaConvergesOn p A g h :=
    quasiconvexStability m n p α₁ α₂ α₃ hp hp_top Q hQo hQb g h (fun ℓ => inGrowthClassOn_const (hVkcl ℓ).1 Q)
      (inGrowthClassOn_const hVcl Q) (fun ℓ => ae_of_all _ fun _ => (hVkcl ℓ).2)
      (ae_of_all _ fun _ ξ => hlim ξ)
  -- Step 3: thresholds on each rational box
  have hstep3 : ∀ a b : Fin n → ℚ, ∃ J : ℕ → ℕ, ∀ j : ℕ → ℕ, (∀ᶠ ℓ in atTop, J ℓ ≤ j ℓ) →
      ratBox a b ⊆ Q → GammaConvergesOn p (ratBox a b) (fun ℓ => f ℓ (j ℓ)) h := by
    intro a b
    by_cases hab : ∀ i, a i < b i
    · by_cases hsub : ratBox a b ⊆ Q
      · have hB := isOpenBox_ratBox hab
        obtain ⟨J, hJ⟩ := gammaDiagonalProperty m n p α₁ α₂ α₃ hp hp_top (ratBox a b) hB f g h
          (fun ℓ j => inGrowthClassOn_mixtureDensity hW (hχm ℓ j) _)
          (fun ℓ => inGrowthClassOn_const (hVkcl ℓ).1 _) (inGrowthClassOn_const hVcl _)
          (fun ℓ => hstep1 ℓ _ hB.isOpen hB.isBounded) (hstep2 _ hB.isOpen hsub)
        exact ⟨J, fun j hj _ => hJ j hj⟩
      · exact ⟨fun _ => 0, fun _ _ hs => absurd hs hsub⟩
    · refine ⟨fun _ => 0, fun j _ _ => ?_⟩
      rw [ratBox_eq_empty hab]
      exact gammaConvergesOn_empty _ _
  -- Step 4: weak-star convergence
  have hθb : ∀ i, |θ i| ≤ 1 := fun i => by
    rw [abs_le]
    refine ⟨by linarith [hθ.1 i], ?_⟩
    rw [← hθ.2]
    exact Finset.single_le_sum (fun k _ => hθ.1 k) (Finset.mem_univ i)
  have hws : ∀ ℓ, PhaseWeakStarConverges Q (χ ℓ) (fun _ => θ) := fun ℓ =>
    phaseWeakStarConverges_of_periodic (hηm ℓ) (hηper ℓ) (hηfr ℓ) hj1 Q hQo.measurableSet
  obtain ⟨Jw, hJw⟩ := exists_threshold_phaseWeakStarConverges (Ω := Q) (θ := fun _ => θ)
    (fun _ => aemeasurable_const) (ae_of_all _ fun _ => hθb) hws
  -- Step 5: diagonal choice over an enumeration of the rational boxes
  obtain ⟨e, he⟩ := exists_surjective_ratCorners n
  choose J hJ using fun s => hstep3 (e s).1 (e s).2
  set j : ℕ → ℕ := fun ℓ => max (Jw ℓ) ((Finset.range (ℓ + 1)).sup (fun s => J s ℓ)) with hjdef
  have hJj : ∀ s, ∀ᶠ ℓ in atTop, J s ℓ ≤ j ℓ := fun s =>
    eventually_atTop.2 ⟨s, fun ℓ hℓ => le_max_of_le_right
      (Finset.le_sup (f := fun s => J s ℓ) (Finset.mem_range.2 (Nat.lt_succ_of_le hℓ)))⟩
  -- Step 6: conclusion
  set χ' : ℕ → Vec n → Fin N := fun ℓ => χ ℓ (j ℓ) with hχ'
  have hbox : ∀ a b : Fin n → ℚ, ratBox a b ⊆ Q →
      GammaConvergesOn p (ratBox a b) (fun k => mixtureDensity W (χ' k)) h := by
    intro a b hab
    obtain ⟨s, hs⟩ := he (a, b)
    have H := hJ s j (hJj s)
    rw [hs] at H
    exact H hab
  refine ⟨hVcl, χ', fun ℓ => hχm ℓ (j ℓ),
    hJw j (Eventually.of_forall fun ℓ => le_max_left _ _), ?_⟩
  exact isEffectiveDensity_of_forall_ratBox hp hp_top hcomp hQo hQb hW
    (fun ℓ => hχm ℓ (j ℓ)) (inGrowthClassOn_const hVcl Q) hbox

/-- **Theorem 1.1, class identity `𝒢_θ(Ω) = G_θ`** on every nonempty bounded open set `Ω`,
conditional on `LocalizedGammaCompactnessStrong`. -/
theorem localizedGClass_eq_periodicClosureClass {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {W : Fin N → Mat m n → ℝ} {θ : Fin N → ℝ}
    (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) (hθ : IsFractionVector θ)
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) :
    LocalizedGClass p α₁ α₂ α₃ W Ω θ = PeriodicClosureClass p α₁ α₂ α₃ W θ := by
  refine Set.Subset.antisymm
    (localizedGClass_subset_periodicClosure_of_isOpen hn hp hp_top hW hθ hΩ hΩb hΩne) ?_
  rw [localizedGClass_domain_independence m n N p hp hp_top α₁ α₂ α₃ W θ Ω (supercellOpen n 1)
    hΩ hΩb hΩne (isOpenBox_supercellOpen n).isOpen (isOpenBox_supercellOpen n).isBounded
    (isOpenBox_supercellOpen n).nonempty]
  exact periodicClosureClass_subset_localizedGClass hp hp_top hcomp hW hθ

end GClosure.Registry
