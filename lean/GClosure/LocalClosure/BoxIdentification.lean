module

public import GClosure.LocalClosure.Literature

@[expose] public section

/-!
# Identification of densities from their integrals on rational boxes

This file replaces the Lebesgue differentiation step in Section 6 of `G_closure.tex` (last
paragraph of the proof of Lemma 6.2, `lem:diagonal`): two densities whose integrals agree on every
rational box contained in an open set `Ω` agree almost everywhere on `Ω`.

* `ratBox a b`: the open box with rational corners `a b : Fin n → ℚ`, with basic facts
  (`isOpen_ratBox`, `measurableSet_ratBox`, `isOpenBox_ratBox`, `ratBox_eq_empty`,
  `supercellOpen_one_eq_ratBox`, `ratBox_inter`, countability and enumeration).
* `isOpen_eq_biUnion_ratBox`: every open set is the union of the rational boxes it contains.
* `ae_eq_of_forall_ratBox_lintegral_eq`: the scalar (`ℝ≥0∞`-valued) identification.
* `ae_forall_eq_of_forall_ratBox_lintegral_eq`: the version for densities in `𝓕(α, p, Ω)`
  depending on a matrix parameter, with the conclusion for all matrices simultaneously.

The proof is a π-system argument (no differentiation theorem is needed).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- The open box with rational corners `a b : Fin n → ℚ`. -/
def ratBox {n : ℕ} (a b : Fin n → ℚ) : Set (Vec n) :=
  openBox (fun i => (a i : ℝ)) (fun i => (b i : ℝ))

theorem ratBox_eq_pi {n : ℕ} (a b : Fin n → ℚ) :
    ratBox a b = Set.univ.pi (fun i => Ioo (a i : ℝ) (b i)) := by
  ext x; simp [ratBox, openBox]

/-- Rational boxes are open. -/
theorem isOpen_ratBox {n : ℕ} (a b : Fin n → ℚ) : IsOpen (ratBox a b) := by
  rw [ratBox_eq_pi]; exact isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

/-- Rational boxes are measurable. -/
theorem measurableSet_ratBox {n : ℕ} (a b : Fin n → ℚ) : MeasurableSet (ratBox a b) :=
  (isOpen_ratBox a b).measurableSet

/-- A rational box with `a i < b i` for all `i` is a (nonempty) open box. -/
theorem isOpenBox_ratBox {n : ℕ} {a b : Fin n → ℚ} (h : ∀ i, a i < b i) :
    IsOpenBox (ratBox a b) :=
  ⟨_, _, fun i => by exact_mod_cast h i, rfl⟩

/-- A rational box with `b i ≤ a i` for some `i` is empty. -/
theorem ratBox_eq_empty {n : ℕ} {a b : Fin n → ℚ} (h : ¬ ∀ i, a i < b i) :
    ratBox a b = ∅ := by
  simp only [not_forall, not_lt] at h
  obtain ⟨i, hi⟩ := h
  have hi' : (b i : ℝ) ≤ a i := by exact_mod_cast hi
  ext x
  simp only [ratBox, openBox, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
  exact ⟨i, fun hx => by linarith [hx.1, hx.2]⟩

/-- The unit cube is the rational box with corners `0` and `1`. -/
theorem supercellOpen_one_eq_ratBox (n : ℕ) : supercellOpen n 1 = ratBox 0 1 := by
  ext x; simp [supercellOpen, ratBox, openBox]

/-- The intersection of two rational boxes is a rational box. -/
theorem ratBox_inter {n : ℕ} (a b c d : Fin n → ℚ) :
    ratBox a b ∩ ratBox c d =
      ratBox (fun i => max (a i) (c i)) (fun i => min (b i) (d i)) := by
  ext x
  simp only [ratBox, openBox, mem_inter_iff, mem_ofPred_eq, mem_Ioo, Rat.cast_max, Rat.cast_min,
    max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨⟨(h1 i).1, (h2 i).1⟩, (h1 i).2, (h2 i).2⟩
  · intro h
    exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩

/-- The family of rational boxes is countable. -/
theorem countable_ratBoxes (n : ℕ) :
    {S : Set (Vec n) | ∃ a b : Fin n → ℚ, S = ratBox a b}.Countable := by
  refine (Set.countable_range (fun q : (Fin n → ℚ) × (Fin n → ℚ) => ratBox q.1 q.2)).mono ?_
  rintro S ⟨a, b, rfl⟩
  exact ⟨(a, b), rfl⟩

/-- An enumeration of all pairs of rational corners. -/
theorem exists_surjective_ratCorners (n : ℕ) :
    ∃ e : ℕ → (Fin n → ℚ) × (Fin n → ℚ), Function.Surjective e :=
  exists_surjective_nat _

/-- Every point of an open set lies in a rational box contained in that set. -/
theorem exists_ratBox_subset {n : ℕ} {U : Set (Vec n)} (hU : IsOpen U) {x : Vec n}
    (hx : x ∈ U) : ∃ a b : Fin n → ℚ, x ∈ ratBox a b ∧ ratBox a b ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have ha : ∀ i, ∃ q : ℚ, x i - ε < q ∧ (q : ℝ) < x i := fun i =>
    exists_rat_btwn (by linarith)
  have hb : ∀ i, ∃ q : ℚ, x i < q ∧ (q : ℝ) < x i + ε := fun i =>
    exists_rat_btwn (by linarith)
  choose a ha using ha
  choose b hb using hb
  refine ⟨a, b, fun i => ⟨(ha i).2, (hb i).1⟩, fun y hy => hball ?_⟩
  rw [ball_pi x hε]
  intro i _
  show y i ∈ Metric.ball (x i) ε
  rw [Real.ball_eq_Ioo]
  exact ⟨(ha i).1.trans (hy i).1, (hy i).2.trans (hb i).2⟩

/-- Every open set is the (countable) union of the rational boxes it contains. -/
theorem isOpen_eq_biUnion_ratBox {n : ℕ} {U : Set (Vec n)} (hU : IsOpen U) :
    U = ⋃ q ∈ {q : (Fin n → ℚ) × (Fin n → ℚ) | ratBox q.1 q.2 ⊆ U}, ratBox q.1 q.2 := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, b, hxab, hab⟩ := exists_ratBox_subset hU hx
    exact mem_biUnion (x := (a, b)) hab hxab
  · exact iUnion₂_subset fun q hq => hq

/-- **Identification of densities by rational boxes (scalar form).** If two a.e.-measurable
densities `F, G ≥ 0` on an open set `Ω`, with `∫_Ω F < ∞`, have the same integral on every
rational box contained in `Ω`, then `F = G` almost everywhere on `Ω`. -/
theorem ae_eq_of_forall_ratBox_lintegral_eq {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {F G : Vec n → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict Ω))
    (hG : AEMeasurable G (volume.restrict Ω))
    (hFfin : ∫⁻ x in Ω, F x ≠ ⊤)
    (h : ∀ a b : Fin n → ℚ, ratBox a b ⊆ Ω →
      ∫⁻ x in ratBox a b, F x = ∫⁻ x in ratBox a b, G x) :
    ∀ᵐ x ∂volume.restrict Ω, F x = G x := by
  classical
  set μ : Measure (Vec n) := volume.restrict Ω with hμ
  have : IsFiniteMeasure (μ.withDensity F) := isFiniteMeasure_withDensity hFfin
  let C : Set (Set (Vec n)) :=
    {S | (∃ a b : Fin n → ℚ, ratBox a b ⊆ Ω ∧ S = ratBox a b) ∨
      (MeasurableSet S ∧ S ∩ Ω = ∅)}
  have hCmeas : ∀ S ∈ C, MeasurableSet S := by
    rintro S (⟨a, b, -, rfl⟩ | ⟨hS, -⟩)
    exacts [measurableSet_ratBox a b, hS]
  have hgen : (inferInstance : MeasurableSpace (Vec n)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · have hle : borel (Vec n) ≤ MeasurableSpace.generateFrom C := by
        refine MeasurableSpace.generateFrom_le fun O hO₀ => ?_
        have hO : IsOpen O := hO₀
        rw [← inter_union_sdiff O Ω]
        refine MeasurableSet.union ?_ ?_
        · rw [isOpen_eq_biUnion_ratBox (IsOpen.inter hO hΩ)]
          refine MeasurableSet.biUnion (Set.to_countable _) fun q hq => ?_
          exact MeasurableSpace.measurableSet_generateFrom
            (Or.inl ⟨q.1, q.2, hq.trans inter_subset_right, rfl⟩)
        · exact MeasurableSpace.measurableSet_generateFrom
            (Or.inr ⟨hO.measurableSet.diff hΩ.measurableSet, by simp⟩)
      exact (BorelSpace.measurable_eq (α := Vec n)).le.trans hle
    · exact MeasurableSpace.generateFrom_le hCmeas
  have hpi : IsPiSystem C := by
    rintro S (⟨a, b, hab, rfl⟩ | ⟨hS, hSΩ⟩) T (⟨c, d, hcd, rfl⟩ | ⟨hT, hTΩ⟩) -
    · refine Or.inl ⟨_, _, ?_, ratBox_inter a b c d⟩
      rw [← ratBox_inter]; exact inter_subset_left.trans hab
    · refine Or.inr ⟨(measurableSet_ratBox a b).inter hT, ?_⟩
      rw [← subset_empty_iff, ← hTΩ]; exact inter_subset_inter_left _ inter_subset_right
    · refine Or.inr ⟨hS.inter (measurableSet_ratBox c d), ?_⟩
      rw [← subset_empty_iff, ← hSΩ]; exact inter_subset_inter_left _ inter_subset_left
    · refine Or.inr ⟨hS.inter hT, ?_⟩
      rw [← subset_empty_iff, ← hSΩ]; exact inter_subset_inter_left _ inter_subset_left
  have hagree : ∀ S ∈ C, μ.withDensity F S = μ.withDensity G S := by
    rintro S (⟨a, b, hab, rfl⟩ | ⟨hS, hSΩ⟩)
    · rw [withDensity_apply _ (measurableSet_ratBox a b),
        withDensity_apply _ (measurableSet_ratBox a b), hμ,
        Measure.restrict_restrict (measurableSet_ratBox a b), inter_eq_left.2 hab]
      exact h a b hab
    · rw [withDensity_apply _ hS, withDensity_apply _ hS, hμ, Measure.restrict_restrict hS, hSΩ]
      simp
  obtain ⟨e, he⟩ := exists_surjective_nat (Option ((Fin n → ℚ) × (Fin n → ℚ)))
  let B : ℕ → Set (Vec n) := fun k =>
    (e k).elim Ωᶜ (fun q => if ratBox q.1 q.2 ⊆ Ω then ratBox q.1 q.2 else ∅)
  have hB1 : ⋃ k, B k = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases hx : x ∈ Ω
    · obtain ⟨a, b, hxab, hab⟩ := exists_ratBox_subset hΩ hx
      obtain ⟨k, hk⟩ := he (some (a, b))
      exact ⟨k, by simp [B, hk, hab, hxab]⟩
    · obtain ⟨k, hk⟩ := he none
      exact ⟨k, by simp [B, hk, hx]⟩
  have hB2 : ∀ k, B k ∈ C := by
    intro k
    simp only [B]
    rcases e k with _ | q
    · exact Or.inr ⟨hΩ.measurableSet.compl, by simp⟩
    · by_cases hq : ratBox q.1 q.2 ⊆ Ω
      · simp only [Option.elim_some, hq, ite_true]
        exact Or.inl ⟨q.1, q.2, hq, rfl⟩
      · simp only [Option.elim_some, hq, ite_false]
        exact Or.inr ⟨MeasurableSet.empty, by simp⟩
  have hB3 : ∀ k, μ.withDensity F (B k) ≠ ⊤ := fun k => measure_ne_top _ _
  have heq := Measure.ext_of_generateFrom_of_iUnion C B hgen hpi hB1 hB2 hB3 hagree
  exact (withDensity_eq_iff hF hG hFfin).1 heq

/-- **Identification of densities by rational boxes (matrix-parameter form).** If
`f, g ∈ 𝓕(α, p, Ω)` on an open set `Ω` of finite measure, and for every matrix `ξ` the
integrals of `f(·, ξ)` and `g(·, ξ)` agree on every rational box contained in `Ω`, then for
almost every `x ∈ Ω` we have `f(x, ξ) = g(x, ξ)` for all `ξ` simultaneously. -/
theorem ae_forall_eq_of_forall_ratBox_lintegral_eq {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩfin : volume Ω ≠ ⊤)
    {f g : Vec n → Mat m n → ℝ} (hf : InGrowthClassOn p α₁ α₂ α₃ Ω f)
    (hg : InGrowthClassOn p α₁ α₂ α₃ Ω g)
    (h : ∀ (ξ : Mat m n) (a b : Fin n → ℚ), ratBox a b ⊆ Ω →
      ∫⁻ x in ratBox a b, ENNReal.ofReal (f x ξ) = ∫⁻ x in ratBox a b, ENNReal.ofReal (g x ξ)) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, f x ξ = g x ξ := by
  have : TopologicalSpace.SeparableSpace (Mat m n) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Fin m → Fin n → ℝ))
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Mat m n)
  have hgr : ∀ᵐ x ∂volume.restrict Ω,
      InGrowthClass p α₁ α₂ α₃ (f x) ∧ InGrowthClass p α₁ α₂ α₃ (g x) := hf.2.and hg.2
  have hfin : ∀ ξ : Mat m n, ∫⁻ x in Ω, ENNReal.ofReal (f x ξ) ≠ ⊤ := by
    intro ξ
    refine ne_top_of_le_ne_top
      (b := ∫⁻ _ in Ω, ENNReal.ofReal (α₃ * (1 + matNorm ξ ^ p.toReal))) ?_ ?_
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩfin
    · refine lintegral_mono_ae (hf.2.mono fun x hx => ?_)
      exact ENNReal.ofReal_le_ofReal (hx.2.2.2.2 ξ).2.2
  have hD : ∀ ξ ∈ D, ∀ᵐ x ∂volume.restrict Ω, f x ξ = g x ξ := by
    intro ξ _
    have h1 := ae_eq_of_forall_ratBox_lintegral_eq hΩ (hf.1 ξ).ennreal_ofReal
      (hg.1 ξ).ennreal_ofReal (hfin ξ) (h ξ)
    filter_upwards [h1, hgr] with x hx hxg
    exact (ENNReal.ofReal_eq_ofReal_iff (hxg.1.2.2.2.2 ξ).1 (hxg.2.2.2.2.2 ξ).1).1 hx
  have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ ∈ D, f x ξ = g x ξ := (ae_ball_iff hDc).2 hD
  filter_upwards [hall, hgr] with x hx hxg
  intro ξ
  exact congrFun (Continuous.ext_on hDd hxg.1.2.2.2.1 hxg.2.2.2.2.1 hx) ξ

end GClosure.Registry
