module

public import GClosure.LocalClosure.Definitions
import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/-!
# Uniform finite-supercell approximation (7.2)

Suppose that, for each k, a density defeats every period from 1 to k + 1.
Choose a near minimizer for each density. Lemma 3.1 gives a subsequence
of competitors with a common slope bound, keeping their original periods.

Cover the triples of anchored map, tile energy and homogenized energy by
finitely many small balls. Infinitely many densities meet the same set of
balls. The tile comparison from Proposition 5.1 transfers one good period
to a later term for which that period was forbidden. This proves (7.2)
without assuming integral Γ-compactness.
-/

open MeasureTheory Set Filter Topology
open GClosure.Foundations GClosure.Homogenization GClosure.Compactness
open scoped ENNReal NNReal

namespace GClosure.Homogenization.Variational

/-- A finite cover of the triplets (map, tile energy, homogenized energy)
gives an infinite class of comparable graphs. No continuity of the energies is needed. -/
private theorem repeated_graph {X : Type} [PseudoMetricSpace X]
    (hX : IsCompact (univ : Set X)) (x₀ : X)
    (F : ℕ → X → ℝ≥0∞) (H : ℕ → ℝ≥0∞)
    {T B : ℝ≥0∞} (hT : T ≠ ⊤) (hB : B ≠ ⊤)
    (hf : ∀ i x, F i x ≤ T) (hh : ∀ i, H i ≤ B) {η : ℝ} (hη : 0 < η) :
    ∃ i : ℕ, ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ H i ≤ H j + ENNReal.ofReal η ∧
      ∀ x : X, ∃ y : X, dist y x ≤ η ∧ F j y ≤ F i x + ENNReal.ofReal η := by
  classical
  let P (i : ℕ) (x : X) := (x, (F i x).toReal, (H i).toReal)
  have hc := hX.prod ((isCompact_Icc (a := 0) (b := T.toReal)).prod
    (isCompact_Icc (a := 0) (b := B.toReal)))
  obtain ⟨S, -, hS, hcover⟩ := hc.finite_cover_balls (half_pos hη)
  have : Finite S := hS
  let code (i : ℕ) : Set S := {s | ∃ x, dist (P i x) s.val < η / 2}
  obtain ⟨c, hc'⟩ := Finite.exists_infinite_fiber code
  have hinf := Set.infinite_coe_iff.mp hc'
  obtain ⟨i, hi⟩ := hinf.nonempty
  refine ⟨i, fun N => ?_⟩
  obtain ⟨j, hj, hjN⟩ := hinf.exists_gt N
  have heq : code i = code j := (show code i = c from hi).trans (show code j = c from hj).symm
  have hclose : ∀ x, ∃ y, dist y x ≤ η ∧
      |(F j y).toReal - (F i x).toReal| ≤ η ∧ |(H j).toReal - (H i).toReal| ≤ η := by
    intro x
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (hcover (show P i x ∈ _ from
      ⟨mem_univ _, ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hT (hf i x)⟩,
        ENNReal.toReal_nonneg, ENNReal.toReal_mono hB (hh i)⟩))
    have hm : (⟨s, hs⟩ : S) ∈ code i := ⟨x, hxs⟩
    rw [heq] at hm
    obtain ⟨y, hy⟩ := hm
    have d : dist (P j y) (P i x) ≤ η := by
      rw [← add_halves η]
      exact (dist_triangle_right _ _ s).trans (add_le_add hy.le (Metric.mem_ball.mp hxs).le)
    simp only [P, Prod.dist_eq, max_le_iff, Real.dist_eq] at d
    exact ⟨y, d⟩
  have convert_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
      (h : a.toReal - b.toReal ≤ η) : a ≤ b + ENNReal.ofReal η := by
    have e := ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp h)
    rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg hη.le, ENNReal.ofReal_toReal ha,
      ENNReal.ofReal_toReal hb] at e
  obtain ⟨_, -, -, hh'⟩ := hclose x₀
  refine ⟨j, hjN.le, convert_le (ne_top_of_le_ne_top hB (hh i))
    (ne_top_of_le_ne_top hB (hh j)) (by linarith [(abs_le.mp hh').1]), fun x => ?_⟩
  obtain ⟨y, hy, hx, -⟩ := hclose x
  exact ⟨y, hy, convert_le (ne_top_of_le_ne_top hT (hf j y))
    (ne_top_of_le_ne_top hT (hf i x)) (abs_le.mp hx).2⟩

/-- Along any sequence of densities, a single index supplies comparisons to
arbitrarily late terms, uniformly on the bounded-slope class. -/
private theorem tile_recurrence {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) (f : ℕ → PeriodicDensity m n)
    (hf : ∀ i, HasUpperPGrowth (f i) p C) (ξ : Mat m n) :
    ∃ i : ℕ, ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      homogenizedEnergy p (f i) ξ ≤ homogenizedEnergy p (f j) ξ + ENNReal.ofReal η ∧
      ∀ u : SobolevMap m n (cube n 1) p, IsAnchoredBoundedSlope M u →
        ∃ v : SobolevMap m n (cube n 1) p, IsAnchoredBoundedSlope M v ∧
          (∀ a, ∀ x ∈ cube n 1, |(v a).toFun x - (u a).toFun x| ≤ η) ∧
          functional (f j) (cube n 1) v ≤ functional (f i) (cube n 1) u + ENNReal.ofReal η := by
  classical
  let X := {u : SobolevMap m n (cube n 1) p // IsAnchoredBoundedSlope M u}
  let : PseudoMetricSpace X := PseudoMetricSpace.induced (anchoredValueBCF hM) inferInstance
  obtain ⟨T, hT, hbound⟩ := exists_uniform_functional_bound_of_isAnchoredBoundedSlope
    (m := m) (n := n) (p := p) C M
  have hK : IsSeqCompact (univ : Set X) := isSeqCompact_anchoredValues hM
  obtain ⟨i, hi⟩ := repeated_graph hK.isCompact
    ⟨zeroSobolevMap m n p, isAnchoredBoundedSlope_zero hM⟩
    (fun k (x : X) => functional (f k) (cube n 1) x.val)
    (fun k => homogenizedEnergy p (f k) ξ) hT ENNReal.ofReal_ne_top
    (fun k x => hbound _ (hf k) _ x.property)
    (fun k => (homogenizedEnergy_le_cellEnergy (f k) (le_refl 1) ξ).trans
      (cellEnergy_le_of_upper_growth p _ (hf k) (le_refl 1) ξ)) hη
  refine ⟨i, fun N => ?_⟩
  obtain ⟨j, hj, hh, h⟩ := hi N
  refine ⟨j, hj, hh, fun u hu => ?_⟩
  obtain ⟨v, hd, he⟩ := h ⟨u, hu⟩
  exact ⟨v.val, v.property, fun a _ hx =>
    (abs_sub_le_dist_anchoredValueBCF hM v ⟨u, hu⟩ a hx).trans hd, he⟩

/-- A sequence whose first k+1 periods all miss the tolerance cannot exist. -/
private theorem no_bad_sequence {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (f : ℕ → PeriodicDensity m n) {α₁ α₂ C : ℝ}
    (hf : ∀ k, HasPGrowth (f k) p α₁ α₂ C) (ξ : Mat m n)
    {ε : ℝ} (hε : 0 < ε)
    (hbad : ∀ k j : ℕ, 1 ≤ j → j ≤ k + 1 →
      homogenizedEnergy p (f k) ξ + ENNReal.ofReal ε < cellEnergy p (f k) j ξ) :
    False := by
  have hC := (hf 0).alpha3_pos.le
  let B := C * (1 + frobeniusNorm ξ ^ p.toReal)
  have hB : 0 ≤ B := mul_nonneg hC
    (add_nonneg zero_le_one (Real.rpow_nonneg (frobeniusNorm_nonneg _) _))
  have he : 0 < ε / 5 := by positivity
  let e := ENNReal.ofReal (ε / 5)
  have he' : e ≠ 0 := (ENNReal.ofReal_pos.mpr he).ne'
  -- An energy strictly below H + e can be achieved by a single periodic map.
  have hexc : ∀ k, ∃ (L : {l : ℕ // 1 ≤ l}) (φ : PeriodicCorrector m n p L.val),
      supercellEnergy (f k) L.val ξ φ ≤ homogenizedEnergy p (f k) ξ + e := by
    intro k
    have hlt : homogenizedEnergy p (f k) ξ < homogenizedEnergy p (f k) ξ + e :=
      ENNReal.lt_add_right (homogenizedEnergy_ne_top_of_upper_growth p _ (hf k).upper ξ) he'
    obtain ⟨L, hL⟩ := iInf_lt_iff.mp hlt
    obtain ⟨φ, hφ⟩ := iInf_lt_iff.mp hL
    exact ⟨L, φ, hφ.le⟩
  choose L φ hφ using hexc
  have hE : ∀ k, supercellEnergy (f k) (L k).val ξ (φ k) ≤ ENNReal.ofReal (B + ε / 5) := by
    intro k
    rw [ENNReal.ofReal_add hB he.le]
    exact (hφ k).trans (add_le_add ((homogenizedEnergy_le_cellEnergy _ (le_refl 1) ξ).trans
      (cellEnergy_le_of_upper_growth p _ (hf k).upper (le_refl 1) ξ)) le_rfl)
  obtain ⟨σ, M, ψ, hσ, hM, hlip, hgrad, hen⟩ :=
    exists_bounded_slope_replacement_varying hp hp_top (L := fun k => (L k).val)
      (fun k => (L k).property) hf ξ φ (add_nonneg hB he.le) hE he
  have hK := add_nonneg hM.le (matAbsSum_nonneg ξ)
  obtain ⟨δ, hδ, hδ', hcol⟩ := exists_tile_collar (m := m) (n := n) (p := p) hC hK he
  let η := min δ (ε / 5)
  have hη : 0 < η := lt_min hδ he
  have hηe : ENNReal.ofReal η ≤ e := ENNReal.ofReal_le_ofReal (min_le_right _ _)
  obtain ⟨i, hi⟩ := tile_recurrence (p := p) hK hη
    (fun k => f (σ k)) (fun k => (hf (σ k)).upper) ξ
  obtain ⟨j, hj, hhom, hcomp⟩ := hi (L (σ i)).val
  have htransfer := cellEnergy_le_of_tile_comparison (g := f (σ i)) hp_top hC
    (hf (σ j)).upper (L (σ i)).property ξ (ψ i) hM.le (hlip i) (hgrad i) hδ hδ'
    (show η ≤ δ from min_le_left _ _) hcomp
  have hle : (L (σ i)).val ≤ σ j + 1 := hj.trans ((hσ.id_le j).trans (Nat.le_succ _))
  have h5 : e + e + e + (e + e) = ENNReal.ofReal ε := by
    unfold e
    rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add (by linarith) he.le,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  apply (hbad (σ j) _ (L (σ i)).property hle).not_ge
  calc
    _ ≤ _ := htransfer
    _ ≤ (homogenizedEnergy p (f (σ j)) ξ + e + e + e) + (e + e) :=
      add_le_add ((hen i).trans (add_le_add ((hφ (σ i)).trans
        (add_le_add (hhom.trans (add_le_add le_rfl hηe)) le_rfl)) le_rfl))
          (add_le_add hηe hcol)
    _ = _ := by rw [← h5]; ring

end GClosure.Homogenization.Variational

namespace GClosure.Registry

/-- The homogenized energy of a periodic Carathéodory density of upper `p`-growth is finite. -/
theorem homogenizedEnergy_ne_top_of_hasUpperPGrowth {m n : ℕ} {p : ℝ≥0∞}
    {f : Vec n → Mat m n → ℝ} (hf : IsPeriodicCaratheodoryDensity f) {C : ℝ}
    (hup : HasUpperPGrowth f p C) (ξ : Mat m n) : homogenizedEnergy p f ξ ≠ ⊤ := by
  rw [homogenizedEnergy_eq p f hf]
  exact GClosure.Homogenization.Variational.homogenizedEnergy_ne_top_of_upper_growth p _
    (hup.toVariational (hf := hf)) ξ

/-- **Claim (7.2)**. For every fixed slope and positive tolerance, one finite
range of periods suffices for the whole growth class. -/
theorem uniform_finite_supercell_approximation : UniformFiniteSupercellApproximation := by
  intro m n p _ hp hp_top α₁ α₂ α₃ ξ ε hε
  by_contra hcon
  push Not at hcon
  choose f hper hgr hlt using fun k : ℕ => hcon (k + 1) (by omega)
  apply Variational.no_bad_sequence hp hp_top.ne (fun k => toPeriodicDensity (f k) (hper k))
    (fun k => (hgr k).toVariational) ξ hε
  intro k j hj hjk
  rw [← cellEnergy_eq, ← homogenizedEnergy_eq]
  exact lt_of_lt_of_le (hlt k)
    (iInf_le (fun l : {l : ℕ // 1 ≤ l ∧ l ≤ k + 1} => cellEnergy p (f k) l.val ξ)
      ⟨j, hj, hjk⟩)

end GClosure.Registry
