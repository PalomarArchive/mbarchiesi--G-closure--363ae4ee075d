module

public import GClosure.LocalClosure.Definitions

@[expose] public section

/-!
# Correction to exact volume fractions

Measure-theoretic part of the correction to exact fractions in Step 1 of the proof of
Theorem 1.1 (the partitions of (6.7), `eq:gclosure-change-set`): a measurable phase map
`χ : Vec n → Fin N` can be modified on a subset of the unit cube `Q = (0,1)^n` of measure at most
`∑ i, |phaseFraction χ i - t i|` so that its phase fractions become exactly a prescribed fraction
vector `t`. The key tool is that Lebesgue measure on `Q` is non-atomic in the strong form
`exists_subset_volume_eq` (proved by the intermediate value theorem for
`s ↦ volume (R ∩ {x | x 0 < s})`, which is `1`-Lipschitz).

Note. The paper does not state this correction as a separate lemma: it is carried out in Step 1
of the proof of Theorem 1.1, with the estimate (6.7), `eq:gclosure-change-set`, and is used again
in the proof of Corollary 6.3.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- The slab `{s ≤ x i₀ < s'}` meets the unit cube in a set of measure at most `s' - s`. -/
lemma volume_cube_slab_le {n : ℕ} (i₀ : Fin n) {s s' : ℝ} :
    volume (supercellOpen n 1 ∩ {x : Vec n | s ≤ x i₀ ∧ x i₀ < s'}) ≤ ENNReal.ofReal (s' - s) := by
  classical
  have hsub : supercellOpen n 1 ∩ {x : Vec n | s ≤ x i₀ ∧ x i₀ < s'} ⊆
      Set.pi Set.univ (fun j => if j = i₀ then Ico s s' else Ioo (0 : ℝ) 1) := by
    intro x hx j _
    by_cases hj : j = i₀
    · subst hj; simp only [ite_true]; exact ⟨hx.2.1, hx.2.2⟩
    · simp only [hj, ite_false]; exact hx.1 j
  refine (measure_mono hsub).trans (le_of_eq ?_)
  change Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  have : ∀ j, (volume : Measure ℝ) (if j = i₀ then Ico s s' else Ioo (0 : ℝ) 1) =
      if j = i₀ then ENNReal.ofReal (s' - s) else 1 := by
    intro j; split_ifs <;> simp [Real.volume_Ico, Real.volume_Ioo]
  simp_rw [this]
  rw [Finset.prod_ite_eq' Finset.univ i₀]
  simp

/-- A measurable subset of the unit cube contains measurable subsets of every smaller measure. -/
theorem exists_subset_volume_eq {n : ℕ} (hn : 0 < n) {R : Set (Vec n)} (hR : MeasurableSet R)
    (hRQ : R ⊆ supercellOpen n 1) {c : ℝ≥0∞} (hc : c ≤ volume R) :
    ∃ B ⊆ R, MeasurableSet B ∧ volume B = c := by
  set i₀ : Fin n := ⟨0, hn⟩
  have hQ : volume (supercellOpen n 1) = 1 := by
    rw [volume_supercellOpen n zero_le_one]; simp
  have hfin : ∀ T ⊆ supercellOpen n 1, volume T ≠ ∞ := fun T hT =>
    ne_top_of_le_ne_top (by rw [hQ]; exact ENNReal.one_ne_top) (measure_mono hT)
  let g : ℝ → ℝ := fun s => (volume (R ∩ {x : Vec n | x i₀ < s})).toReal
  have hmono : ∀ s s', s ≤ s' → g s ≤ g s' ∧ g s' ≤ g s + (s' - s) := by
    intro s s' hss
    have h1 : volume (R ∩ {x : Vec n | x i₀ < s}) ≤ volume (R ∩ {x : Vec n | x i₀ < s'}) :=
      measure_mono (inter_subset_inter_right _ fun x (hx : x i₀ < s) => lt_of_lt_of_le hx hss)
    have h2 : volume (R ∩ {x : Vec n | x i₀ < s'}) ≤
        volume (R ∩ {x : Vec n | x i₀ < s}) + ENNReal.ofReal (s' - s) := by
      refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
        (add_le_add le_rfl (volume_cube_slab_le i₀ (s := s) (s' := s'))))
      intro x hx
      by_cases h : x i₀ < s
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨hRQ hx.1, not_lt.mp h, hx.2⟩
    have hf1 := hfin _ ((inter_subset_left).trans hRQ : R ∩ {x : Vec n | x i₀ < s} ⊆ _)
    have hf2 := hfin _ ((inter_subset_left).trans hRQ : R ∩ {x : Vec n | x i₀ < s'} ⊆ _)
    refine ⟨ENNReal.toReal_mono hf2 h1, ?_⟩
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, ENNReal.ofReal_ne_top⟩) h2
    rwa [ENNReal.toReal_add hf1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hss)] at this
  have hlip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun s s' => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total s s' with h | h
    · obtain ⟨a, b⟩ := hmono s s' h
      rw [abs_le, abs_sub_comm s s', abs_of_nonneg (by linarith)]; constructor <;> linarith
    · obtain ⟨a, b⟩ := hmono s' s h
      rw [abs_le, abs_of_nonneg (by linarith : (0:ℝ) ≤ s - s')]; constructor <;> linarith
  have hg0 : g 0 = 0 := by
    have : R ∩ {x : Vec n | x i₀ < 0} = ∅ := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro hx; exact (hRQ hx i₀).1.le
    simp [g, this]
  have hg1 : g 1 = (volume R).toReal := by
    have : R ∩ {x : Vec n | x i₀ < 1} = R := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]
      intro hx; exact (hRQ hx i₀).2
    simp [g, this]
  have hcR : c ≠ ∞ := ne_top_of_le_ne_top (hfin R hRQ) hc
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hlip.continuous.continuousOn
    (show c.toReal ∈ Icc (g 0) (g 1) by
      rw [hg0, hg1]; exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono (hfin R hRQ) hc⟩)
  refine ⟨R ∩ {x : Vec n | x i₀ < s}, inter_subset_left,
    hR.inter (measurableSet_lt (measurable_pi_apply i₀) measurable_const), ?_⟩
  rw [← ENNReal.ofReal_toReal (hfin _ ((inter_subset_left).trans hRQ)),
    ← ENNReal.ofReal_toReal hcR]
  exact congrArg ENNReal.ofReal hs


/-- Finitely many pairwise disjoint measurable subsets of a measurable subset `R` of the unit cube
with prescribed measures `d j` (`j ∈ s`), provided `∑ j ∈ s, d j ≤ volume R`. -/
theorem exists_disjoint_subsets_volume_eq {n : ℕ} (hn : 0 < n) {ι : Type*} [DecidableEq ι]
    (d : ι → ℝ≥0∞) (s : Finset ι) {R : Set (Vec n)} (hR : MeasurableSet R)
    (hRQ : R ⊆ supercellOpen n 1) (hd : ∑ j ∈ s, d j ≤ volume R) :
    ∃ S : ι → Set (Vec n), (∀ j, MeasurableSet (S j)) ∧ (∀ j, S j ⊆ R) ∧
      (∀ j ∈ s, volume (S j) = d j) ∧ (∀ j ∉ s, S j = ∅) ∧ Pairwise (Function.onFun Disjoint S) := by
  have hQ : volume (supercellOpen n 1) = 1 := by
    rw [volume_supercellOpen n zero_le_one]; simp
  have hRfin : volume R ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [hQ]; exact ENNReal.one_ne_top) (measure_mono hRQ)
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ => empty_subset _, by simp,
      fun _ _ => rfl, fun _ _ _ => Set.empty_disjoint _⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hd
    obtain ⟨S, hSm, hSR, hSv, hSe, hSd⟩ := ih (le_trans le_add_self hd)
    set U := ⋃ j ∈ s, S j with hU
    have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun j _ => hSm j
    have hUR : U ⊆ R := iUnion₂_subset fun j _ => hSR j
    have hUv : volume U = ∑ j ∈ s, d j := by
      rw [hU, measure_biUnion_finset (fun j _ k _ hjk => hSd hjk) (fun j _ => hSm j)]
      exact Finset.sum_congr rfl hSv
    have hsfin : ∑ j ∈ s, d j ≠ ∞ := ne_top_of_le_ne_top hRfin (le_trans le_add_self hd)
    have hle : d a ≤ volume (R \ U) := by
      rw [measure_sdiff hUR hUm.nullMeasurableSet (hUv ▸ hsfin), hUv]
      exact ENNReal.le_sub_of_add_le_left hsfin (by rwa [add_comm])
    obtain ⟨B, hBsub, hBm, hBv⟩ :=
      exists_subset_volume_eq hn (hR.diff hUm) (sdiff_subset.trans hRQ) hle
    refine ⟨fun j => if j = a then B else S j, fun j => ?_, fun j => ?_, fun j hj => ?_,
      fun j hj => ?_, fun j k hjk => ?_⟩
    · dsimp only; split_ifs; exacts [hBm, hSm j]
    · dsimp only; split_ifs; exacts [hBsub.trans sdiff_subset, hSR j]
    · dsimp only
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · simp [hBv]
      · rw [ite_eq_right_iff.mpr (by rintro rfl; exact absurd hj' ha)]; exact hSv j hj'
    · have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      simp only [hja, ite_false]; exact hSe j fun h => hj (Finset.mem_insert_of_mem h)
    · have key : ∀ k, k ≠ a → Disjoint B (S k) := by
        intro k _
        by_cases hk : k ∈ s
        · exact Disjoint.mono_left hBsub (disjoint_sdiff_left.mono_right
            (subset_biUnion_of_mem (u := S) hk))
        · rw [hSe k hk]; exact Set.disjoint_empty _
      simp only [Function.onFun]
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hjk
      · exact key k h2
      · exact (key j h1).symm
      · exact hSd hjk

/-- **Correction to exact fractions** (measure-theoretic part of Step 1 of the proof of
Theorem 1.1, (6.7)): a measurable phase map
on the unit cube can be modified, only inside the cube and on a set of measure at most
`∑ i, |phaseFraction χ i - t i|`, so that its phase fractions become exactly `t`. -/
theorem exists_exact_fraction_correction' {n N : ℕ} (hn : 0 < n) (χ : Vec n → Fin N)
    (hχ : Measurable χ) (t : Fin N → ℝ) (ht : IsFractionVector t) :
    ∃ χ' : Vec n → Fin N, Measurable χ' ∧ (∀ i, phaseFraction χ' i = t i) ∧
      (volume (supercellOpen n 1 ∩ {x | χ' x ≠ χ x})).toReal ≤ ∑ i, |phaseFraction χ i - t i| ∧
      ∀ x ∉ supercellOpen n 1, χ' x = χ x := by
  classical
  set Q := supercellOpen n 1 with hQdef
  have hQm : MeasurableSet Q := measurableSet_supercellOpen n 1
  have hQ : volume Q = 1 := by
    rw [hQdef, volume_supercellOpen n zero_le_one]; simp
  have hfin : ∀ T ⊆ Q, volume T ≠ ∞ := fun T hT =>
    ne_top_of_le_ne_top (by rw [hQ]; exact ENNReal.one_ne_top) (measure_mono hT)
  set A : Fin N → Set (Vec n) := fun i => Q ∩ χ ⁻¹' {i} with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i => hQm.inter (hχ (measurableSet_singleton i))
  have hAQ : ∀ i, A i ⊆ Q := fun i => inter_subset_left
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Disjoint.mono inter_subset_right inter_subset_right
      ((disjoint_singleton.mpr hij).preimage χ)
  have hAsum : ∑ i, volume (A i) = 1 := by
    have hU := measure_iUnion (μ := volume) hAd hAm
    rw [tsum_fintype] at hU
    rw [← hQ, ← hU]
    congr 1
    ext x; simp [A]
  set T : Fin N → ℝ≥0∞ := fun i => ENNReal.ofReal (t i) with hT
  have hTsum : ∑ i, T i = 1 := by
    rw [hT, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => ht.1 i), ht.2, ENNReal.ofReal_one]
  set e : Fin N → ℝ≥0∞ := fun i => volume (A i) - T i with he
  set d : Fin N → ℝ≥0∞ := fun i => T i - volume (A i) with hd
  have hed : ∑ i, d i = ∑ i, e i := by
    have h1 : ∑ i, (volume (A i) + d i) = ∑ i, (T i + e i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hd, he, add_tsub_eq_max, max_comm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hAsum, hTsum] at h1
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1
  -- removed parts `Rp i ⊆ A i` of measure `e i`
  have hRex : ∀ i, ∃ B ⊆ A i, MeasurableSet B ∧ volume B = e i := fun i =>
    exists_subset_volume_eq hn (hAm i) (hAQ i) tsub_le_self
  choose Rp hRpA hRpm hRpv using hRex
  set R := ⋃ i, Rp i with hRdef
  have hRm : MeasurableSet R := MeasurableSet.iUnion hRpm
  have hRQ : R ⊆ Q := iUnion_subset fun i => (hRpA i).trans (hAQ i)
  have hRpd : Pairwise (Function.onFun Disjoint Rp) := fun i j hij =>
    Disjoint.mono (hRpA i) (hRpA j) (hAd hij)
  have hRv : volume R = ∑ i, e i := by
    rw [hRdef, measure_iUnion hRpd hRpm, tsum_fintype]; exact Finset.sum_congr rfl fun i _ => hRpv i
  obtain ⟨S, hSm, hSR, hSv, -, hSd⟩ :=
    exists_disjoint_subsets_volume_eq hn d Finset.univ hRm hRQ (by rw [hRv, hed])
  set U := ⋃ j, S j with hUdef
  have hUm : MeasurableSet U := MeasurableSet.iUnion hSm
  have hUR : U ⊆ R := iUnion_subset hSR
  have hUv : volume U = volume R := by
    rw [hUdef, measure_iUnion hSd hSm, tsum_fintype, hRv, ← hed]
    exact Finset.sum_congr rfl fun j _ => hSv j (Finset.mem_univ j)
  have hRU : volume (R \ U) = 0 := by
    rw [measure_sdiff hUR hUm.nullMeasurableSet (hfin U (hUR.trans hRQ)), hUv, tsub_self]
  -- the corrected phase map
  let χ' : Vec n → Fin N := fun x => if h : ∃ j, x ∈ S j then h.choose else χ x
  have hχ'S : ∀ j x, x ∈ S j → χ' x = j := by
    intro j x hx
    have h : ∃ j, x ∈ S j := ⟨j, hx⟩
    simp only [χ', h, ↓reduceDIte]
    by_contra hne
    exact Set.disjoint_left.mp (hSd hne) h.choose_spec hx
  have hχ'U : ∀ x, x ∉ U → χ' x = χ x := by
    intro x hx
    have h : ¬ ∃ j, x ∈ S j := fun ⟨j, hj⟩ => hx (mem_iUnion.mpr ⟨j, hj⟩)
    simp only [χ', h, ↓reduceDIte]
  have hpre : ∀ i, χ' ⁻¹' {i} = S i ∪ (χ ⁻¹' {i} \ U) := by
    intro i; ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, Set.mem_sdiff]
    constructor
    · intro hx
      by_cases hU : x ∈ U
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hU
        rw [hχ'S j x hj] at hx; subst hx; exact Or.inl hj
      · rw [hχ'U x hU] at hx; exact Or.inr ⟨hx, hU⟩
    · rintro (hx | ⟨hx, hU⟩)
      · exact hχ'S i x hx
      · rw [hχ'U x hU]; exact hx
  have hχ'm : Measurable χ' := by
    refine measurable_to_countable' fun i => ?_
    rw [hpre i]
    exact (hSm i).union ((hχ (measurableSet_singleton i)).diff hUm)
  refine ⟨χ', hχ'm, fun i => ?_, ?_, fun x hx => hχ'U x fun hU => hx (hRQ (hUR hU))⟩
  · -- exact fractions
    have hset : Q ∩ χ' ⁻¹' {i} = S i ∪ (A i \ U) := by
      rw [hpre i, inter_union_distrib_left, inter_eq_right.mpr ((hSR i).trans hRQ)]
      simp only [A, inter_sdiff_assoc]
    have hdisj : Disjoint (S i) (A i \ U) :=
      Set.disjoint_left.mpr fun x hx hx' => hx'.2 (mem_iUnion.mpr ⟨i, hx⟩)
    have hAU : volume (A i \ U) = volume (A i \ R) := by
      refine le_antisymm ?_ (measure_mono (sdiff_subset_sdiff_right hUR))
      calc volume (A i \ U) ≤ volume ((A i \ R) ∪ (R \ U)) := by
            refine measure_mono fun x hx => ?_
            by_cases hxR : x ∈ R
            · exact Or.inr ⟨hxR, hx.2⟩
            · exact Or.inl ⟨hx.1, hxR⟩
        _ ≤ volume (A i \ R) + volume (R \ U) := measure_union_le _ _
        _ = volume (A i \ R) := by rw [hRU, add_zero]
    have hAR : A i \ R = A i \ Rp i := by
      ext x
      simp only [Set.mem_sdiff, hRdef, mem_iUnion, not_exists]
      constructor
      · exact fun h => ⟨h.1, h.2 i⟩
      · refine fun h => ⟨h.1, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; exact h.2 hj
        · exact Set.disjoint_left.mp (hAd hji) (hRpA j hj) h.1
    have hvol : volume (Q ∩ χ' ⁻¹' {i}) = T i := by
      rw [hset, measure_union hdisj ((hAm i).diff hUm), hAU, hAR,
        measure_sdiff (hRpA i) (hRpm i).nullMeasurableSet (hfin _ ((hRpA i).trans (hAQ i))),
        hSv i (Finset.mem_univ i), hRpv i]
      simp only [hd, he]
      rcases le_total (volume (A i)) (T i) with h | h
      · rw [tsub_eq_zero_of_le h, tsub_zero, tsub_add_cancel_of_le h]
      · rw [tsub_eq_zero_of_le h, zero_add, ENNReal.sub_sub_cancel (hfin _ (hAQ i)) h]
    simp only [phaseFraction, ← hQdef, hvol, hT, ENNReal.toReal_ofReal (ht.1 i)]
  · -- measure of the modified set
    have hsub : Q ∩ {x | χ' x ≠ χ x} ⊆ R := by
      intro x hx
      by_contra hxR
      exact hx.2 (hχ'U x fun hU => hxR (hUR hU))
    refine ENNReal.toReal_le_of_le_ofReal
      (Finset.sum_nonneg fun i _ => abs_nonneg _) ((measure_mono hsub).trans ?_)
    rw [hRv, ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [he, hT, phaseFraction, ← hQdef]
    rw [← ENNReal.ofReal_toReal (hfin _ (hAQ i)), ← ENNReal.ofReal_sub _ (ht.1 i),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- **Correction to exact fractions** (measure-theoretic part of Step 1 of the proof of
Theorem 1.1, (6.7)): a measurable phase map
can be modified on a subset of the unit cube of measure at most `∑ i, |phaseFraction χ i - t i|`
so that its phase fractions become exactly the prescribed fraction vector `t`. -/
theorem exists_exact_fraction_correction {n N : ℕ} (hn : 0 < n) (χ : Vec n → Fin N)
    (hχ : Measurable χ) (t : Fin N → ℝ) (ht : IsFractionVector t) :
    ∃ χ' : Vec n → Fin N, Measurable χ' ∧ (∀ i, phaseFraction χ' i = t i) ∧
      (volume (supercellOpen n 1 ∩ {x | χ' x ≠ χ x})).toReal ≤ ∑ i, |phaseFraction χ i - t i| :=
  let ⟨χ', h1, h2, h3, _⟩ := exists_exact_fraction_correction' hn χ hχ t ht
  ⟨χ', h1, h2, h3⟩

end GClosure.Registry
