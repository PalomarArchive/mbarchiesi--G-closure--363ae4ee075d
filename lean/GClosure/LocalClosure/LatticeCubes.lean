module

public import GClosure.LocalClosure.BlowUpBasics

@[expose] public section

/-!
# Translating cubes by microscopic periods

Given two cubes with strictly different side lengths, the smaller one can
eventually be moved inside the larger one by an integer number of periods in
each coordinate. The translation preserves the rescaled density exactly.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization.Variational (intShiftVecN)

variable {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ} {f : Vec n → Mat m n → ℝ}

/-- Spatial dilation by a positive integer preserves the same growth data. -/
theorem HasPGrowth.nat_dilation (hg : HasPGrowth f p α₁ α₂ α₃) {j : ℕ} (hj : 0 < j) :
    HasPGrowth (fun x A => f ((j : ℝ) • x) A) p α₁ α₂ α₃ := by
  have hmap := GClosure.Homogenization.Variational.quasiMeasurePreserving_smul_of_pos n
    (Nat.cast_pos.mpr hj)
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hmap.ae hg.2.2.2.1, hmap.ae hg.2.2.2.2⟩

/-- Restrict the global Carathéodory and growth conditions to any set. -/
theorem IsPeriodicCaratheodoryDensity.inGrowthClassOn (hf : IsPeriodicCaratheodoryDensity f)
    (hg : HasPGrowth f p α₁ α₂ α₃) (U : Set (Vec n)) :
    InGrowthClassOn p α₁ α₂ α₃ U f := by
  refine ⟨fun A => (hf.2.1 A).restrict, ae_restrict_of_ae ?_⟩
  filter_upwards [hf.1, hf.2.2.1, hg.2.2.2.1, hg.2.2.2.2] with x hn hc hl hu
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hc, fun A => ⟨hn A, hl A, hu A⟩⟩

private theorem translated_cube_subset {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    {z y : Vec n} (hz : ∀ i, y i ≤ z i ∧ z i ≤ y i + (s - r)) :
    affMap r z '' supercellOpen n 1 ⊆ affMap s y '' supercellOpen n 1 := by
  have hs := hr.trans hrs
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨s⁻¹ • (affMap r z v - y), ?_, affMap_inv hs.ne' _ _⟩
  intro i
  have hvi : v i ∈ Ioo (0 : ℝ) 1 := hv i
  change s⁻¹ * (r * v i + z i - y i) ∈ Ioo (0 : ℝ) 1
  rw [inv_mul_eq_div]
  exact ⟨div_pos (by linarith [(hz i).1, mul_pos hr hvi.1]) hs,
    (div_lt_one hs).2 (by linarith [(hz i).2, mul_lt_mul_of_pos_left hvi.2 hr])⟩

/-- For large scales translate the first cube inside the second by periods
of the microscopic density. Earlier cubes can be placed at the second corner. -/
theorem exists_periodic_cube_translations (hf : IsPeriodicCaratheodoryDensity f)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (x y : Vec n) {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) :
    ∃ z : ℕ → Vec n,
      (∀ k, affMap r (z k) '' supercellOpen n 1 ⊆ affMap s y '' supercellOpen n 1) ∧
      ∀ᶠ k in atTop, ∀ v A, f ((j k : ℝ) • affMap r x v) A =
        f ((j k : ℝ) • affMap r (z k) v) A := by
  have hd := sub_pos.mpr hrs
  let c (k : ℕ) := (j k : ℝ)
  let a (k : ℕ) (i : Fin n) : ℤ := ⌈(y i - x i) * c k⌉
  let z (k : ℕ) : Vec n := if 1 / (s - r) < c k then
      fun i => x i + (a k i : ℝ) / c k else y
  have hpos {k : ℕ} (hk : 1 / (s - r) < c k) := (one_div_pos.mpr hd).trans hk
  refine ⟨z, fun k => translated_cube_subset hr hrs ?_, ?_⟩
  · intro i
    dsimp only [z]
    split_ifs with hk
    · have h₁ : y i - x i ≤ (a k i : ℝ) / c k := (le_div_iff₀ (hpos hk)).2 (Int.le_ceil _)
      have h₂ : (a k i : ℝ) / c k ≤ y i - x i + (s - r) := by
        apply (div_le_iff₀ (hpos hk)).2
        have hδ := (div_lt_iff₀ hd).1 hk
        dsimp only [a]
        linarith [Int.ceil_lt_add_one ((y i - x i) * c k)]
      constructor <;> linarith
    · exact ⟨le_rfl, le_add_of_nonneg_right hd.le⟩
  · have hc : Tendsto c atTop atTop := tendsto_natCast_atTop_atTop.comp hj
    filter_upwards [hc.eventually (eventually_gt_atTop (1 / (s - r)))] with k hk v A
    have hper : IsPeriodicOnSupercell 1 (fun t => f t A) := by
      intro t i
      simpa only [Nat.cast_one] using hf.2.2.2 A t i
    have heq : c k • affMap r (z k) v = c k • affMap r x v + intShiftVecN 1 (a k) := by
      ext i
      simp only [affMap, z, ite_eq_left hk, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
        intShiftVecN, Nat.cast_one, mul_one]
      rw [mul_add, mul_add, mul_div_cancel₀ _ (hpos hk).ne', mul_add]
      ring
    change f (c k • affMap r x v) A = f (c k • affMap r (z k) v) A
    rw [heq]
    exact (hper.add_intShiftVecN _ _).symm

end GClosure.Registry
