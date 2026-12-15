module

public import GClosure.Homogenization.VariationalModel

@[expose] public section

/-!
# Reduction of Theorem 2.1 to two comparison estimates

This file contains the limit bookkeeping of the proof of Theorem 2.1
(`thm:main` in `G_closure.tex`) for the genuine `ℝ≥0∞`-valued cell and
homogenized energies of `VariationalModel.lean`.

It proves that the conclusion of Theorem 2.1 follows from

* `LowerComparison`: along every subsequence of densities and every choice of
  periods `L k ≥ 1`, frequently `c_{L k}(f) ≤ c_{L k}(f_{σ k}) + ε`
  (the common content of Proposition 5.1 and of the lower bound in
  Proposition 5.3);
* `UpperComparison`: for each fixed period, eventually
  `c_L(f_k) ≤ c_L(f) + ε` (the upper bound in Proposition 5.3).

In this file both estimates are hypotheses. They are proved from Γ-convergence in
`LowerComparison.lean` (`lowerComparison_of_gammaConverges`) and `UpperComparison.lean`
(`upperComparison_of_gammaConverges`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Homogenization.Variational

/-- Lower comparison with varying periods: the common analytic content of
Proposition 5.1 and of the lower bound in Proposition 5.3. -/
def LowerComparison {m n : ℕ} (p : ℝ≥0∞) (fSeq : ℕ → PeriodicDensity m n)
    (f : PeriodicDensity m n) (ξ : Mat m n) : Prop :=
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (L : ℕ → ℕ), (∀ k, 1 ≤ L k) → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ k in atTop,
      cellEnergy p f (L k) ξ ≤ cellEnergy p (fSeq (σ k)) (L k) ξ + ENNReal.ofReal ε

/-- Upper comparison on a fixed supercell: the upper bound in Proposition 5.3. -/
def UpperComparison {m n : ℕ} (p : ℝ≥0∞) (fSeq : ℕ → PeriodicDensity m n)
    (f : PeriodicDensity m n) (ξ : Mat m n) : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, cellEnergy p (fSeq k) L ξ ≤ cellEnergy p f L ξ + ENNReal.ofReal ε

/-- A sequence in `ℝ≥0∞` converges to a finite limit as soon as it is eventually
within every positive real tolerance from above and from below. -/
theorem ennreal_tendsto_of_eventually_le_add {x : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, a ≤ x k + ENNReal.ofReal ε)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, x k ≤ a + ENNReal.ofReal ε) :
    Tendsto x atTop (𝓝 a) := by
  rw [ENNReal.tendsto_nhds ha]
  intro ε hε
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    by_cases hε_top : ε = ⊤
    · exact ⟨1, one_pos, by simp [hε_top]⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hε_top, by rw [ENNReal.ofReal_toReal hε_top]⟩
  filter_upwards [hlow r hr_pos, hup r hr_pos] with k hk1 hk2
  refine ⟨?_, hk2.trans (add_le_add le_rfl hr_le)⟩
  exact tsub_le_iff_right.mpr (hk1.trans (add_le_add le_rfl hr_le))

/-- If an eventual inequality fails, it fails along a strictly increasing subsequence. -/
theorem exists_strictMono_of_not_eventually {P : ℕ → Prop}
    (h : ¬ ∀ᶠ k in atTop, P k) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ¬ P (σ k) := by
  have hfreq : ∃ᶠ k in atTop, ¬ P k := Filter.not_eventually.mp h
  exact extraction_of_frequently_atTop hfreq

/-- Fixed-period lower bound deduced from `LowerComparison` with constant periods. -/
theorem LowerComparison.eventually_cell {m n : ℕ} {p : ℝ≥0∞}
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {ξ : Mat m n}
    (h : LowerComparison p fSeq f ξ) {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, cellEnergy p f L ξ ≤ cellEnergy p (fSeq k) L ξ + ENNReal.ofReal ε := by
  by_contra hnot
  obtain ⟨σ, hσ, hfail⟩ := exists_strictMono_of_not_eventually hnot
  obtain ⟨k, hk⟩ := (h σ hσ (fun _ => L) (fun _ => hL) ε hε).exists
  exact hfail k hk

/-- Homogenized lower bound (Proposition 5.1) deduced from `LowerComparison`. -/
theorem LowerComparison.eventually_hom {m n : ℕ} {p : ℝ≥0∞}
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {ξ : Mat m n}
    (h : LowerComparison p fSeq f ξ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      homogenizedEnergy p f ξ ≤ homogenizedEnergy p (fSeq k) ξ + ENNReal.ofReal ε := by
  by_contra hnot
  obtain ⟨σ, hσ, hfail⟩ := exists_strictMono_of_not_eventually hnot
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε2' : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr hε2
  -- the homogenized values along `σ` are finite, otherwise `hfail` is contradicted
  have hfin : ∀ k, homogenizedEnergy p (fSeq (σ k)) ξ ≠ ⊤ := by
    intro k htop
    exact hfail k (by rw [htop]; simp)
  -- choose nearly optimal periods
  have hex : ∀ k, ∃ L : {L : ℕ // 1 ≤ L},
      cellEnergy p (fSeq (σ k)) L.val ξ <
        homogenizedEnergy p (fSeq (σ k)) ξ + ENNReal.ofReal (ε / 2) := by
    intro k
    have hlt : homogenizedEnergy p (fSeq (σ k)) ξ <
        homogenizedEnergy p (fSeq (σ k)) ξ + ENNReal.ofReal (ε / 2) :=
      ENNReal.lt_add_right (hfin k) hε2'.ne'
    exact iInf_lt_iff.mp hlt
  choose Lsel hLsel using hex
  obtain ⟨k, hk⟩ :=
    (h σ hσ (fun k => (Lsel k).val) (fun k => (Lsel k).property) (ε / 2) hε2).exists
  refine hfail k ?_
  calc
    homogenizedEnergy p f ξ ≤ cellEnergy p f (Lsel k).val ξ :=
      homogenizedEnergy_le_cellEnergy f (Lsel k).property ξ
    _ ≤ cellEnergy p (fSeq (σ k)) (Lsel k).val ξ + ENNReal.ofReal (ε / 2) := hk
    _ ≤ homogenizedEnergy p (fSeq (σ k)) ξ + ENNReal.ofReal (ε / 2) +
          ENNReal.ofReal (ε / 2) := add_le_add (hLsel k).le le_rfl
    _ = homogenizedEnergy p (fSeq (σ k)) ξ + ENNReal.ofReal ε := by
      rw [add_assoc, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

/-- Homogenized upper bound deduced from the fixed-period upper bounds. -/
theorem UpperComparison.eventually_hom {m n : ℕ} {p : ℝ≥0∞}
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {ξ : Mat m n}
    (h : UpperComparison p fSeq f ξ) (hfin : homogenizedEnergy p f ξ ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      homogenizedEnergy p (fSeq k) ξ ≤ homogenizedEnergy p f ξ + ENNReal.ofReal ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε2' : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr hε2
  obtain ⟨L, hL⟩ : ∃ L : {L : ℕ // 1 ≤ L},
      cellEnergy p f L.val ξ < homogenizedEnergy p f ξ + ENNReal.ofReal (ε / 2) :=
    iInf_lt_iff.mp (ENNReal.lt_add_right hfin hε2'.ne')
  filter_upwards [h L.val L.property (ε / 2) hε2] with k hk
  calc
    homogenizedEnergy p (fSeq k) ξ ≤ cellEnergy p (fSeq k) L.val ξ :=
      homogenizedEnergy_le_cellEnergy (fSeq k) L.property ξ
    _ ≤ cellEnergy p f L.val ξ + ENNReal.ofReal (ε / 2) := hk
    _ ≤ homogenizedEnergy p f ξ + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      add_le_add hL.le le_rfl
    _ = homogenizedEnergy p f ξ + ENNReal.ofReal ε := by
      rw [add_assoc, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

/-- **Reduction of Theorem 2.1**: the two comparison estimates imply convergence
of the homogenized energies and of every fixed-supercell energy. -/
theorem tendsto_energies_of_comparisons {m n : ℕ} {p : ℝ≥0∞}
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {C_f : ℝ}
    (hf_up : HasUpperPGrowth f p C_f) {ξ : Mat m n}
    (hlow : LowerComparison p fSeq f ξ) (hup : UpperComparison p fSeq f ξ) :
    Tendsto (fun k => homogenizedEnergy p (fSeq k) ξ) atTop
        (𝓝 (homogenizedEnergy p f ξ)) ∧
      ∀ L : ℕ, 1 ≤ L →
        Tendsto (fun k => cellEnergy p (fSeq k) L ξ) atTop (𝓝 (cellEnergy p f L ξ)) := by
  have hhom_fin : homogenizedEnergy p f ξ ≠ ⊤ :=
    homogenizedEnergy_ne_top_of_upper_growth p f hf_up ξ
  refine ⟨ennreal_tendsto_of_eventually_le_add hhom_fin
    (fun ε hε => hlow.eventually_hom hε) (fun ε hε => hup.eventually_hom hhom_fin hε), ?_⟩
  intro L hL
  exact ennreal_tendsto_of_eventually_le_add
    (cellEnergy_ne_top_of_upper_growth p f hf_up hL ξ)
    (fun ε hε => hlow.eventually_cell hL hε) (fun ε hε => hup L hL ε hε)

end GClosure.Homogenization.Variational
