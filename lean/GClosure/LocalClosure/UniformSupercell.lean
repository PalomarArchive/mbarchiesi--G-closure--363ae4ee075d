module

public import GClosure.LocalClosure.ScalingAndShift
public import GClosure.Homogenization.UniformSlopeReplacement
public import GClosure.Homogenization.SupercellCutoff

@[expose] public section

/-!
# Corollaries 7.1 and 7.2

The two definitions repeat the text of `Corollary_7_1` and `Corollary_7_2` of
`Statements.lean` in the namespace of the library.

## Inputs

* `uniform_finite_supercell_approximation` (`UniformFiniteSupercell.lean`, claim (7.2)):
  for a class `𝓕(β, p, Q)`, a slope and `τ > 0` there is `J ≥ 1` with
  `min_{1 ≤ j ≤ J} c_j(g, ξ) ≤ g_hom(ξ) + τ` for all `g` of the class.
* `Variational.exists_uniform_bounded_slope_replacement` (`UniformSlopeReplacement.lean`).
* `Variational.exists_cutoff_constant` (`SupercellCutoff.lean`).
* `scaledDensity`, `shiftedDensity` and their lemmas, `cellEnergy_le_of_hasUpperPGrowth`,
  `uniform_on_ball_of_continuous_convergence` (`ScalingAndShift.lean`).
* `homogenization_continuity` (Theorem 2.1, `Homogenization/RegistryStatement.lean`).
* Bridges between the structure-free and the bundled model: `cellEnergy_eq`,
  `homogenizedEnergy_eq`, `toPeriodicDensity`, `HasPGrowth.toVariational`,
  `HasUpperPGrowth.toVariational` (`Homogenization/RegistryStatement.lean`).

## Proof routes

* **Corollary 7.1.** Fix `α, ε`. Let `β = (2^{1-p} α₁, α₁ + α₂, (1 + 2^{p-1}) α₃)` and
  `τ = ε / 3`. Claim (7.2) for the class `β` at slope `0` gives `J` with
  `min_{1 ≤ j ≤ J} c_j(g,0) ≤ g_hom(0) + τ`. With the energy level `E₀ = max 0 β₃`, the
  uniform replacement lemma (class `β`, slope `0`, tolerance `τ`) gives `M`; the cut-off
  lemma (`β₃`, `M`) gives `C`. Let `L₀ ≥ 4J` with `C J / L₀ ≤ τ`
  (`compare_periods_at_zero`). For `g ∈ 𝓕(β, p, Q)`, `L ≥ L₀` and `1 ≤ j ≤ J`,
  `c_L(g,0) ≤ c_j(g,0) + 2τ`: the infimum defining `c_j(g,0)` is taken directly over the
  correctors `φ` of period `j`. If the energy of `φ` is at most `E₀`, replace `φ` by a
  Lipschitz corrector (cost `τ`) and apply the cut-off (cost `C j / L ≤ τ`). If it is
  larger, the zero corrector gives `c_L(g,0) ≤ β₃ ≤ E₀`, which is below the energy of `φ`.
  No near-minimizer is chosen. Hence `c_L(g,0) ≤ g_hom(0) + 3τ = g_hom(0) + ε`
  (`uniform_supercell_at_zero`). For `f ∈ 𝓕(α, p, Q)` and `ξ`: put `t = max 1 |ξ|` (so
  `t ^ p = max 1 (|ξ| ^ p)`) and `g = scaledDensity p f ξ t ∈ 𝓕(β, p, Q)`, and multiply by
  `t ^ p` (`cellEnergy_scaledDensity`, `homogenizedEnergy_scaledDensity`). If the constants
  `α` are not positive the class is empty and the statement is vacuous.
* **Corollary 7.2.** For `ζ_k → ζ` and a strictly increasing `σ`: the shifted densities
  `fSeq (σ k) (x, ζ_k + A)` are in one growth class and `Γ`-converge to `f (x, ζ + A)`
  (`gammaConvergesOnUnitCube_shiftedDensity`; a subsequence of a `Γ`-convergent sequence
  `Γ`-converges, by the form of the liminf inequality in the definition), so Theorem 2.1 at
  slope `0` gives `c_j(fSeq (σ k), ζ_k) → c_j(f, ζ)` for each `j ≥ 1` and the same for the
  homogenized densities. `uniform_on_ball_of_continuous_convergence` gives uniform
  convergence on `{|ζ| ≤ R}` for the homogenized densities and for each fixed `j`.
  The homogenized densities are taken within `ε/2` on the ball. Corollary 7.1 (with the
  class `α`, and `ε' = ε / (2 max 1 (R ^ p))`, `uniform_supercell_on_ball`) gives `J` with
  `c_j(fSeq k, ζ) ≤ (fSeq k)_hom(ζ) + ε/2` for all `k`, `j ≥ J`, `|ζ| ≤ R`; passing to the
  limit in `k` (Theorem 2.1 at fixed `j`, `ζ`) gives the same for `f`. For `j ≥ J`
  (`cell_le_via_homogenized`): `c_j(fSeq k, ζ) ≤ (fSeq k)_hom(ζ) + ε/2 ≤ f_hom(ζ) + ε
  ≤ c_j(f, ζ) + ε`, and the same with the two densities exchanged; for the finitely many
  `j < J` use the uniform convergence at fixed `j` with tolerance `ε`. All cell values are
  finite (`cellEnergy_le_of_hasUpperPGrowth`), and `f_hom ≤ c_j` always.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- **Corollary 7.1 (uniform approximation by large supercells)**, equation (7.1).
Let `n > 0` and `1 < p < ∞`. For every `ε > 0` there is `L₀` such that
`c_L(f, ξ) ≤ f_hom(ξ) + ε max{1, |ξ|^p}` for every `L ≥ L₀`, every `f ∈ 𝓕(α, p, Q)` and
every `ξ`. -/
def UniformSupercellApproximation : Prop :=
  ∀ (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < n → 1 < p → p < ⊤ →
    ∀ (α₁ α₂ α₃ ε : ℝ), 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ f : Vec n → Mat m n → ℝ, IsPeriodicCaratheodoryDensity f → HasPGrowth f p α₁ α₂ α₃ →
        ∀ ξ : Mat m n, cellEnergy p f L ξ ≤
          homogenizedEnergy p f ξ + ENNReal.ofReal (ε * max 1 (matNorm ξ ^ p.toReal))

/-- **Corollary 7.2 (continuity uniform in the period)**, equation (7.3).
Assume `n > 0` and the hypotheses of Theorem 2.1. For every `R` and `ε > 0`
there is `k₀` such that `|c_j(f_k, ξ) - c_j(f, ξ)| ≤ ε` and
`|(f_k)_hom(ξ) - f_hom(ξ)| ≤ ε` for all `k ≥ k₀`, all periods `j ≥ 1` and all `|ξ| ≤ R`. -/
def ContinuityUniformInPeriod : Prop :=
  ∀ (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < n → 1 < p → p < ⊤ →
    ∀ (fSeq : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ) (α₁ α₂ α₃ C_f : ℝ),
      (∀ k, IsPeriodicCaratheodoryDensity (fSeq k)) → IsPeriodicCaratheodoryDensity f →
      (∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) → HasUpperPGrowth f p C_f →
      GammaConvergesOnUnitCube p fSeq f →
      ∀ (R ε : ℝ), 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ ξ : Mat m n, matNorm ξ ≤ R →
        (∀ j : ℕ, 1 ≤ j →
          cellEnergy p (fSeq k) j ξ ≤ cellEnergy p f j ξ + ENNReal.ofReal ε ∧
          cellEnergy p f j ξ ≤ cellEnergy p (fSeq k) j ξ + ENNReal.ofReal ε) ∧
        homogenizedEnergy p (fSeq k) ξ ≤ homogenizedEnergy p f ξ + ENNReal.ofReal ε ∧
        homogenizedEnergy p f ξ ≤ homogenizedEnergy p (fSeq k) ξ + ENNReal.ofReal ε

open GClosure.Homogenization in
-- Compare a large cell with every cell in a fixed finite range. Taking the infimum
-- directly over correctors costs only the replacement and cut-off errors.
private theorem compare_periods_at_zero {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) (β₁ β₂ β₃ : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (J : ℕ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ g : Vec n → Mat m n → ℝ, IsPeriodicCaratheodoryDensity g → HasPGrowth g p β₁ β₂ β₃ →
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
        cellEnergy p g L 0 ≤ cellEnergy p g j 0 + (ENNReal.ofReal τ + ENNReal.ofReal τ) := by
  obtain ⟨M, _, hreplace⟩ := Variational.exists_uniform_bounded_slope_replacement
    hp hp_top.ne β₁ β₂ β₃ (0 : Mat m n) (le_max_left 0 β₃) hτ
  obtain ⟨C, hC, hcut⟩ := Variational.exists_cutoff_constant (m := m) hn hp_top.ne β₃ M
  obtain ⟨N, hN⟩ := exists_nat_ge (C * J / τ)
  refine ⟨4 * J + N, ?_⟩
  intro L hL g hg hgr j hj hjJ
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr : C * j / L ≤ τ := by
    apply (div_le_iff₀ hLpos).2
    have hNL : N ≤ L := by omega
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjJ) hC.le).trans
      ((div_le_iff₀' hτ).1 (hN.trans (Nat.cast_le.mpr hNL)))
  have hup := hgr.2.2.2.2
  rw [cellEnergy_eq p g hg j, Variational.cellEnergy, ENNReal.iInf_add]
  refine le_iInf fun φ => ?_
  rcases le_total (Variational.supercellEnergy (toPeriodicDensity g hg) j 0 φ)
      (ENNReal.ofReal (max 0 β₃)) with hφ | hφ
  · obtain ⟨ψ, hlip, hgrad, hψ⟩ := hreplace j hj (toPeriodicDensity g hg)
      hgr.toVariational φ hφ
    rw [cellEnergy_eq p g hg L, ← add_assoc]
    exact (hcut _ (hup.toVariational (hf := hg)) j hj ψ hlip hgrad L (by omega)).trans
      (add_le_add hψ (ENNReal.ofReal_le_ofReal herr))
  · -- The zero corrector already does at least as well as a high-energy competitor.
    have hzero : cellEnergy p g L 0 ≤ ENNReal.ofReal β₃ := by
      have hp' := (ENNReal.toReal_pos_iff_ne_top p).mpr hp_top.ne
      simpa [matNorm, Real.zero_rpow hp'.ne'] using
        cellEnergy_le_of_hasUpperPGrowth hg hup (L := L) (by omega) 0
    exact (hzero.trans (ENNReal.ofReal_le_ofReal (le_max_right 0 β₃))).trans
      (hφ.trans le_self_add)

private theorem uniform_supercell_at_zero {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {β₁ β₂ β₃ : ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ g : Vec n → Mat m n → ℝ, IsPeriodicCaratheodoryDensity g → HasPGrowth g p β₁ β₂ β₃ →
        cellEnergy p g L 0 ≤ homogenizedEnergy p g 0 + ENNReal.ofReal ε := by
  have hτ : 0 < ε / 3 := by positivity
  obtain ⟨J, _, hJ⟩ := uniform_finite_supercell_approximation m n p hp hp_top
    β₁ β₂ β₃ 0 (ε / 3) hτ
  obtain ⟨L₀, hcompare⟩ := compare_periods_at_zero (m := m) hn hp hp_top β₁ β₂ β₃ hτ J
  refine ⟨L₀, ?_⟩
  intro L hL g hg hgr
  let δ := ENNReal.ofReal (ε / 3)
  have hsum : δ + (δ + δ) = ENNReal.ofReal ε := by
    unfold δ
    rw [← ENNReal.ofReal_add hτ.le hτ.le, ← ENNReal.ofReal_add hτ.le (add_nonneg hτ.le hτ.le)]
    congr 1
    ring
  calc
    cellEnergy p g L 0
        ≤ (⨅ j : {j : ℕ // 1 ≤ j ∧ j ≤ J}, cellEnergy p g j.val 0) + (δ + δ) := by
          rw [ENNReal.iInf_add]
          exact le_iInf fun j => hcompare L hL g hg hgr j.val j.property.1 j.property.2
    _ ≤ homogenizedEnergy p g 0 + δ + (δ + δ) := add_le_add (hJ g hg hgr) le_rfl
    _ = homogenizedEnergy p g 0 + ENNReal.ofReal ε := by rw [add_assoc, hsum]

/-- **Corollary 7.1.** -/
theorem uniform_supercell_approximation : UniformSupercellApproximation := by
  intro m n p _ hn hp hp_top α₁ α₂ α₃ ε hε
  obtain ⟨L₀, hL₀⟩ := uniform_supercell_at_zero (m := m) hn hp hp_top
    (β₁ := 2 ^ (1 - p.toReal) * α₁) (β₂ := α₁ + α₂) (β₃ := (1 + 2 ^ (p.toReal - 1)) * α₃) hε
  refine ⟨L₀, ?_⟩
  intro L hL f hf hgr ξ
  let t := max 1 (matNorm ξ)
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have hg := isPeriodicCaratheodoryDensity_scaledDensity p hf ξ ht
  have hscaled := hasPGrowth_scaledDensity hp.le hp_top.ne hgr
    (le_max_left 1 (matNorm ξ)) (le_max_right 1 (matNorm ξ))
  have h := hL₀ L hL (scaledDensity p f ξ t) hg hscaled
  have htP : 0 < t ^ p.toReal := Real.rpow_pos_of_pos ht _
  have hne := (ENNReal.ofReal_pos.mpr htP).ne'
  have hmax : t ^ p.toReal = max 1 (matNorm ξ ^ p.toReal) := by
    rw [show t = max 1 (matNorm ξ) from rfl, Real.rpow_max zero_le_one (matNorm_nonneg ξ)
      ENNReal.toReal_nonneg, Real.one_rpow]
  rw [cellEnergy_scaledDensity p f ξ ht, homogenizedEnergy_scaledDensity p f ξ ht,
    ENNReal.ofReal_inv_of_pos htP, ENNReal.inv_mul_le_iff hne ENNReal.ofReal_ne_top,
    mul_add, ENNReal.mul_inv_cancel_left hne ENNReal.ofReal_ne_top,
    mul_comm _ (ENNReal.ofReal ε), ← ENNReal.ofReal_mul hε.le, hmax] at h
  exact h

-- Shift the varying slope into the densities before applying Theorem 2.1.
private theorem energies_along_slopes {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ⊤)
    {fSeq : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ} {α₁ α₂ α₃ C_f : ℝ}
    (hfSeq : ∀ k, IsPeriodicCaratheodoryDensity (fSeq k)) (hf : IsPeriodicCaratheodoryDensity f)
    (hgr : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) (hfup : HasUpperPGrowth f p C_f)
    (hΓ : GammaConvergesOnUnitCube p fSeq f) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (ζSeq : ℕ → Mat m n) (ζ : Mat m n)
    (hζ : ∀ a i, Tendsto (fun k => ζSeq k a i) atTop (𝓝 (ζ a i))) :
    Tendsto (fun k => homogenizedEnergy p (fSeq (σ k)) (ζSeq k)) atTop
      (𝓝 (homogenizedEnergy p f ζ)) ∧
    ∀ j : ℕ, 1 ≤ j → Tendsto (fun k => cellEnergy p (fSeq (σ k)) j (ζSeq k)) atTop
      (𝓝 (cellEnergy p f j ζ)) := by
  have hnorm : Tendsto (fun k => matNorm (ζSeq k)) atTop (𝓝 (matNorm ζ)) := by
    unfold matNorm
    exact (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun i _ => (hζ a i).pow 2).sqrt
  obtain ⟨B, hB⟩ := hnorm.bddAbove_range
  have hbound : ∀ k, matNorm (ζSeq k) ≤ B := fun k => hB ⟨k, rfl⟩
  have hB0 := (matNorm_nonneg _).trans (hbound 0)
  have hup : HasUpperPGrowth f p (max 0 C_f) := by
    filter_upwards [hfup] with x hx
    intro A
    exact (hx A).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C_f)
      (add_nonneg zero_le_one (Real.rpow_nonneg (matNorm_nonneg A) _)))
  have hsub : GammaConvergesOnUnitCube p (fun k => fSeq (σ k)) f :=
    GammaConvergesOn.subseq (p := p) (U := supercellOpen n 1) (fSeq := fSeq) (f := f) hΓ hσ
  have hc := homogenization_continuity m n p hp hp_top
    (fun k => shiftedDensity (fSeq (σ k)) (ζSeq k)) (shiftedDensity f ζ) _ _ _ _
    (fun k => isPeriodicCaratheodoryDensity_shiftedDensity (hfSeq (σ k)) (ζSeq k))
    (isPeriodicCaratheodoryDensity_shiftedDensity hf ζ)
    (fun k => hasPGrowth_shiftedDensity hp.le hp_top.ne (hgr (σ k)) hB0 (hbound k))
    (hasUpperPGrowth_shiftedDensity hp.le hp_top.ne (le_max_left 0 C_f) hup
      (matNorm_nonneg ζ) le_rfl)
    (gammaConvergesOnUnitCube_shiftedDensity hsub hζ) 0
  simpa only [homogenizedEnergy_shiftedDensity, cellEnergy_shiftedDensity, add_zero] using hc

private theorem uniform_supercell_on_ball {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤)
    (α₁ α₂ α₃ R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ g : Vec n → Mat m n → ℝ, IsPeriodicCaratheodoryDensity g → HasPGrowth g p α₁ α₂ α₃ →
      ∀ ξ : Mat m n, matNorm ξ ≤ R →
        cellEnergy p g j ξ ≤ homogenizedEnergy p g ξ + ENNReal.ofReal δ := by
  let D := max 1 (R ^ p.toReal)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨J, hJ⟩ := uniform_supercell_approximation m n p hn hp hp_top α₁ α₂ α₃
    (δ / D) (div_pos hδ hD)
  refine ⟨J, ?_⟩
  intro j hj g hg hgr ξ hξ
  have hle : max 1 (matNorm ξ ^ p.toReal) ≤ D :=
    max_le_max_left 1 (Real.rpow_le_rpow (matNorm_nonneg ξ) hξ ENNReal.toReal_nonneg)
  refine (hJ j hj g hg hgr ξ).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  exact (mul_le_mul_of_nonneg_left hle (div_pos hδ hD).le).trans_eq (div_mul_cancel₀ δ hD.ne')

private theorem cell_le_via_homogenized {m n : ℕ} {p : ℝ≥0∞} {f g : Vec n → Mat m n → ℝ}
    {ξ : Mat m n} {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε)
    (hcell : cellEnergy p g j ξ ≤ homogenizedEnergy p g ξ + ENNReal.ofReal (ε / 2))
    (hhom : homogenizedEnergy p g ξ ≤ homogenizedEnergy p f ξ + ENNReal.ofReal (ε / 2)) :
    cellEnergy p g j ξ ≤ cellEnergy p f j ξ + ENNReal.ofReal ε := by
  have hinf : homogenizedEnergy p f ξ ≤ cellEnergy p f j ξ :=
    iInf_le (fun L : {L : ℕ // 1 ≤ L} => cellEnergy p f L.val ξ) ⟨j, hj⟩
  have hδ := (half_pos hε).le
  calc
    cellEnergy p g j ξ
        ≤ cellEnergy p f j ξ + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          hcell.trans (add_le_add (hhom.trans (add_le_add hinf le_rfl)) le_rfl)
    _ = cellEnergy p f j ξ + ENNReal.ofReal ε := by
      rw [add_assoc, ← ENNReal.ofReal_add hδ hδ, add_halves]

/-- **Corollary 7.2.** -/
theorem continuity_uniform_in_period : ContinuityUniformInPeriod := by
  intro m n p _ hn hp hp_top fSeq f α₁ α₂ α₃ C_f hfSeq hf hgr hfup hΓ R ε hε
  have hconv := energies_along_slopes hp hp_top hfSeq hf hgr hfup hΓ
  obtain ⟨K, hK⟩ := uniform_on_ball_of_continuous_convergence
    (H := fun k => homogenizedEnergy p (fSeq k)) (Hlim := homogenizedEnergy p f)
    (homogenizedEnergy_ne_top_of_hasUpperPGrowth hf hfup)
    (fun σ hσ ζSeq ζ hζ => (hconv σ hσ ζSeq ζ hζ).1) R (half_pos hε)
  obtain ⟨J, hJ⟩ := uniform_supercell_on_ball hn hp hp_top α₁ α₂ α₃ R (half_pos hε)
  -- The finitely many smaller periods have a common convergence threshold.
  have hsmall : ∀ᶠ k : ℕ in atTop, ∀ j ∈ Finset.Ico 1 J, ∀ ξ : Mat m n, matNorm ξ ≤ R →
      cellEnergy p (fSeq k) j ξ ≤ cellEnergy p f j ξ + ENNReal.ofReal ε ∧
      cellEnergy p f j ξ ≤ cellEnergy p (fSeq k) j ξ + ENNReal.ofReal ε := by
    refine (Filter.eventually_all_finset _).2 fun j hj => ?_
    have hj1 := (Finset.mem_Ico.mp hj).1
    exact eventually_atTop.2 (uniform_on_ball_of_continuous_convergence
      (H := fun k => cellEnergy p (fSeq k) j) (Hlim := cellEnergy p f j)
      (cellEnergy_ne_top_of_hasUpperPGrowth hf hfup hj1)
      (fun σ hσ ζSeq ζ hζ => (hconv σ hσ ζSeq ζ hζ).2 j hj1) R hε)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hsmall.and (eventually_ge_atTop K))
  refine ⟨k₀, ?_⟩
  intro k hk ξ hξ
  obtain ⟨hfinite, hkK⟩ := hk₀ k hk
  obtain ⟨hforward, hback⟩ := hK k hkK ξ hξ
  have herr := ENNReal.ofReal_le_ofReal (half_lt_self hε).le
  refine ⟨?_, hforward.trans (add_le_add le_rfl herr), hback.trans (add_le_add le_rfl herr)⟩
  intro j hj
  rcases lt_or_ge j J with hjJ | hjJ
  · exact hfinite j (Finset.mem_Ico.mpr ⟨hj, hjJ⟩) ξ hξ
  · -- Pass the large-period estimate to the limit at this fixed period and slope.
    have htail := fun l => hJ j hjJ (fSeq l) (hfSeq l) (hgr l) ξ hξ
    have hc := homogenization_continuity m n p hp hp_top fSeq f α₁ α₂ α₃ C_f
      hfSeq hf hgr hfup hΓ ξ
    have hlim : cellEnergy p f j ξ ≤ homogenizedEnergy p f ξ + ENNReal.ofReal (ε / 2) :=
      le_of_tendsto_of_tendsto' (hc.2 j hj) (hc.1.add tendsto_const_nhds) htail
    exact ⟨cell_le_via_homogenized hj hε (htail k) hforward,
      cell_le_via_homogenized hj hε hlim hback⟩

end GClosure.Registry
