module

public import GClosure.Homogenization.BoundedSlopeReplacementVarying

@[expose] public section

/-!
# Lemma 3.1 with a slope bound uniform in the period and in the density

The theorem `exists_bounded_slope_replacement_varying`
(`BoundedSlopeReplacementVarying.lean`) is sequential: for sequences of periods `L k ≥ 1`,
of densities in `𝓕(α, p, Q)` and of correctors of energy at most `E₀`, it gives a
subsequence `τ`, ONE bound `M` and `M`-Lipschitz correctors that lose at most `ε`.

## Proof route

By contradiction. If no `M` works, then for every `k` the bound `M = k + 1` fails: choose
`L k`, `fSeq k`, `φSeq k` (energy at most `E₀`) for which no corrector with the bounds
`k + 1` loses at most `ε`. The sequential theorem gives `τ` strictly increasing, `M`, and
correctors `φ_tilde k` of period `L (τ k)` with the bounds `M`. Take `k` with `M ≤ k + 1`;
since `k ≤ τ k`, the corrector `φ_tilde k` has the bounds `τ k + 1`, a contradiction with
the choice at the index `τ k`. (Use `choose` on the negated statement; the dependent type
`φSeq : ∀ k, PeriodicCorrector m n p (L k)` is the one the sequential theorem expects.)
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Homogenization.Variational

/-- **Lemma 3.1, uniform form.** For fixed growth constants, slope `ξ`, energy level `E₀`
and tolerance `ε > 0` there is one `M` such that, for every period `L ≥ 1`, every density of
`𝓕(α, p, Q)` and every `L`-periodic corrector of mean energy at most `E₀`, there is an
`L`-periodic corrector whose components are `M`-Lipschitz, whose gradient has entries
bounded by `M`, and whose mean energy exceeds that of the given corrector by at most `ε`. -/
theorem exists_uniform_bounded_slope_replacement {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (α₁ α₂ α₃ : ℝ) (ξ : Mat m n) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L → ∀ f : PeriodicDensity m n, HasPGrowth f p α₁ α₂ α₃ →
      ∀ φ : PeriodicCorrector m n p L, supercellEnergy f L ξ φ ≤ ENNReal.ofReal E₀ →
        ∃ φ' : PeriodicCorrector m n p L,
          (∀ x y a, |φ'.value x a - φ'.value y a| ≤ M * ‖x - y‖) ∧
          (∀ x a i, |φ'.gradient x a i| ≤ M) ∧
          supercellEnergy f L ξ φ' ≤ supercellEnergy f L ξ φ + ENNReal.ofReal ε := by
  by_contra hcon
  have key : ∀ k : ℕ, ∃ (L : ℕ) (_ : 1 ≤ L) (f : PeriodicDensity m n)
      (_ : HasPGrowth f p α₁ α₂ α₃) (φ : PeriodicCorrector m n p L),
      supercellEnergy f L ξ φ ≤ ENNReal.ofReal E₀ ∧
        ∀ φ' : PeriodicCorrector m n p L,
          ¬ ((∀ x y a, |φ'.value x a - φ'.value y a| ≤ ((k : ℝ) + 1) * ‖x - y‖) ∧
            (∀ x a i, |φ'.gradient x a i| ≤ (k : ℝ) + 1) ∧
            supercellEnergy f L ξ φ' ≤ supercellEnergy f L ξ φ + ENNReal.ofReal ε) := by
    intro k
    by_contra hk
    apply hcon
    refine ⟨(k : ℝ) + 1, by positivity, fun L hL f hf φ hφ => ?_⟩
    by_contra h'
    exact hk ⟨L, hL, f, hf, φ, hφ, fun φ' hφ' => h' ⟨φ', hφ'⟩⟩
  choose L hL fSeq hf φSeq hE hbad using key
  obtain ⟨τ, M, φt, hτ, _hM, hlip, hgrad, hen⟩ :=
    exists_bounded_slope_replacement_varying hp hp_top hL hf ξ φSeq hE₀ hE hε
  obtain ⟨k, hk⟩ := exists_nat_ge M
  have hkτ : (k : ℝ) ≤ (τ k : ℝ) := by exact_mod_cast hτ.id_le k
  have hMk : M ≤ (τ k : ℝ) + 1 := by linarith
  exact hbad (τ k) (φt k)
    ⟨fun x y a => (hlip k x y a).trans (mul_le_mul_of_nonneg_right hMk (norm_nonneg _)),
      fun x a i => (hgrad k x a i).trans hMk, hen k⟩

end GClosure.Homogenization.Variational
