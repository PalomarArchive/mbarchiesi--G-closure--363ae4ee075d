module

public import GClosure.LocalClosure.Literature

@[expose] public section

/-!
# Section 6: additional results for the local characterization

`EffectiveQuasiconvexity.lean` proves quasiconvexity of effective densities.
`Freezing.lean` derives the freezing lemma from the theorem `quasiconvexStability`.
`QuasiconvexClosure.lean` proves the local Lipschitz estimate.

| Result | Source |
|---|---|
| `FreezingLemma` | Babadjian–Barchiesi, Lemma 2.3 |
| `EffectiveDensityQuasiconvex` | Acerbi–Fusco; Dacorogna, Thm 8.1 (necessity of quasiconvexity) |
| `QuasiconvexLocallyLipschitz` | Marcellini; Dacorogna, Prop. 2.32 |
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- **Freezing lemma (H5, derived from H3).** Let `1 < p < ∞`, let `Ω` be bounded and open,
and let `f ∈ 𝓕(α, p, Ω)` with `f(x, ·)` quasiconvex for almost every `x ∈ Ω`.
For almost every `x₀ ∈ Ω` and every positive sequence `ρ ℓ → 0`, the densities
`(y, ξ) ↦ f(x₀ + ρ ℓ • y, ξ)` `Γ`-converge on the unit cube to `f(x₀, ·)`.
Only finitely many rescaled cubes can meet the complement of `Ω`, so the values of `f`
there do not affect the limit.
The theorem `freezingLemma` proves this using stability. -/
def FreezingLemma (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ (Ω : Set (Vec n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ f : Vec n → Mat m n → ℝ, InGrowthClassOn p α₁ α₂ α₃ Ω f →
    (∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (f x)) →
    ∀ᵐ x₀ ∂volume.restrict Ω, ∀ ρ : ℕ → ℝ, (∀ ℓ, 0 < ρ ℓ) → Tendsto ρ atTop (𝓝 0) →
      GammaConvergesOn p (supercellOpen n 1) (fun ℓ y ξ => f (x₀ + ρ ℓ • y) ξ) (fun _ => f x₀)

/-- **Localized `Γ`-limits have quasiconvex densities (former H6).** If densities of
`𝓕(α, p, Ω)` `Γ`-converge on every open subset of `Ω` to a density `f ∈ 𝓕(α, p, Ω)`, then
`f(x, ·)` is quasiconvex for almost every `x ∈ Ω` (weak lower semicontinuity of the limit).
Proved for `1 < p < ∞` by `effectiveDensityQuasiconvex`. -/
def EffectiveDensityQuasiconvex (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ (Ω : Set (Vec n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (fSeq : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ),
      (∀ k, InGrowthClassOn p α₁ α₂ α₃ Ω (fSeq k)) → InGrowthClassOn p α₁ α₂ α₃ Ω f →
      (∀ A : Set (Vec n), IsOpen A → A ⊆ Ω → GammaConvergesOn p A fSeq f) →
      ∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (f x)

/-- **Uniform local Lipschitz estimate for quasiconvex functions (former H7)**, with
a constant depending only on the dimensions, the exponent and the growth constant:
`|V(ξ) - V(η)| ≤ C (1 + |ξ|^{p-1} + |η|^{p-1}) |ξ - η|`.
Proved for `1 < p < ∞` by `quasiconvexLocallyLipschitz`. -/
def QuasiconvexLocallyLipschitz (m n : ℕ) (p : ℝ≥0∞) : Prop :=
  1 < p → p < ⊤ →
  ∀ α₃ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Mat m n → ℝ, Continuous V → IsQuasiconvex V →
    (∀ ξ, 0 ≤ V ξ ∧ V ξ ≤ α₃ * (1 + matNorm ξ ^ p.toReal)) →
    ∀ ξ η, |V ξ - V η| ≤
      C * (1 + matNorm ξ ^ (p.toReal - 1) + matNorm η ^ (p.toReal - 1)) * matNorm (ξ - η)

end GClosure.Registry
