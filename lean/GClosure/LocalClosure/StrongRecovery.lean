module

public import GClosure.LocalClosure.Literature

@[expose] public section

/-!
# Recovery sequences converging strongly in `L^p`

The compactness theorems of the literature are stated for `Γ`-convergence in the strong topology
of `L^p`: their recovery sequences converge strongly in `L^p`. `StrongRecovery` records this
additional information, which `GammaConvergesOn` (weak `W^{1,p}` convergence) does not carry.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- Every `u ∈ W^{1,p}(U)` has a recovery sequence for `fSeq → f` on `U` that converges to `u`
weakly in `W^{1,p}(U)` and strongly in `L^p(U)`. -/
def StrongRecovery {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : Set (Vec n))
    (fSeq : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ) : Prop :=
  ∀ u : SobolevPair m n U p,
    ∃ v : ℕ → SobolevPair m n U p, SobolevWeaklyConverges v u ∧
      (∀ a : Fin m, Tendsto (fun k => ∫⁻ x in U,
        ENNReal.ofReal (|(v k).val.1 x a - u.val.1 x a| ^ p.toReal)) atTop (𝓝 0)) ∧
      Filter.limsup (fun k => integralFunctional (fSeq k) U (v k).val.2) Filter.atTop ≤
        integralFunctional f U u.val.2

/-- **Hypothesis (literature): localized `Γ`-compactness with integral representation**, in the
strong `L^p` form of the literature. Every sequence in `𝓕(α, p, Ω)` has a subsequence whose
functionals `Γ`-converge, on every open `A ⊆ Ω` simultaneously, to the integral functional of one
density in `𝓕(α, p, Ω)`, with recovery sequences that converge strongly in `L^p(A)`.
Assumed only for `1 < p < ∞`: the definition begins with these two hypotheses. -/
def LocalizedGammaCompactnessStrong (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ (Ω : Set (Vec n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ fSeq : ℕ → Vec n → Mat m n → ℝ, (∀ k, InGrowthClassOn p α₁ α₂ α₃ Ω (fSeq k)) →
    ∃ (σ : ℕ → ℕ) (f : Vec n → Mat m n → ℝ), StrictMono σ ∧ InGrowthClassOn p α₁ α₂ α₃ Ω f ∧
      ∀ A : Set (Vec n), IsOpen A → A ⊆ Ω →
        GammaConvergesOn p A (fun k => fSeq (σ k)) f ∧ StrongRecovery p A (fun k => fSeq (σ k)) f

end GClosure.Registry
