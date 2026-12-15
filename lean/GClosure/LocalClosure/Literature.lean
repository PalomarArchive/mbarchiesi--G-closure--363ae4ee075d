module

public import GClosure.LocalClosure.Definitions

@[expose] public section

/-!
# Section 6 hypotheses and the diagonal property

`PeriodicHomogenization.lean` derives H2 from localized compactness (H1). The proofs of stability
and diagonal selection are in `QuasiconvexStability.lean` and `GammaDiagonal.lean`.

All `Γ`-limits are sequential `Γ`-limits in the weak topology of `W^{1,p}` (`GammaConvergesOn`).
The compactness theorem is stated in `StrongRecovery.lean`, the results used only for the
local characterization in `LiteratureLocal.lean`.

No Urysohn property ("a sequence converges if every subsequence has a further subsequence
converging to the same limit") is assumed: for sequential `Γ`-convergence in a weak topology it
can fail for general functionals. It is proved in `UrysohnClass.lean` for densities of the growth
class, from the strong `L^p` convergence of recovery sequences provided by the compactness theorem.

| Result | Source |
|---|---|
| `LocalizedGammaCompactnessStrong` (in `StrongRecovery.lean`) | Braides–Defranceschi, Thm 12.5; Dal Maso, Thms 19.1, 20.1 |
| `PeriodicHomogenizationTheorem` | Braides–Defranceschi, Thm 14.5; Babadjian–Barchiesi, Thm 2.5 |
| `QuasiconvexStability` | Babadjian–Barchiesi, Remark 2.2(v) |
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- The open box `∏ᵢ (aᵢ, bᵢ)`. -/
def openBox {n : ℕ} (a b : Vec n) : Set (Vec n) :=
  {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}

/-- A nonempty open box. -/
def IsOpenBox {n : ℕ} (U : Set (Vec n)) : Prop :=
  ∃ a b : Vec n, (∀ i, a i < b i) ∧ U = openBox a b

/-- The class `𝓕(α, p, Ω)` of Carathéodory densities on `Ω`: measurable in `x` and in
`𝓕(α, p)` for almost every `x ∈ Ω`. -/
def InGrowthClassOn {m n : ℕ} (p : ℝ≥0∞) (α₁ α₂ α₃ : ℝ) (Ω : Set (Vec n))
    (f : Vec n → Mat m n → ℝ) : Prop :=
  (∀ A, AEMeasurable (fun x => f x A) (volume.restrict Ω)) ∧
  ∀ᵐ x ∂volume.restrict Ω, InGrowthClass p α₁ α₂ α₃ (f x)

/-- `W*` is the (localized) effective energy density of the phase maps `χ k` on `Ω`
(equation (6.1) of the paper): `Γ`-convergence on every open subset, for the full sequence. -/
def IsEffectiveDensity {m n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (W : Fin N → Mat m n → ℝ)
    (Ω : Set (Vec n)) (χ : ℕ → Vec n → Fin N) (Wstar : Vec n → Mat m n → ℝ) : Prop :=
  ∀ A : Set (Vec n), IsOpen A → A ⊆ Ω →
    GammaConvergesOn p A (fun k => mixtureDensity W (χ k)) Wstar

/-- **Periodic homogenization theorem (H2, derived from H1).** For a periodic density
`f ∈ 𝓕(α, p, Q)`, the multicell homogenized density `f_hom` is quasiconvex and belongs to
`𝓕(α, p)`, and for every sequence of integer scales `j k → ∞` the functionals
`u ↦ ∫_A f(j k x, ∇u) dx` `Γ`-converge to `u ↦ ∫_A f_hom(∇u) dx` on every bounded open set `A`.
Proved from localized compactness for `1 < p < ∞` in `PeriodicHomogenization.lean`. -/
def PeriodicHomogenizationTheorem (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ f : Vec n → Mat m n → ℝ, IsPeriodicCaratheodoryDensity f → HasPGrowth f p α₁ α₂ α₃ →
    InGrowthClass p α₁ α₂ α₃ (fun ξ => (homogenizedEnergy p f ξ).toReal) ∧
    IsQuasiconvex (fun ξ => (homogenizedEnergy p f ξ).toReal) ∧
    ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      ∀ A : Set (Vec n), IsOpen A → Bornology.IsBounded A →
        GammaConvergesOn p A (fun k x ξ => f ((j k : ℝ) • x) ξ)
          (fun _ ξ => (homogenizedEnergy p f ξ).toReal)

/-- **Stability of quasiconvex densities under pointwise convergence (former H3).**
If `V ℓ, V ∈ 𝓕(α, p, Ω)`, the `V ℓ (x, ·)` are quasiconvex and `V ℓ (x, ξ) → V (x, ξ)` for every
`ξ` and almost every `x ∈ Ω`, then `∫_A V ℓ (x, ∇u) dx` `Γ`-converges to `∫_A V(x, ∇u) dx` on
every open `A ⊆ Ω`.
Proved for `1 < p < ∞` in `QuasiconvexStability.lean`. -/
def QuasiconvexStability (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ (Ω : Set (Vec n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (V : ℕ → Vec n → Mat m n → ℝ) (Vlim : Vec n → Mat m n → ℝ),
      (∀ ℓ, InGrowthClassOn p α₁ α₂ α₃ Ω (V ℓ)) → InGrowthClassOn p α₁ α₂ α₃ Ω Vlim →
      (∀ ℓ, ∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (V ℓ x)) →
      (∀ᵐ x ∂volume.restrict Ω, ∀ ξ, Tendsto (fun ℓ => V ℓ x ξ) atTop (𝓝 (Vlim x ξ))) →
      ∀ A : Set (Vec n), IsOpen A → A ⊆ Ω → GammaConvergesOn p A V Vlim

/-- **Diagonal property of sequential Γ-convergence on a box (former H4).**
For `1 < p < ∞`, if the rows converge to `g ℓ` and the row limits converge to `h`,
a single sequence of thresholds works for every eventually dominating diagonal.
Proved in `GClosure/LocalClosure/GammaDiagonal.lean`. -/
def GammaDiagonalProperty (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ (U : Set (Vec n)), IsOpenBox U →
    ∀ (f : ℕ → ℕ → Vec n → Mat m n → ℝ) (g : ℕ → Vec n → Mat m n → ℝ)
      (h : Vec n → Mat m n → ℝ),
      (∀ ℓ j, InGrowthClassOn p α₁ α₂ α₃ U (f ℓ j)) → (∀ ℓ, InGrowthClassOn p α₁ α₂ α₃ U (g ℓ)) →
      InGrowthClassOn p α₁ α₂ α₃ U h →
      (∀ ℓ, GammaConvergesOn p U (f ℓ) (g ℓ)) → GammaConvergesOn p U g h →
      ∃ J : ℕ → ℕ, ∀ j : ℕ → ℕ, (∀ᶠ ℓ in atTop, J ℓ ≤ j ℓ) →
        GammaConvergesOn p U (fun ℓ => f ℓ (j ℓ)) h

end GClosure.Registry
