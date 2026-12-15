module

public import GClosure.LocalClosure.Definitions

@[expose] public section

/-!
# Domain independence of the localized `G`-class: statement

The same definitions are repeated in `Statements.lean`. The proof is in
`GClosure/LocalClosure/DomainIndependence.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- **Domain independence of $\mathcal{G}_\theta(\Omega)$** (Section 6, after equation (6.2);
Babadjian–Barchiesi, Lemma 3.4, with the localization hypothesis explicit): the class of
localized effective densities does not depend on the nonempty bounded open set $\Omega$. -/
def LocalizedGClassDomainIndependence : Prop :=
  ∀ (m n N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ (α₁ α₂ α₃ : ℝ) (W : Fin N → Mat m n → ℝ) (θ : Fin N → ℝ) (Ω Ω' : Set (Vec n)),
      IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      IsOpen Ω' → Bornology.IsBounded Ω' → Ω'.Nonempty →
      LocalizedGClass p α₁ α₂ α₃ W Ω θ = LocalizedGClass p α₁ α₂ α₃ W Ω' θ

end GClosure.Registry
