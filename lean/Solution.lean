module

public import Main

@[expose] public section

/-!
# Solution

Proves the theorems of `Challenge.lean`. Their statements use the definitions of
`Statements.lean`, imported here through `Main.lean`, of which `Challenge.lean`
contains a verbatim copy. Each proof is the corresponding theorem of `Main.lean`,
in the namespace `GClosureMain`.
-/

namespace GClosureChallenge

open GClosureStatements

/-- Theorem 2.1: continuity of periodic homogenization under Γ-convergence. -/
theorem theorem_2_1 : Theorem_2_1 :=
  GClosureMain.theorem_2_1

/-- Corollary 2.2: homogeneous effective density. -/
theorem corollary_2_2 : Corollary_2_2 :=
  GClosureMain.corollary_2_2

/-- Section 6, after (6.2): the localized class `𝒢_θ(Ω)` does not depend on `Ω`. -/
theorem domainIndependence : DomainIndependence :=
  GClosureMain.domainIndependence

/-- Theorem 1.1, inclusion `𝒢_θ(Ω) ⊆ G_θ`. -/
theorem theorem_1_1_inclusion : Theorem_1_1_inclusion :=
  GClosureMain.theorem_1_1_inclusion

/-- Theorem 1.1, identity (6.6) `𝒢_θ(Ω) = G_θ`, with H1 as an explicit premise. -/
theorem theorem_1_1_identity : Theorem_1_1_identity :=
  GClosureMain.theorem_1_1_identity

/-- Theorem 1.1, equivalence (i) ⇔ (ii), with H1 as an explicit premise. -/
theorem theorem_1_1_local : Theorem_1_1_local :=
  GClosureMain.theorem_1_1_local

/-- Corollary 6.3: a realization on the whole cube `Q` implies `W* ∈ G_θ`. -/
theorem corollary_6_3_closure : Corollary_6_3_closure :=
  GClosureMain.corollary_6_3_closure

/-- Corollary 6.3: the equivalence on `Q`, with H1 as an explicit premise. -/
theorem corollary_6_3 : Corollary_6_3 :=
  GClosureMain.corollary_6_3

/-- Corollary 7.1, estimate (7.1). -/
theorem corollary_7_1 : Corollary_7_1 :=
  GClosureMain.corollary_7_1

/-- Corollary 7.2, estimate (7.3). -/
theorem corollary_7_2 : Corollary_7_2 :=
  GClosureMain.corollary_7_2

/-- Theorem 1.2: frame-indifferent polyconvex `W_±` in a common class `𝓕(α,4)` and a measurable 1-periodic `χ` with fractions `1/2`. -/
theorem theorem_1_2_constituents : Theorem_1_2_constituents :=
  GClosureMain.theorem_1_2_constituents

/-- Theorem 1.2: `f_hom(0) = 0`. -/
theorem theorem_1_2_hom_zero : Theorem_1_2_hom_zero :=
  GClosureMain.theorem_1_2_hom_zero

/-- Theorem 1.2: the minimum `δ_L` in (8.5) is attained. -/
theorem theorem_1_2_attained : Theorem_1_2_attained :=
  GClosureMain.theorem_1_2_attained

/-- Theorem 1.2: the right inequalities of (1.3), `δ_L ≤ c_L(f,0) ≤ C dist(√2 L, ℤ)² / L²` and `c_L(f,0) ≤ C / L²`. -/
theorem theorem_1_2_upper : Theorem_1_2_upper :=
  GClosureMain.theorem_1_2_upper

/-- Theorem 1.2: the left inequality of (1.3), `c dist(√2 L, ℤ)² / L² ≤ δ_L`. -/
theorem theorem_1_2_lower : Theorem_1_2_lower :=
  GClosureMain.theorem_1_2_lower

/-- Theorem 1.2: `0 < δ_L < ∞` for every `L ≥ 1`. -/
theorem theorem_1_2_positive : Theorem_1_2_positive :=
  GClosureMain.theorem_1_2_positive

/-- Theorem 1.2: `δ_L ≤ c_L(f,ξ)` and `δ_L ≤ 𝒬[c_L(f,·)](ξ)` for all `L ≥ 1` and all `ξ`, and `0 < min_{1≤j≤J} δ_j ≤ 𝒬[b_J](0)` for all `J ≥ 1`. -/
theorem theorem_1_2_envelope : Theorem_1_2_envelope :=
  GClosureMain.theorem_1_2_envelope

/-- Corollary 8.4: `c/J⁴ ≤ 𝒬[b_J](0) ≤ b_J(0) ≤ C/J⁴` for every `J ≥ 1`. -/
theorem corollary_8_4 : Corollary_8_4 :=
  GClosureMain.corollary_8_4

/-- The conjunction of the eighteen statements above. -/
theorem main_goal : MainGoal :=
  GClosureMain.main_goal

end GClosureChallenge
