module

public import Statements
public import GClosure

@[expose] public section

/-!
# Main: `main_goal : GClosureStatements.MainGoal`

Each statement of `Statements.lean` is proved here from the theorems of the library
`GClosure`. The definitions of `Statements.lean` are copies of the library's definitions and
unfold to them. Thirteen statements are library theorems used as they are. The three parts of
Theorem 1.1 are library theorems applied after introducing the variables. The two statements
on Corollary 6.3 are assembled here: `corollary_6_3_closure` from the library's whole-cube
lemma and the passage from weak-star convergence to convergence of the fractions, and
`corollary_6_3` from `corollary_6_3_closure` and the reverse inclusion of Theorem 1.1.
-/

namespace GClosureMain

open GClosureStatements

/-! ## Statements of Sections 2 and 6 proved by library theorems -/

theorem theorem_2_1 : Theorem_2_1 :=
  GClosure.Registry.homogenization_continuity

theorem corollary_2_2 : Corollary_2_2 :=
  GClosure.Registry.homogeneous_effective_density

theorem domainIndependence : DomainIndependence :=
  GClosure.Registry.localizedGClass_domain_independence

/-- The diagonal selection theorem (formerly H4), in the independent statement vocabulary. -/
theorem gammaDiagonalProperty (m n : ℕ) (p : ENNReal) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) :
    GammaDiagonalProperty m n p α₁ α₂ α₃ :=
  GClosure.Registry.gammaDiagonalProperty m n p α₁ α₂ α₃

/-- Uniform local Lipschitz continuity (formerly H7), in the independent statement vocabulary. -/
theorem quasiconvexLocallyLipschitz (m n : ℕ) (p : ENNReal) :
    QuasiconvexLocallyLipschitz m n p :=
  GClosure.Registry.quasiconvexLocallyLipschitz m n p

/-- Periodic homogenization (H2) follows from localized compactness (H1)
at the same dimensions, exponent and growth constants. -/
theorem periodicHomogenization_of_compactness (m n : ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (α₁ α₂ α₃ : ℝ) (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃) :
    PeriodicHomogenizationTheorem m n p α₁ α₂ α₃ :=
  GClosure.Registry.periodicHomogenization_of_compactness m n p α₁ α₂ α₃ hcomp

/-- Pointwise stability of quasiconvex densities (formerly H3). -/
theorem quasiconvexStability (m n : ℕ) (p : ENNReal) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) :
    QuasiconvexStability m n p α₁ α₂ α₃ :=
  GClosure.Registry.quasiconvexStability m n p α₁ α₂ α₃

/-- Freezing at almost every point for every positive sequence of scales tending to zero (H5). -/
theorem freezingLemma (m n : ℕ) (p : ENNReal) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) :
    FreezingLemma m n p α₁ α₂ α₃ :=
  GClosure.Registry.freezingLemma m n p α₁ α₂ α₃

/-- Derive the original freezing lemma H5 from stability H3 with the same growth data. -/
theorem freezingLemma_of_quasiconvexStability (m n : ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (α₁ α₂ α₃ : ℝ) (hstab : QuasiconvexStability m n p α₁ α₂ α₃) :
    FreezingLemma m n p α₁ α₂ α₃ :=
  GClosure.Registry.freezingLemma_of_quasiconvexStability m n p α₁ α₂ α₃ hstab

/-- Quasiconvexity of the localized limit (formerly H6), in the independent statement vocabulary. -/
theorem effectiveDensityQuasiconvex (m n : ℕ) (p : ENNReal) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) :
    EffectiveDensityQuasiconvex m n p α₁ α₂ α₃ :=
  GClosure.Registry.effectiveDensityQuasiconvex m n p α₁ α₂ α₃

theorem theorem_1_1_inclusion : Theorem_1_1_inclusion := by
  intro m n N p _ hn hp hp_top α₁ α₂ α₃ W θ hW hθ Ω hΩ hΩb hΩne
  exact GClosure.Registry.localizedGClass_subset_periodicClosure_of_isOpen
    hn hp hp_top hW hθ hΩ hΩb hΩne

theorem theorem_1_1_identity : Theorem_1_1_identity := by
  intro m n N p _ hn hp hp_top α₁ α₂ α₃ hcomp W θ hW hθ Ω hΩ hΩb hΩne
  exact GClosure.Registry.localizedGClass_eq_periodicClosureClass
    hn hp hp_top hcomp hW hθ hΩ hΩb hΩne

theorem theorem_1_1_local : Theorem_1_1_local := by
  intro m n N p _ hn hp hp_top α₁ α₂ α₃ hcomp W hW
    Ω hΩ hΩb hΩne θ hθm hθ Wstar hWstar
  exact GClosure.Registry.localGClosureEquivalence_of_nonempty
    hn hp hp_top hcomp hW hΩ hΩb hΩne hθm hθ hWstar

/-! ## Corollary 6.3 -/

theorem corollary_6_3_closure : Corollary_6_3_closure := by
  intro m n N p _ hn hp hp_top α₁ α₂ α₃ W θ hW hθ Wstar hWstar χ hχ hweak hΓ
  exact GClosure.Registry.mem_periodicClosureClass_of_gammaConvergesOn_unitCube
    hn hp hp_top hW hθ hWstar hχ
    (fun i => GClosure.Registry.tendsto_phaseFraction_of_phaseWeakStarConverges hweak i) hΓ

theorem corollary_6_3 : Corollary_6_3 := by
  intro m n N p _ hn hp hp_top α₁ α₂ α₃ hcomp W θ hW hθ Wstar hWstar
  constructor
  · rintro ⟨-, χ, hχ, hweak, hΓ⟩
    exact ⟨χ, hχ, hweak, hΓ _ (GClosure.Registry.isOpenBox_supercellOpen n).isOpen subset_rfl⟩
  · rintro ⟨χ, hχ, hweak, hΓ⟩
    exact GClosure.Registry.periodicClosureClass_subset_localizedGClass
      hp hp_top hcomp hW hθ
      (corollary_6_3_closure m n N p hn hp hp_top α₁ α₂ α₃ W θ hW hθ Wstar hWstar χ hχ hweak hΓ)

/-! ## Section 7 -/

theorem corollary_7_1 : Corollary_7_1 :=
  GClosure.Registry.uniform_supercell_approximation

theorem corollary_7_2 : Corollary_7_2 :=
  GClosure.Registry.continuity_uniform_in_period

/-! ## Theorem 1.2 -/

/-- Planar geometric rigidity (H9) in the independent statement vocabulary. -/
theorem geometricRigidity : GeometricRigidity :=
  GClosure.Example.geometricRigidity

theorem theorem_1_2_constituents : Theorem_1_2_constituents :=
  GClosure.Example.theorem_1_2_constituents

theorem theorem_1_2_hom_zero : Theorem_1_2_hom_zero :=
  GClosure.Example.theorem_1_2_hom_zero

theorem theorem_1_2_attained : Theorem_1_2_attained :=
  GClosure.Example.theorem_1_2_attained

theorem theorem_1_2_upper : Theorem_1_2_upper :=
  GClosure.Example.theorem_1_2_upper

theorem theorem_1_2_lower : Theorem_1_2_lower :=
  GClosure.Example.theorem_1_2_lower

theorem theorem_1_2_positive : Theorem_1_2_positive :=
  GClosure.Example.theorem_1_2_positive

theorem theorem_1_2_envelope : Theorem_1_2_envelope :=
  GClosure.Example.theorem_1_2_envelope

/-! ## Corollary 8.4 -/

theorem corollary_8_4 : Corollary_8_4 :=
  GClosure.Example.corollary_8_4

/-! ## The main goal -/

/-- All statements of `Statements.lean`. Each conditional statement carries its assumed
results as hypotheses, so this theorem depends on no axiom beyond the three standard ones
of Lean and Mathlib. -/
theorem main_goal : MainGoal :=
  ⟨theorem_2_1, corollary_2_2, domainIndependence, theorem_1_1_inclusion,
    theorem_1_1_identity, theorem_1_1_local, corollary_6_3_closure, corollary_6_3,
    corollary_7_1, corollary_7_2, theorem_1_2_constituents, theorem_1_2_hom_zero,
    theorem_1_2_attained, theorem_1_2_upper, theorem_1_2_lower, theorem_1_2_positive,
    theorem_1_2_envelope, corollary_8_4⟩

end GClosureMain
