module

public import GClosure.LocalClosure.Inclusion
public import GClosure.LocalClosure.DomainIndependence

@[expose] public section

/-!
# The inclusion `𝒢_θ(Ω) ⊆ G_θ` on an arbitrary bounded open set

Unconditional consequence of the inclusion on the unit cube
(`GClosure/LocalClosure/Inclusion.lean`) and of domain independence
(`GClosure/LocalClosure/DomainIndependence.lean`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

private theorem isBounded_unitCube (n : ℕ) : Bornology.IsBounded (supercellOpen n (1 : ℝ)) := by
  refine (Metric.isBounded_Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => (1 : ℝ))).subset ?_
  intro x hx
  exact ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩

private theorem nonempty_unitCube (n : ℕ) : (supercellOpen n (1 : ℝ)).Nonempty :=
  ⟨fun _ => 1 / 2, fun _ => ⟨by norm_num, by norm_num⟩⟩

/-- **Theorem 1.1, inclusion `𝒢_θ(Ω) ⊆ G_θ` on an arbitrary nonempty bounded open set**
(proved): combine the inclusion on the unit cube with domain independence. -/
theorem localizedGClass_subset_periodicClosure_of_isOpen {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ} {W : Fin N → Mat m n → ℝ}
    {θ : Fin N → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) (hθ : IsFractionVector θ)
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) :
    LocalizedGClass p α₁ α₂ α₃ W Ω θ ⊆ PeriodicClosureClass p α₁ α₂ α₃ W θ := by
  rw [localizedGClass_domain_independence m n N p hp hp_top α₁ α₂ α₃ W θ Ω (supercellOpen n 1)
    hΩ hΩb hΩne (isOpen_supercellOpen n 1) (isBounded_unitCube n) (nonempty_unitCube n)]
  exact localizedGClass_subset_periodicClosure m n N p hn hp hp_top α₁ α₂ α₃ W θ hW hθ

end GClosure.Registry
