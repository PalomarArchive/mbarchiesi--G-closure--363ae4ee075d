module

public import GClosure.Homogenization.RegistryStatement
public import GClosure.Homogenization.HomogeneousCorollary

@[expose] public section

/-!
# Registry form of Corollary 2.2

Self-contained restatement of Corollary 2.2 in the structure-free vocabulary of
`RegistryStatement.lean` (the same definitions are repeated in `Statements.lean`),
and its proof from the bundled model.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- **Corollary 2.2 (homogeneous effective density).** Under the hypotheses of Theorem 2.1, if
the $\Gamma$-limit density is independent of $x$, $f(x, \xi) = W^*(\xi)$, then
$(f_k)_{\mathrm{hom}}(\xi) \to W^*(\xi)$ for every $\xi$; moreover $c_L(f_k, \xi) \to W^*(\xi)$ for
every fixed $L \ge 1$. -/
def HomogeneousEffectiveDensity : Prop :=
  ∀ (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ (fSeq : ℕ → Vec n → Mat m n → ℝ) (W : Mat m n → ℝ) (α₁ α₂ α₃ C_f : ℝ),
      (∀ k, IsPeriodicCaratheodoryDensity (fSeq k)) →
      IsPeriodicCaratheodoryDensity (fun _ : Vec n => W) →
      (∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) → HasUpperPGrowth (fun _ : Vec n => W) p C_f →
      GammaConvergesOnUnitCube p fSeq (fun _ : Vec n => W) →
      ∀ ξ : Mat m n,
        Filter.Tendsto (fun k => homogenizedEnergy p (fSeq k) ξ) Filter.atTop
          (nhds (ENNReal.ofReal (W ξ))) ∧
        ∀ L : ℕ, 1 ≤ L →
          Filter.Tendsto (fun k => cellEnergy p (fSeq k) L ξ) Filter.atTop
            (nhds (ENNReal.ofReal (W ξ)))

/-- **Corollary 2.2 (homogeneous effective density)**, registry form. Proved by transporting
the hypotheses to the bundled model of `VariationalModel.lean` (the bundled limit density
`toPeriodicDensity (fun _ => W) _` is homogeneous by definition) and applying
`Variational.homogenization_continuity_homogeneous`. -/
theorem homogeneous_effective_density : HomogeneousEffectiveDensity := by
  intro m n p _ hp hp_top fSeq W α₁ α₂ α₃ C_f hfSeq hW hgrowth hW_up hΓ ξ
  have hΓ' := hΓ.toVariational hfSeq hW
  have hg : ∀ k, GClosure.Homogenization.Variational.HasPGrowth
      (toPeriodicDensity (fSeq k) (hfSeq k)) p α₁ α₂ α₃ := fun k => (hgrowth k).toVariational
  have hup : GClosure.Homogenization.Variational.HasUpperPGrowth
      (toPeriodicDensity (fun _ : Vec n => W) hW) p C_f := hW_up.toVariational
  have key := GClosure.Homogenization.Variational.homogenization_continuity_homogeneous hp
    hp_top.ne hg hup hΓ' (W := W) (fun _ _ => rfl) ξ
  simp only [homogenizedEnergy_eq p _ (hfSeq _), cellEnergy_eq p _ (hfSeq _)]
  exact key

end GClosure.Registry
