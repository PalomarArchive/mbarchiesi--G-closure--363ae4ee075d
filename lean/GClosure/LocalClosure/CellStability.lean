module

public import GClosure.Homogenization.HomogeneousCorollary
public import GClosure.Homogenization.UniformSlopeReplacement
public import GClosure.LocalClosure.AffineCellLower
public import GClosure.LocalClosure.CompactStability
public import GClosure.LocalClosure.FrozenComparison
public import GClosure.LocalClosure.PeriodicExtension
public import GClosure.LocalClosure.PeriodicQuasiconvexity

@[expose] public section

/-!
# Comparing a frozen density with a varying cell problem

Choose a single matrix box before fixing the spatial scale or the sequence index.
Only competitors below the frozen energy need slope replacement. The comparison
therefore works with an error bound on that box alone.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization

variable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α₁ α₂ α₃ : ℝ} {W : Mat m n → ℝ}

private theorem exists_frozen_cell_bound (hp : 1 < p) (hpt : p ≠ ⊤)
    (hg : InGrowthClass p α₁ α₂ α₃ W) (hq : IsQuasiconvex W) (ξ : Mat m n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ F : Variational.PeriodicDensity m n, Variational.HasPGrowth F p α₁ α₂ α₃ →
      ∀ d : ℝ≥0∞, (∀ G : Vec n → Mat m n, (∀ y a i, |G y a i| ≤ (R : ℝ)) →
        integralFunctional (fun _ => W) (supercellOpen n 1) G ≤
          integralFunctional F.toFun (supercellOpen n 1) G + d) →
      ENNReal.ofReal (W ξ) ≤ Variational.cellEnergy p F 1 ξ + ENNReal.ofReal ε + d := by
  obtain ⟨M, hM, hreplace⟩ := Variational.exists_uniform_bounded_slope_replacement
    hp hpt α₁ α₂ α₃ ξ (hg.2.2.2.2 ξ).1 hε
  obtain ⟨R, hR⟩ := exists_nat_gt (Variational.frobeniusNorm ξ + M)
  refine ⟨R, fun F hF d hd => ?_⟩
  rw [Variational.cellEnergy, ENNReal.iInf_add, ENNReal.iInf_add]
  refine le_iInf fun φ => ?_
  rcases le_total (Variational.supercellEnergy F 1 ξ φ) (ENNReal.ofReal (W ξ)) with hφ | hφ
  · obtain ⟨ψ, hlip, hgrad, hψ⟩ := hreplace 1 le_rfl F hF φ hφ
    have hbox (y : Vec n) (a : Fin m) (i : Fin n) : |(ξ + ψ.gradient y) a i| ≤ (R : ℝ) :=
      (abs_add_le _ _).trans ((add_le_add (Variational.abs_entry_le_frobeniusNorm ξ a i)
        (hgrad y a i)).trans hR.le)
    refine (quasiconvex_le_periodic hp hpt hg hq ξ ψ hM hlip hgrad).trans
      ((hd (fun y => ξ + ψ.gradient y) hbox).trans (add_le_add ?_ le_rfl))
    simpa only [Variational.supercellEnergy, Nat.cast_one, one_pow, ENNReal.ofReal_one,
      inv_one, one_mul, Variational.integralEnergy, integralFunctional] using hψ
  · exact hφ.trans (le_self_add.trans le_self_add)

/-- At each fixed scale compare with the affine weak limit. The error from the
varying densities vanishes in the sequence index, leaving the freezing error. -/
theorem exists_affine_stability_bound (hp : 1 < p) (hpt : p ≠ ⊤)
    (hg : InGrowthClass p α₁ α₂ α₃ W) (hq : IsQuasiconvex W) (ξ : Mat m n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ (V : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ),
      (∀ k, InGrowthClassOn p α₁ α₂ α₃ (supercellOpen n 1) (V k)) →
      InGrowthClassOn p α₁ α₂ α₃ (supercellOpen n 1) f →
      (∀ k, ∀ᵐ y ∂volume.restrict (supercellOpen n 1), IsQuasiconvex (V k y)) →
      (∀ᵐ y ∂volume.restrict (supercellOpen n 1), ∀ A,
        Tendsto (fun k => V k y A) atTop (𝓝 (f y A))) →
      ∀ e : Vec n → ℝ≥0∞, AEMeasurable e (volume.restrict (supercellOpen n 1)) →
      (∀ᵐ y ∂volume.restrict (supercellOpen n 1), ∀ A : Mat m n,
        (∀ a i, |A a i| ≤ (R : ℝ)) → ENNReal.ofReal |f y A - W A| ≤ e y) →
      ∀ w : ℕ → SobolevPair m n (supercellOpen n 1) p,
        SobolevWeaklyConverges w (SobolevPair.ofSobolevMap (Variational.affineSobolevMap p ξ)) →
      ∃ t : ℕ → ℝ≥0∞, Tendsto t atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
        ENNReal.ofReal (W ξ) ≤ integralFunctional (V k) (supercellOpen n 1) (w k).val.2 +
          ENNReal.ofReal ε + ENNReal.ofReal ε + t k + ∫⁻ y in supercellOpen n 1, e y := by
  obtain ⟨R, hR⟩ := exists_frozen_cell_bound hp hpt hg hq ξ hε
  refine ⟨R, ?_⟩
  intro V f hV hf hqV hlim e hem he w hw
  let Q := supercellOpen n 1
  choose F hF hFeq using fun k => exists_periodic_extension (hV k)
  obtain ⟨t, htm, ht, htlim⟩ := exists_compact_stability_error hp hpt hV hf hqV hlim R
  refine ⟨fun k => ∫⁻ y in Q, t k y, htlim, ?_⟩
  filter_upwards [eventual_cell_le_affine_energy hpt ξ hF hw hε] with k hk
  have heq (G : Vec n → Mat m n) :
      integralFunctional (F k).toFun Q G = integralFunctional (V k) Q G :=
    integralFunctional_congr_ae
      ((ae_restrict_mem (measurableSet_supercellOpen n 1)).mono (hFeq k)) G
  have hcmp (G : Vec n → Mat m n) (hG : ∀ y a i, |G y a i| ≤ (R : ℝ)) :
      integralFunctional (fun _ => W) Q G ≤ integralFunctional (F k).toFun Q G +
        ((∫⁻ y in Q, t k y) + ∫⁻ y in Q, e y) := by
    rw [heq, ← add_assoc]
    refine (integralFunctional_le_add_error (g := f) hem ?_ hG).trans
      (add_le_add (integralFunctional_le_add_error (htm k) ?_ hG) le_rfl)
    · filter_upwards [he] with y hy A hA
      rw [abs_sub_comm]
      exact hy A hA
    · filter_upwards [ht k] with y hy A hA
      rw [abs_sub_comm]
      exact hy A hA
  rw [heq] at hk
  refine (hR _ (hF k) _ hcmp).trans ?_
  rw [← add_assoc]
  exact add_le_add (add_le_add (add_le_add hk le_rfl) le_rfl) le_rfl

end GClosure.Registry
