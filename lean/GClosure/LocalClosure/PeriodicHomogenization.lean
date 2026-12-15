module

public import GClosure.LocalClosure.EffectiveQuasiconvexity
public import GClosure.LocalClosure.HomogeneousLimit
public import GClosure.LocalClosure.Inclusion
public import GClosure.LocalClosure.PeriodicCubeComparison
public import GClosure.LocalClosure.PeriodicDilation
public import GClosure.LocalClosure.UrysohnClass

@[expose] public section

/-!
# Periodic homogenization from localized compactness

Use compactness on a bounded open set containing both the requested domain
and the unit cube. Comparison of translated cubes forces every localized
limit to be homogeneous. Corollary 2.2 then identifies it on the unit cube
since integer dilation leaves the multicell formula invariant. The strong
recovery property allows passage from subsequences to the full sequence.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations

variable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α₁ α₂ α₃ : ℝ}
  {f : Vec n → Mat m n → ℝ} {j : ℕ → ℕ}

/-- A spatially constant limit on the unit cube must equal the multicell formula. -/
theorem eq_homogenizedEnergy_of_nat_dilation (hp : 1 < p) (hpt : p < ⊤)
    (hf : IsPeriodicCaratheodoryDensity f) (hg : HasPGrowth f p α₁ α₂ α₃)
    (hj : ∀ k, 0 < j k) {W : Mat m n → ℝ} (hW : InGrowthClass p α₁ α₂ α₃ W)
    (hΓ : GammaConvergesOn p (supercellOpen n 1)
      (fun k x => f ((j k : ℝ) • x)) (fun _ => W)) :
    W = fun ξ => (homogenizedEnergy p f ξ).toReal := by
  funext ξ
  have ht := (homogeneous_effective_density m n p hp hpt (fun k x => f ((j k : ℝ) • x))
    W α₁ α₂ α₃ α₃ (fun k => hf.nat_dilation (hj k)) (isPeriodicCaratheodoryDensity_const hW)
    (fun k => hg.nat_dilation (hj k)) (Eventually.of_forall fun _ A => (hW.2.2.2.2 A).2.2)
    (gammaConvergesOnUnitCube_iff.2 hΓ) ξ).1
  have hl : Tendsto (fun _ : ℕ => homogenizedEnergy p f ξ) atTop (𝓝 (ENNReal.ofReal (W ξ))) :=
    ht.congr (fun k => homogenizedEnergy_nat_dilation hf (hj k) ξ)
  rw [tendsto_nhds_unique tendsto_const_nhds hl, ENNReal.toReal_ofReal (hW.2.2.2.2 ξ).1]

/-- Compactness gives a subsequence with the prescribed homogeneous limit and
strong recovery on the requested domain. The limit has the same growth data. -/
theorem exists_periodic_homogenization_subseq (hp : 1 < p) (hpt : p < ⊤)
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    (hf : IsPeriodicCaratheodoryDensity f) (hg : HasPGrowth f p α₁ α₂ α₃)
    (hj : ∀ k, 0 < j k) (hlim : Tendsto j atTop atTop)
    {A : Set (Vec n)} (hA : IsOpen A) (hAb : Bornology.IsBounded A) :
    InGrowthClass p α₁ α₂ α₃ (fun ξ => (homogenizedEnergy p f ξ).toReal) ∧
    IsQuasiconvex (fun ξ => (homogenizedEnergy p f ξ).toReal) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      GammaConvergesOn p A (fun k x => f ((j (σ k) : ℝ) • x))
        (fun _ ξ => (homogenizedEnergy p f ξ).toReal) ∧
      StrongRecovery p A (fun k x => f ((j (σ k) : ℝ) • x))
        (fun _ ξ => (homogenizedEnergy p f ξ).toReal) := by
  let Q := supercellOpen n 1
  let Ω := A ∪ Q
  have hQ := isOpenBox_supercellOpen n
  have ho : IsOpen Ω := hA.union hQ.isOpen
  have hb : Bornology.IsBounded Ω := hAb.union hQ.isBounded
  have hne : Ω.Nonempty := hQ.nonempty.mono subset_union_right
  let V (k : ℕ) (x : Vec n) := f ((j k : ℝ) • x)
  have hV (k : ℕ) : InGrowthClassOn p α₁ α₂ α₃ Ω (V k) :=
    (hf.nat_dilation (hj k)).inGrowthClassOn (hg.nat_dilation (hj k)) Ω
  obtain ⟨σ, g, hσ, hg', hΓ⟩ := hcomp hp hpt Ω ho hb V hV
  have hq := effectiveDensityQuasiconvex m n p α₁ α₂ α₃ hp hpt Ω ho hb (fun k => V (σ k)) g
    (fun k => hV (σ k)) hg' (fun U hU hsub => (hΓ U hU hsub).1)
  have hc := periodic_limit_cube_comparison hp hpt.ne hf (hlim.comp hσ.tendsto_atTop) hb hΓ
  obtain ⟨W, hW, hWq, heq⟩ := exists_constant_of_cube_comparison ho hb hne hg' hq hc
  have hQΓ : GammaConvergesOn p Q (fun k => V (σ k)) (fun _ => W) :=
    (hΓ Q hQ.isOpen subset_union_right).1.congr_limit (ae_restrict_of_subset subset_union_right heq)
  have hident := eq_homogenizedEnergy_of_nat_dilation hp hpt hf hg
    (j := j ∘ σ) (fun k => hj (σ k)) hW hQΓ
  rw [← hident]
  have hAeq : ∀ᵐ x ∂volume.restrict A, ∀ ξ, g x ξ = W ξ := ae_restrict_of_subset subset_union_left heq
  have hAΓ := hΓ A hA subset_union_left
  exact ⟨hW, hWq, σ, hσ, hAΓ.1.congr_limit hAeq, hAΓ.2.congr_limit hAeq⟩

/-- The original H2 follows from H1 at the same dimensions, exponent and
growth constants. This includes arbitrary sequences of integer scales. -/
theorem periodicHomogenization_of_compactness (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (α₁ α₂ α₃ : ℝ) (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃) :
    PeriodicHomogenizationTheorem m n p α₁ α₂ α₃ := by
  intro hp hpt f hf hg
  have hQ := isOpenBox_supercellOpen n
  obtain ⟨hW, hq, -⟩ := exists_periodic_homogenization_subseq hp hpt hcomp hf hg
    (j := fun k => k + 1) (fun k => Nat.succ_pos k) (tendsto_add_atTop_nat 1)
    hQ.isOpen hQ.isBounded
  refine ⟨hW, hq, ?_⟩
  intro j hj A hA hAb
  let l (k : ℕ) := max (j k) 1
  have hl (k : ℕ) : 0 < l k := Nat.zero_lt_one.trans_le (le_max_right (j k) 1)
  have heq : ∀ᶠ k in atTop, j k = l k :=
    (hj.eventually (eventually_ge_atTop 1)).mono fun k hk => (max_eq_left hk).symm
  have ht : Tendsto l atTop atTop := hj.congr' heq
  have hV (k : ℕ) := (hf.nat_dilation (hl k)).inGrowthClassOn (hg.nat_dilation (hl k)) A
  refine GammaConvergesOn.of_eventually_eq
    (fSeq := fun k x => f ((l k : ℝ) • x)) (heq.mono fun k hk => by rw [hk]) ?_
  refine (gammaConvergesOn_of_forall_subseq_strongRecovery hp hpt hAb hV
    (inGrowthClassOn_const hW A) ?_).1
  intro σ hσ
  exact (exists_periodic_homogenization_subseq hp hpt hcomp hf hg
    (j := l ∘ σ) (fun k => hl (σ k)) (ht.comp hσ.tendsto_atTop) hA hAb).2.2

end GClosure.Registry
