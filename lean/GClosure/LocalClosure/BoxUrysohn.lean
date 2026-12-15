module

public import GClosure.LocalClosure.GammaDiagonal

@[expose] public section

/-!
# Urysohn property on a box

The box recovery bound controls the Sobolev norms uniformly across subsequences.
Passing to a tail preserves weak convergence and the recovery energy inequality.
-/

open GClosure.Foundations MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

/-- **Urysohn property on one box.** If every subsequence has a further subsequence
that `Γ`-converges to `f`, then the full sequence `Γ`-converges to `f`. -/
theorem gammaConvergesOn_of_forall_subseq_box {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α₁ α₂ α₃ : ℝ} {U : Set (Vec n)} (hp : 1 < p) (hpt : p ≠ ⊤) (hU : IsOpenBox U)
    {fSeq : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hfSeq : ∀ k, InGrowthClassOn p α₁ α₂ α₃ U (fSeq k))
    (hf : InGrowthClassOn p α₁ α₂ α₃ U f)
    (hsub : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      GammaConvergesOn p U (fun k => fSeq (σ (τ k))) f) :
    GammaConvergesOn p U fSeq f := by
  refine gammaConvergesOn_of_forall_subseq_of_bounded hp hpt hU.isBounded hsub fun u => ?_
  let c := integralFunctional f U u.val.2
  have hc : c ≠ ⊤ := (integralFunctional_lt_top_of_inGrowthClassOn hpt hU.volume_ne_top hf u).ne
  have hC : c + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hc, ENNReal.one_ne_top⟩
  obtain ⟨R, hR⟩ := exists_box_recovery_bound (m := m)
    (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) hp hpt hU ‖u.lpData‖ (c + 1) hC
  refine ⟨R, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, hΓ⟩ := hsub σ hσ
  obtain ⟨v, hv, hlim⟩ := hΓ.2 u
  have hE : ∀ᶠ k in atTop, integralFunctional (fSeq (σ (τ k))) U (v k).val.2 ≤ c + 1 :=
    (eventually_lt_of_limsup_lt (hlim.trans_lt (ENNReal.lt_add_right hc one_ne_zero))).mono
      fun _ hk => hk.le
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hR (fun k => fSeq (σ (τ k))) v u (fun k => hfSeq (σ (τ k))) hv le_rfl hE)
  have hshift : StrictMono fun k : ℕ => k + K := strictMono_id.add_const K
  refine ⟨fun k => τ (k + K), hτ.comp hshift, fun k => v (k + K),
    hv.comp_strictMono hshift, fun k => hK (k + K) (Nat.le_add_left K k), ?_⟩
  exact (Tendsto.limsup_comp_le_limsup
    (u := fun k => integralFunctional (fSeq (σ (τ k))) U (v k).val.2)
    (tendsto_add_atTop_nat K)).trans hlim

end GClosure.Registry
