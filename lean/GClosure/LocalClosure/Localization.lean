module

public import GClosure.LocalClosure.UrysohnClass
public import GClosure.LocalClosure.BoxIdentification
public import GClosure.LocalClosure.Inclusion

@[expose] public section

/-!
# Localization: from rational boxes to every open subset

The passage from the rational cubes to every open subset in the last paragraph of the proof of
Lemma 6.2 (`lem:diagonal`) of `G_closure.tex`, used in Steps 2 and 4 of the proof of Theorem 1.1.
Conditional on the
literature proposition `LocalizedGammaCompactnessStrong`.

* `gammaConvergesOn_of_forall_ratBox`: `Γ`-convergence to one density of the class on every
  rational box contained in a bounded open `Ω` implies `Γ`-convergence on every open subset of
  `Ω`.
* `gammaConvergesOn_of_forall_ratBox_unitCube`: the special case of the unit cube.
* `isEffectiveDensity_of_forall_ratBox`: the version for mixtures of phases.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- A rational box is bounded. -/
theorem isBounded_ratBox {n : ℕ} (a b : Fin n → ℚ) : Bornology.IsBounded (ratBox a b) :=
  isBounded_openBox _ _

/-- **Localization lemma, with strong recovery.** `Γ`-convergence on every rational box
contained in a bounded open set `Ω`, to one density `g ∈ 𝓕(α, p, Ω)`, implies `Γ`-convergence to
`g` on every open subset of `Ω`, with recovery sequences converging strongly in `L^p`
(last paragraph of the proof of Lemma 6.2, `lem:diagonal`). -/
theorem gammaConvergesOn_strongRecovery_of_forall_ratBox {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {fSeq : ℕ → Vec n → Mat m n → ℝ} (hf : ∀ k, InGrowthClassOn p α₁ α₂ α₃ Ω (fSeq k))
    {g : Vec n → Mat m n → ℝ} (hg : InGrowthClassOn p α₁ α₂ α₃ Ω g)
    (hbox : ∀ a b : Fin n → ℚ, ratBox a b ⊆ Ω → GammaConvergesOn p (ratBox a b) fSeq g) :
    ∀ A : Set (Vec n), IsOpen A → A ⊆ Ω →
      GammaConvergesOn p A fSeq g ∧ StrongRecovery p A fSeq g := by
  refine gammaConvergesOn_of_forall_subseq_ae_eq hp hp_top hcomp hΩ hΩb hf hg ?_
  intro σ τ f hσ hτ hfcl hlim
  have hint : ∀ (ξ : Mat m n) (a b : Fin n → ℚ), ratBox a b ⊆ Ω →
      ∫⁻ x in ratBox a b, ENNReal.ofReal (f x ξ) =
        ∫⁻ x in ratBox a b, ENNReal.ofReal (g x ξ) := by
    intro ξ a b hab
    have h1 := hlim _ (isOpen_ratBox a b) hab
    have h2 : GammaConvergesOn p (ratBox a b) (fun k => fSeq (σ (τ k))) g :=
      (hbox a b hab).subseq (σ := σ ∘ τ) (hσ.comp hτ)
    exact h1.lintegral_eq_of_limits (isBounded_ratBox a b) h2 ξ
  exact ae_forall_eq_of_forall_ratBox_lintegral_eq hΩ hΩb.measure_lt_top.ne hfcl hg hint

/-- **Localization lemma.** `Γ`-convergence on every rational box contained in a bounded open
set `Ω`, to one density `g ∈ 𝓕(α, p, Ω)`, implies `Γ`-convergence to `g` on every open subset of
`Ω`. -/
theorem gammaConvergesOn_of_forall_ratBox {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {fSeq : ℕ → Vec n → Mat m n → ℝ} (hf : ∀ k, InGrowthClassOn p α₁ α₂ α₃ Ω (fSeq k))
    {g : Vec n → Mat m n → ℝ} (hg : InGrowthClassOn p α₁ α₂ α₃ Ω g)
    (hbox : ∀ a b : Fin n → ℚ, ratBox a b ⊆ Ω → GammaConvergesOn p (ratBox a b) fSeq g) :
    ∀ A : Set (Vec n), IsOpen A → A ⊆ Ω → GammaConvergesOn p A fSeq g :=
  fun A hA hAΩ =>
    (gammaConvergesOn_strongRecovery_of_forall_ratBox hp hp_top hcomp hΩ hΩb hf hg hbox
      A hA hAΩ).1

/-- **Localization lemma on the unit cube** `Q = (0,1)ⁿ`. -/
theorem gammaConvergesOn_of_forall_ratBox_unitCube {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {fSeq : ℕ → Vec n → Mat m n → ℝ}
    (hf : ∀ k, InGrowthClassOn p α₁ α₂ α₃ (supercellOpen n 1) (fSeq k))
    {g : Vec n → Mat m n → ℝ} (hg : InGrowthClassOn p α₁ α₂ α₃ (supercellOpen n 1) g)
    (hbox : ∀ a b : Fin n → ℚ, ratBox a b ⊆ supercellOpen n 1 →
      GammaConvergesOn p (ratBox a b) fSeq g) :
    ∀ A : Set (Vec n), IsOpen A → A ⊆ supercellOpen n 1 → GammaConvergesOn p A fSeq g :=
  gammaConvergesOn_of_forall_ratBox hp hp_top hcomp (isOpenBox_supercellOpen n).isOpen
    (isOpenBox_supercellOpen n).isBounded hf hg hbox

/-- **Localization lemma for mixtures.** If the constituents are in `𝓕(α, p)`, the phase maps
are measurable, `W* ∈ 𝓕(α, p, Ω)` on a bounded open `Ω`, and the mixture functionals
`Γ`-converge to `W*` on every rational box contained in `Ω`, then `W*` is the effective density
of the phase maps on `Ω`. -/
theorem isEffectiveDensity_of_forall_ratBox {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    {χ : ℕ → Vec n → Fin N} (hχ : ∀ k, Measurable (χ k))
    {Wstar : Vec n → Mat m n → ℝ} (hWstar : InGrowthClassOn p α₁ α₂ α₃ Ω Wstar)
    (hbox : ∀ a b : Fin n → ℚ, ratBox a b ⊆ Ω →
      GammaConvergesOn p (ratBox a b) (fun k => mixtureDensity W (χ k)) Wstar) :
    IsEffectiveDensity p W Ω χ Wstar :=
  gammaConvergesOn_of_forall_ratBox hp hp_top hcomp hΩ hΩb
    (fun k => inGrowthClassOn_mixtureDensity hW (hχ k) Ω) hWstar hbox

end GClosure.Registry
