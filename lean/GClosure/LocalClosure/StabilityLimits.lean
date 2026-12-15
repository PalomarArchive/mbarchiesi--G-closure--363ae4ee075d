module

public import GClosure.LocalClosure.GammaBasics

@[expose] public section

/-!
# Passing a local energy comparison through two lower limits

An eventual comparison in the sequence index may have a different starting
index at every scale. The matrix box and the coefficient of the slope error
are fixed for each tolerance before taking either limit.
-/

open Filter Topology
open scoped ENNReal

namespace GClosure.Registry

/-- Eliminate the error in the sequence, the two errors in the scale, and
finally the arbitrary positive tolerance, in that order. -/
theorem le_iterated_liminf_of_comparison {E : ℕ → ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    {d : ℕ → ℝ≥0∞} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (e : ℕ → ℝ≥0∞), Tendsto e atTop (𝓝 0) ∧
      ∀ ℓ, ∃ t : ℕ → ℝ≥0∞, Tendsto t atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
        b ≤ ENNReal.ofReal (1 + ε) * E ℓ k + ENNReal.ofReal ε + ENNReal.ofReal C * d ℓ +
          ENNReal.ofReal ε + ENNReal.ofReal ε + t k + e ℓ) :
    b ≤ liminf (fun ℓ => liminf (E ℓ) atTop) atTop := by
  let L (ℓ : ℕ) := liminf (E ℓ) atTop
  have bound (ε : ℝ) (hε : 0 < ε) : b ≤ ENNReal.ofReal (1 + ε) * liminf L atTop +
      ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε := by
    obtain ⟨C, e, he, hs⟩ := h ε hε
    let a := ENNReal.ofReal (1 + ε)
    let δ := ENNReal.ofReal ε
    have hc : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hs' (ℓ : ℕ) :
        b ≤ a * L ℓ + δ + ENNReal.ofReal C * d ℓ + δ + δ + e ℓ := by
      obtain ⟨t, ht, hle⟩ := hs ℓ
      obtain ⟨σ, hσ, hσt⟩ := exists_seq_tendsto_liminf (u := E ℓ) (f := atTop)
      have hm := ENNReal.Tendsto.const_mul hσ (Or.inr ha)
      have hh := (((((hm.add_const δ).add_const (ENNReal.ofReal C * d ℓ)).add_const δ).add_const δ).add
        (ht.comp hσt)).add_const (e ℓ)
      simpa only [add_zero] using ge_of_tendsto hh (hσt.eventually hle)
    obtain ⟨τ, hτ, hτt⟩ := exists_seq_tendsto_liminf (u := L) (f := atTop)
    have hm := ENNReal.Tendsto.const_mul hτ (Or.inr ha)
    have hh := ((((hm.add_const δ).add
      (ENNReal.Tendsto.const_mul (hd.comp hτt) (Or.inr hc))).add_const δ).add_const δ).add
        (he.comp hτt)
    simpa only [mul_zero, add_zero] using ge_of_tendsto hh (Eventually.of_forall fun j => hs' (τ j))
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have he := ENNReal.tendsto_ofReal h0
  have ha := ENNReal.tendsto_ofReal (h0.const_add 1)
  have hm := ENNReal.Tendsto.mul_const (b := liminf L atTop) ha
    (Or.inl (by simp))
  have hh := ((hm.add he).add he).add he
  simpa only [add_zero, ENNReal.ofReal_zero, ENNReal.ofReal_one, one_mul] using
    ge_of_tendsto hh (Eventually.of_forall fun k => bound (1 / ((k : ℝ) + 1)) (by positivity))

end GClosure.Registry
