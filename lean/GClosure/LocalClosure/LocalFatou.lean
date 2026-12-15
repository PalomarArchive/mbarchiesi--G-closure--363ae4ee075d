module

public import GClosure.LocalClosure.BlowUpBasics
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

/-!
# From a lower bound on shrinking cubes to the integral lower bound

Average over all base points, first taking the liminf along the original sequence
and then the liminf in the scale. Tonelli and translation invariance control each
average by the original energy. Only cubes contained in the open set are needed
at each good point.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations

variable {n : ℕ}

private theorem lintegral_cube_mean_le (r : ℝ) (U : Set (Vec n))
    {g : Vec n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in U, ∫⁻ y in supercellOpen n 1, g (affMap r x y)) ≤ ∫⁻ x, g x := by
  refine (lintegral_mono_set (subset_univ U)).trans ?_
  rw [Measure.restrict_univ]
  have h : Measurable (Function.uncurry (fun x y => g (affMap r x y))) :=
    hg.comp ((measurable_snd.const_smul r).add measurable_fst)
  rw [lintegral_lintegral_swap h.aemeasurable]
  simp only [affMap, lintegral_add_left_eq_self, setLIntegral_const,
    volume_supercellOpen n zero_le_one, ENNReal.ofReal_one, one_pow, mul_one, le_refl]

/-- Integrate a pointwise lower bound obtained by localizing an energy sequence. -/
theorem lintegral_le_liminf_of_cube_means {U : Set (Vec n)} (hU : IsOpen U)
    {f : ℕ → Vec n → ℝ≥0∞} {g : Vec n → ℝ≥0∞}
    (hf : ∀ k, AEMeasurable (f k) (volume.restrict U))
    (hloc : ∀ᵐ x ∂volume.restrict U, ∀ ρ : ℕ → ℝ, (∀ ℓ, 0 < ρ ℓ) →
      Tendsto ρ atTop (𝓝 0) → (∀ ℓ, affMap (ρ ℓ) x '' supercellOpen n 1 ⊆ U) →
      g x ≤ liminf (fun ℓ => liminf (fun k =>
        ∫⁻ y in supercellOpen n 1, f k (affMap (ρ ℓ) x y)) atTop) atTop) :
    (∫⁻ x in U, g x) ≤ liminf (fun k => ∫⁻ x in U, f k x) atTop := by
  let F k := U.indicator ((hf k).mk (f k))
  have hm (k : ℕ) : Measurable (F k) := (hf k).measurable_mk.indicator hU.measurableSet
  have heq (k : ℕ) : f k =ᵐ[volume.restrict U] F k := by
    filter_upwards [ae_restrict_mem hU.measurableSet, (hf k).ae_eq_mk] with x hx h
    exact h.trans (indicator_of_mem hx _).symm
  let r (ℓ : ℕ) := 1 / ((ℓ : ℝ) + 1)
  let A (ℓ k : ℕ) (x : Vec n) := ∫⁻ y in supercellOpen n 1, F k (affMap (r ℓ) x y)
  have hA (ℓ k : ℕ) : Measurable (A ℓ k) :=
    Measurable.lintegral_prod_right (f := fun x y => F k (affMap (r ℓ) x y))
      ((hm k).comp ((measurable_snd.const_smul (r ℓ)).add measurable_fst))
  have hbound (ℓ k : ℕ) : (∫⁻ x in U, A ℓ k x) ≤ ∫⁻ x in U, f k x := by
    refine (lintegral_cube_mean_le (r ℓ) U (hm k)).trans_eq ?_
    unfold F
    rw [lintegral_indicator hU.measurableSet]
    exact lintegral_congr_ae (hf k).ae_eq_mk.symm
  have hle : ∀ᵐ x ∂volume.restrict U,
      g x ≤ liminf (fun ℓ => liminf (fun k => A ℓ k x) atTop) atTop := by
    filter_upwards [hloc, ae_restrict_mem hU.measurableSet] with x hx hxU
    have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨ρ, hρ, he, hs⟩ := exists_scales_in_domain hU hxU (ρ := r)
      (fun ℓ => by unfold r; positivity) hr
    refine (hx ρ hρ (hr.congr' he) hs).trans_eq (liminf_congr ?_)
    filter_upwards [he] with ℓ hℓ
    refine liminf_congr (Eventually.of_forall fun k => ?_)
    unfold A
    rw [hℓ]
    exact lintegral_congr_ae (ae_comp_affMap (hρ ℓ) x (hs ℓ)
      (P := fun y => f k y = F k y) (heq k))
  refine (lintegral_mono_ae hle).trans ((lintegral_liminf_le
    (f := fun ℓ x => liminf (fun k => A ℓ k x) atTop)
    (fun ℓ => Measurable.liminf (hA ℓ))).trans ?_)
  apply liminf_le_of_frequently_le'
  exact .of_forall fun ℓ => (lintegral_liminf_le (hA ℓ)).trans
    (liminf_le_liminf (Eventually.of_forall (hbound ℓ)))

end GClosure.Registry
