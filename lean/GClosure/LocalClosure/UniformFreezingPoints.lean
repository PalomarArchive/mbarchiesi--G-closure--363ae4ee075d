module

public import GClosure.LocalClosure.BlowUpBasics
public import GClosure.LocalClosure.QuasiconvexClosure
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-!
# Uniform freezing on compact matrix boxes

The density restricted to a compact matrix box is an integrable function with
values in the space of continuous functions on that box. Differentiation of
this function controls the error in the supremum norm.
-/

open GClosure.Foundations MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

/-- At almost every base point the rescaled density freezes uniformly over bounded matrices,
with an error tending to zero in mean on the unit cube. -/
theorem ae_uniform_freezing {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : Vec n → Mat m n → ℝ} (hf : InGrowthClassOn p α₁ α₂ α₃ Ω f) :
    ∀ᵐ x₀ ∂volume.restrict Ω, ∀ R : ℕ, ∀ ρ : ℕ → ℝ, (∀ ℓ, 0 < ρ ℓ) →
      Tendsto ρ atTop (𝓝 0) → (∀ ℓ, affMap (ρ ℓ) x₀ '' supercellOpen n 1 ⊆ Ω) →
      ∃ e : ℕ → Vec n → ℝ≥0∞,
        (∀ ℓ, AEMeasurable (e ℓ) (volume.restrict (supercellOpen n 1))) ∧
        (∀ ℓ, ∀ᵐ y ∂volume.restrict (supercellOpen n 1), ∀ ξ : Mat m n,
          (∀ a i, |ξ a i| ≤ (R : ℝ)) →
            ENNReal.ofReal |f (affMap (ρ ℓ) x₀ y) ξ - f x₀ ξ| ≤ e ℓ y) ∧
        Tendsto (fun ℓ => ∫⁻ y in supercellOpen n 1, e ℓ y) atTop (𝓝 0) := by
  refine ae_all_iff.2 fun R => ?_
  let K : Set (Mat m n) := (Icc (-(R : ℝ)) (R : ℝ)).matrix
  have hK : IsCompact K := isCompact_Icc.matrix
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : SecondCountableTopology (Mat m n) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin n → ℝ))
  let F (x : Vec n) : C(K, ℝ) := ContinuousMap.mkD (K.domRestrict (f x)) 0
  have hFeq : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ : K, F x ξ = f x ξ := by
    filter_upwards [hf.2] with x hx ξ
    exact ContinuousMap.mkD_apply_of_continuous (hx.2.2.2.1.comp continuous_subtype_val)
  have hFm : AEMeasurable F (volume.restrict Ω) := by
    refine NullMeasurable.aemeasurable ?_
    change Measurable (show NullMeasurableSpace (Vec n) (volume.restrict Ω) → C(K, ℝ) from F)
    refine ContinuousMap.measurable_iff_eval.2 fun ξ => ?_
    exact ((hf.1 ξ).congr (hFeq.mono fun _ hx => (hx ξ).symm)).nullMeasurable.measurable'
  let G (ξ : Mat m n) : ℝ := α₃ * (1 + matNorm ξ ^ p.toReal)
  have hG : Continuous G :=
    continuous_const.mul (continuous_const.add
      ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp continuous_matNorm_entries))
  obtain ⟨M, hM⟩ := hK.bddAbove_image hG.continuousOn
  have hF : IntegrableOn F Ω := by
    refine (integrableOn_const (C := max M 0) hΩb.measure_lt_top.ne).mono'
      hFm.aestronglyMeasurable ?_
    filter_upwards [hf.2, hFeq] with x hx heq
    refine (ContinuousMap.norm_le _ (le_max_right M 0)).2 fun ξ => ?_
    rw [heq ξ, Real.norm_eq_abs, abs_of_nonneg (hx.2.2.2.2 ξ).1]
    exact (hx.2.2.2.2 ξ).2.2.trans ((hM (mem_image_of_mem G ξ.2)).trans (le_max_left M 0))
  let H := Ω.indicator F
  have hH : Integrable H volume := by
    change Integrable (Ω.indicator F) volume
    exact (integrable_indicator_iff (f := F) (μ := volume) hΩ.measurableSet).2 hF
  have hmem := ae_restrict_mem (μ := volume) hΩ.measurableSet
  filter_upwards [ae_restrict_of_ae (ae_tendsto_lintegral_cube_norm_sub hH.locallyIntegrable),
    hmem, hFeq] with x₀ hleb hx₀ heq ρ hρ hρlim hsub
  refine ⟨fun ℓ y => ENNReal.ofReal ‖H (affMap (ρ ℓ) x₀ y) - H x₀‖, ?_, ?_,
    hleb ρ hρ hρlim⟩
  · intro ℓ
    have hm := aemeasurable_comp_affMap (hρ ℓ) x₀ (hsub ℓ)
      (hH.aemeasurable.mono_measure Measure.restrict_le_self)
    exact (hm.sub aemeasurable_const).norm.ennreal_ofReal
  · intro ℓ
    filter_upwards [ae_comp_affMap (hρ ℓ) x₀ (hsub ℓ) hmem,
      ae_comp_affMap (hρ ℓ) x₀ (hsub ℓ) hFeq] with y hy hye ξ hξ
    let ξK : K := ⟨ξ, fun a i => abs_le.mp (hξ a i)⟩
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply, H,
      Set.indicator_of_mem hy, Set.indicator_of_mem hx₀, hye ξK, heq ξK] using
      (ContinuousMap.norm_coe_le_norm (H (affMap (ρ ℓ) x₀ y) - H x₀) ξK)

end GClosure.Registry
