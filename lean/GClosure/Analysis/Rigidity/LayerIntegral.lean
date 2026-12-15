module

public import GClosure.Analysis.Rigidity.LayerGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! # Two integral estimates for homothetic layers -/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace GClosure.Analysis.Rigidity.Layers

variable {A S : Set ℂ} {o : ℂ} {t r : ℝ} {F G : ℂ → ℝ}

theorem mono (h : IntegrableOn G A) (hn : ∀ x, 0 ≤ G x) (hs : S ⊆ A) :
    (∫ x in S, G x) ≤ ∫ x in A, G x :=
  setIntegral_mono_set h (ae_of_all _ hn) (Eventually.of_forall hs)

theorem shrink_integral (ht : t < 1) (hs : MeasurableSet S)
    (hF : IntegrableOn F (shrink o t '' S)) :
    IntegrableOn (fun x => F (shrink o t x)) S ∧
    (∫ x in S, F (shrink o t x)) = ((1-t)^2)⁻¹ * ∫ z in shrink o t '' S, F z := by
  have hc : Continuous (shrink o t) := by unfold shrink; fun_prop
  have hm := (hc.measurableEmbedding (shrink_inj o ht)).measurableSet_image' hs
  let f := (shrink o t '' S).indicator F
  have he : S.indicator (fun x => F (shrink o t x)) =
      fun x : ℂ => f ((1-t) • x + t • o) := by
    funext x
    change _ = (shrink o t '' S).indicator F (shrink o t x)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem (mem_image_of_mem _ hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (shrink_inj o ht).mem_set_image.mp hx)]
  constructor
  · rw [← integrable_indicator_iff hs, he]
    exact (integrable_comp_smul_iff volume (fun z : ℂ => f (z + t • o))
      (sub_pos.mpr ht).ne').mpr ((measurePreserving_add_right volume (t • o)).integrable_comp_of_integrable
        (hF.integrable_indicator hm))
  · rw [← integral_indicator hs, he, Measure.integral_comp_smul_of_nonneg volume
      (fun z : ℂ => f (z + t • o)) (1-t) (hR := (sub_pos.mpr ht).le),
      integral_add_right_eq_self, Complex.finrank_real_complex, smul_eq_mul, integral_indicator hm]

def localMass (A : Set ℂ) (G : ℂ → ℝ) (r : ℝ) (x : ℂ) :=
  ∫ z in A ∩ ball x r, G z

theorem mass_integral (hG : IntegrableOn G A) (hr : 0 ≤ r) :
    Integrable (localMass A G r) ∧
    (∫ x, localMass A G r x) = (r^2 * Real.pi) * ∫ z in A, G z := by
  let f := fun x z : ℂ => (ball z r).indicator (fun _ => G z) x
  have hm : AEStronglyMeasurable (Function.uncurry f)
      ((volume : Measure ℂ).prod (volume.restrict A)) := by
    have H : MeasurableSet {p : ℂ × ℂ | dist p.1 p.2 < r} :=
      (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
    exact hG.aestronglyMeasurable.comp_snd.indicator H
  have hv (z : ℂ) : volume.real (ball z r) = r^2 * Real.pi := by
    simp [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  have hf : Integrable (Function.uncurry f)
      ((volume : Measure ℂ).prod (volume.restrict A)) := by
    rw [integrable_prod_iff' hm]
    constructor
    · exact ae_of_all _ fun z => (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (C := G z) measure_ball_lt_top.ne)
    · have he (z : ℂ) : (∫ x : ℂ, ‖Function.uncurry f (x,z)‖) = r^2 * Real.pi * ‖G z‖ := by
        simp only [Function.uncurry, f, norm_indicator_eq_indicator_norm,
          integral_indicator measurableSet_ball, setIntegral_const, hv, smul_eq_mul]
      simp_rw [he]
      exact hG.norm.const_mul _
  have hx : localMass A G r = fun x => ∫ z in A, f x z := by
    funext x
    have he : f x = (ball x r).indicator G := by
      funext z
      simp only [f, Set.indicator, mem_ball, dist_comm x z]
    rw [he, setIntegral_indicator measurableSet_ball]
    rfl
  rw [hx]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [integral_integral_swap hf]
  simp only [f, integral_indicator measurableSet_ball, setIntegral_const, hv,
    smul_eq_mul, integral_const_mul]

end GClosure.Analysis.Rigidity.Layers

