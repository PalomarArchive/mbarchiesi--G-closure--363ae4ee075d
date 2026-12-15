module

public import GClosure.LocalClosure.QuasiconvexClosure
public import GClosure.LocalClosure.BlowUpBasics

@[expose] public section

/-!
# Measurability and convergence on a fixed gradient field

Use simple matrix fields for Carathéodory measurability on the given domain.
The common upper growth bound then gives convergence for every fixed Sobolev map.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations

variable {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ} {U : Set (Vec n)}

/-- Measurability of a spatially varying density evaluated on a measurable field. -/
theorem InGrowthClassOn.aemeasurable_comp {f : Vec n → Mat m n → ℝ}
    (hf : InGrowthClassOn p α₁ α₂ α₃ U f)
    {G : Vec n → Mat m n} (hG : ∀ a i, AEMeasurable (fun x => G x a i) (volume.restrict U)) :
    AEMeasurable (fun x => f x (G x)) (volume.restrict U) := by
  let μ := volume.restrict U
  have hG_mat : AEMeasurable (fun x : Vec n => (G x : Fin m → Fin n → ℝ)) μ :=
    AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun i => hG a i
  let G' : Vec n → (Fin m → Fin n → ℝ) := hG_mat.mk (fun x => G x)
  have hG'_meas : Measurable G' := hG_mat.measurable_mk
  have hG_ae : (fun x : Vec n => (G x : Fin m → Fin n → ℝ)) =ᵐ[μ] G' := hG_mat.ae_eq_mk
  let S : ℕ → SimpleFunc (Vec n) (Fin m → Fin n → ℝ) :=
    SimpleFunc.approxOn G' hG'_meas Set.univ 0 (Set.mem_univ 0)
  have hS_aemeas : ∀ k : ℕ, AEMeasurable (fun x => f x (Matrix.of (S k x))) μ := by
    intro k
    have hsum : (fun x => f x (Matrix.of (S k x))) =
        ∑ A ∈ (S k).range, ((S k) ⁻¹' {A}).indicator (fun y => f y (Matrix.of A)) := by
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single (S k x)]
      · have hmem : x ∈ (S k) ⁻¹' {S k x} := Set.mem_preimage.mpr (Set.mem_singleton _)
        exact (Set.indicator_of_mem hmem (fun y => f y (Matrix.of (S k x)))).symm
      · intro A _ hA_ne
        have hnot : x ∉ (S k) ⁻¹' {A} := fun hmem =>
          hA_ne (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hmem)).symm
        exact Set.indicator_of_notMem hnot (fun y => f y (Matrix.of A))
      · intro hnot
        exact (hnot ((S k).mem_range_self x)).elim
    rw [hsum]
    refine Finset.aemeasurable_sum (S k).range fun A _ => ?_
    exact (hf.1 (Matrix.of A)).indicator
      ((S k).measurableSet_fiber A)
  have hcont_ae : ∀ᵐ x ∂μ, Continuous (f x) :=
    hf.2.mono fun _ h => h.2.2.2.1
  have hlim_ae : ∀ᵐ x ∂μ,
      Tendsto (fun k => f x (Matrix.of (S k x))) atTop
        (𝓝 (f x (Matrix.of (G' x)))) := by
    filter_upwards [hcont_ae] with x hx
    have hcont' : Continuous (fun M : Fin m → Fin n → ℝ => f x (Matrix.of M)) := hx
    exact (hcont'.tendsto (G' x)).comp
      (SimpleFunc.tendsto_approxOn hG'_meas (Set.mem_univ 0) (by simp))
  have hG'_aemeas : AEMeasurable (fun x => f x (Matrix.of (G' x))) μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop hS_aemeas hlim_ae
  refine hG'_aemeas.congr ?_
  filter_upwards [hG_ae] with x hx
  have hmat : Matrix.of (G' x) = G x := by
    ext a i
    exact (congrFun (congrFun hx a) i).symm
  rw [hmat]

variable [Fact (1 ≤ p)]

/-- The Frobenius norm to the growth power is integrable. -/
theorem integrable_matNorm_pow (hpt : p ≠ ⊤) {G : Vec n → Mat m n}
    (hG : ∀ a i, MemLp (fun x => G x a i) p (volume.restrict U)) :
    IntegrableOn (fun x => matNorm (G x) ^ p.toReal) U := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let S (x : Vec n) := ∑ a : Fin m, ∑ i : Fin n, |G x a i|
  have hS : MemLp S p (volume.restrict U) :=
    memLp_finsetSum Finset.univ fun a _ => memLp_finsetSum Finset.univ fun i _ =>
      (hG a i).norm
  have hm : AEMeasurable G (volume.restrict U) :=
    AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun i => (hG a i).aemeasurable
  have hc := (Real.continuous_rpow_const (q := p.toReal) ENNReal.toReal_nonneg).comp
    (continuous_matNorm_entries (m := m) (n := n))
  refine (hS.integrable_norm_rpow hp0 hpt).mono'
    (hc.measurable.comp_aemeasurable hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (matNorm_nonneg _) _)]
  exact Real.rpow_le_rpow (matNorm_nonneg _)
    ((GClosure.Homogenization.Variational.frobeniusNorm_le_sum_abs (G x)).trans
      (le_abs_self (S x))) ENNReal.toReal_nonneg

/-- The constant sequence of maps recovers the limit energy. -/
theorem integralFunctional_tendsto_of_ae (hpt : p ≠ ⊤) (hU : volume U ≠ ⊤)
    {V : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hV : ∀ k, InGrowthClassOn p α₁ α₂ α₃ U (V k))
    (hlim : ∀ᵐ x ∂volume.restrict U, ∀ A, Tendsto (fun k => V k x A) atTop (𝓝 (f x A)))
    (u : SobolevPair m n U p) :
    Tendsto (fun k => integralFunctional (V k) U u.val.2) atTop
      (𝓝 (integralFunctional f U u.val.2)) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hi := ((integrable_const (1 : ℝ)).add
    (integrable_matNorm_pow hpt (G := u.val.2) u.property.2.1)).const_mul α₃
  refine tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict U)
    (F := fun k x => ENNReal.ofReal (V k x (u.val.2 x)))
    (f := fun x => ENNReal.ofReal (f x (u.val.2 x)))
    (fun x => ENNReal.ofReal (α₃ * (1 + matNorm (u.val.2 x) ^ p.toReal)))
    (fun k => ((hV k).aemeasurable_comp (G := u.val.2)
      (fun a i => (u.property.2.1 a i).aemeasurable)).ennreal_ofReal) ?_ ?_ ?_
  · intro k
    exact (hV k).2.mono fun x hx => ENNReal.ofReal_le_ofReal (hx.2.2.2.2 _).2.2
  · refine ne_top_of_le_ne_top hi.hasFiniteIntegral.ne (lintegral_mono fun x => ?_)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · exact hlim.mono fun x hx => ENNReal.tendsto_ofReal (hx _)

/-- Differentiate the cost of shifting the limit gradient to a fixed slope. -/
theorem ae_shift_cost (hpt : p ≠ ⊤) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (u : SobolevPair m n U p) (ξ : Mat m n) :
    ∀ᵐ x ∂volume.restrict U, ∀ ρ : ℕ → ℝ, (∀ ℓ, 0 < ρ ℓ) → Tendsto ρ atTop (𝓝 0) →
      (∀ ℓ, affMap (ρ ℓ) x '' supercellOpen n 1 ⊆ U) →
      Tendsto (fun ℓ => ∫⁻ y in supercellOpen n 1, ENNReal.ofReal
        |matNorm (ξ - u.val.2 (affMap (ρ ℓ) x y)) ^ p.toReal -
         matNorm (ξ - u.val.2 x) ^ p.toReal|) atTop (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hi := integrable_matNorm_pow hpt (G := fun y => ξ - u.val.2 y)
    (U := U) (fun a i => (memLp_const (ξ a i)).sub (u.property.2.1 a i))
  have hm := ae_restrict_mem (μ := volume) hU.measurableSet
  filter_upwards [ae_restrict_of_ae
    (ae_tendsto_lintegral_cube_sub (hi.integrable_indicator hU.measurableSet).locallyIntegrable),
    hm] with x hx hxU ρ hρ ht hs
  have h := hx ρ hρ ht
  rw [Set.indicator_of_mem hxU] at h
  refine h.congr fun ℓ => lintegral_congr_ae ?_
  filter_upwards [ae_comp_affMap (hρ ℓ) x (hs ℓ) hm] with y hy
  rw [Set.indicator_of_mem hy]

end GClosure.Registry
