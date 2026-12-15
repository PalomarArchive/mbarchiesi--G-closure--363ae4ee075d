module

public import GClosure.LocalClosure.CellStability
public import GClosure.LocalClosure.GradientDifferentiation
public import GClosure.LocalClosure.LocalFatou
public import GClosure.LocalClosure.ShiftComparison
public import GClosure.LocalClosure.StabilityLimits
public import GClosure.LocalClosure.UniformFreezingPoints
public import GClosure.LocalClosure.WeakAffineShift

@[expose] public section

/-!
# Stability under pointwise convergence of quasiconvex densities (H3)

At a typical point restrict to a small translated cube and adjust the weak limit
to be affine. The cost of the adjustment tends to zero by differentiation of the
gradient. Compare the adjusted energy with the frozen density via the unit cell.
First pass to the lower limit in the sequence index at each fixed radius, then
let the radius tend to zero. Integration in the cube center yields the lower
bound on the open set. The constant sequence gives recovery.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- Lower bound along any weakly convergent sequence for varying quasiconvex densities. -/
theorem integralFunctional_le_liminf_of_quasiconvex {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpt : p ≠ ⊤) {α₁ α₂ α₃ : ℝ}
    {U : Set (Vec n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {V : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hV : ∀ k, InGrowthClassOn p α₁ α₂ α₃ U (V k))
    (hf : InGrowthClassOn p α₁ α₂ α₃ U f)
    (hq : ∀ k, ∀ᵐ x ∂volume.restrict U, IsQuasiconvex (V k x))
    (hlim : ∀ᵐ x ∂volume.restrict U, ∀ A, Tendsto (fun k => V k x A) atTop (𝓝 (f x A)))
    {u : SobolevPair m n U p} {v : ℕ → SobolevPair m n U p}
    (hv : SobolevWeaklyConverges v u) :
    integralFunctional f U u.val.2 ≤ liminf (fun k => integralFunctional (V k) U (v k).val.2)
      atTop := by
  refine lintegral_le_liminf_of_cube_means hU
    (f := fun k y => ENNReal.ofReal (V k y ((v k).val.2 y)))
    (g := fun y => ENNReal.ofReal (f y (u.val.2 y)))
    (fun k => ((hV k).aemeasurable_comp (G := (v k).val.2)
      (fun a i => ((v k).property.2.1 a i).aemeasurable)).ennreal_ofReal) ?_
  filter_upwards [hf.2, ae_uniform_freezing hU hUb hf, ae_gradient_differentiation hpt hU hUb u,
    ae_all_iff.2 (fun k => (hV k).2), ae_all_iff.2 hq, hlim]
    with x hx hfreeze hgrad hxV hxq hxl ρ hρ ht hs
  have hqx : IsQuasiconvex (f x) := isQuasiconvex_of_tendsto
    (p := p) (α₃ := α₃) (V := fun k => V k x) (fun k => (hxV k).2.2.2.1) hxq
    (fun k A => ⟨((hxV k).2.2.2.2 A).1, ((hxV k).2.2.2.2 A).2.2⟩) hx.2.2.2.1 hxl
  refine le_iterated_liminf_of_comparison (hgrad ρ hρ ht hs) ?_
  intro ε hε
  obtain ⟨C, hC, hshift⟩ := exists_quasiconvex_shift_bound m n hp hpt α₁ α₂ α₃ hε
  obtain ⟨R, hR⟩ := exists_affine_stability_bound hp hpt hx hqx (u.val.2 x) hε
  obtain ⟨e, hem, he, helim⟩ := hfreeze R ρ hρ ht hs
  refine ⟨C, _, helim, fun ℓ => ?_⟩
  let T := affMap (ρ ℓ) x
  have hV' (k : ℕ) := (hV k).comp_affMap (hρ ℓ) x (hs ℓ)
  have hq' (k : ℕ) := ae_comp_affMap (hρ ℓ) x (hs ℓ) (hq k)
  obtain ⟨w, hw, hwg⟩ := exists_weak_affine_shift hpt hv (hρ ℓ) x (hs ℓ) (u.val.2 x)
  obtain ⟨t, htl, htk⟩ := hR (fun k y => V k (T y)) (fun y => f (T y)) hV'
    (hf.comp_affMap (hρ ℓ) x (hs ℓ)) hq' (ae_comp_affMap (hρ ℓ) x (hs ℓ) hlim)
    (e ℓ) (hem ℓ) (he ℓ) w hw
  refine ⟨t, htl, ?_⟩
  filter_upwards [htk] with k hk
  have hb := integralFunctional_shift_le hε hC hshift (hV' k) (hq' k)
    (G := fun y => (v k).val.2 (T y))
    (fun a i => aemeasurable_comp_affMap (hρ ℓ) x (hs ℓ)
      ((v k).property.2.1 a i).aemeasurable) (fun y => u.val.2 x - u.val.2 (T y))
  rw [funext (hwg k)] at hk
  exact hk.trans (add_le_add (add_le_add (add_le_add (add_le_add hb le_rfl) le_rfl)
    le_rfl) le_rfl)

/-- Stability on every open subset, with a lower bound along every subsequence
and recovery along the full sequence. This proves the original H3. -/
theorem quasiconvexStability (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) :
    QuasiconvexStability m n p α₁ α₂ α₃ := by
  intro hp hpt Ω _ hΩb V f hV hf hq hlim A hA hs
  have hAb := hΩb.subset hs
  have hVA := fun k => (hV k).mono hs
  have hlimA := ae_restrict_of_ae_restrict_of_subset hs hlim
  constructor
  · intro u v σ hσ hv
    refine integralFunctional_le_liminf_of_quasiconvex hp hpt.ne hA hAb
      (V := fun k => V (σ k)) (fun k => hVA (σ k)) (hf.mono hs)
      (fun k => ae_restrict_of_ae_restrict_of_subset hs (hq (σ k))) ?_ hv
    filter_upwards [hlimA] with x hx ξ
    exact (hx ξ).comp hσ.tendsto_atTop
  · intro u
    exact ⟨fun _ => u, tendsto_const_nhds,
      (integralFunctional_tendsto_of_ae hpt.ne hAb.measure_lt_top.ne hVA hlimA u).limsup_eq.le⟩

end GClosure.Registry
