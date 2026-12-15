module

public import GClosure.LocalClosure.GammaBasics
public import GClosure.LocalClosure.LpWeakSelection

@[expose] public section

/-!
# Weak subsequence selection for Sobolev pairs

Take a common weakly convergent subsequence of the finitely many `Lᵖ` components of the
Sobolev data. The limit components satisfy the distributional gradient identity by weak
convergence against smooth compactly supported test functions and their derivatives.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization.Variational (integralMulCLM tendsto_toWeakSpace_iff WeaklyConverges
  weaklyConverges_of_forall_component)

/-- Successively extracting subsequences preserves the weak limits of previously selected
coordinates. -/
private theorem exists_common_weak_subseq {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (x : ℕ → ι → E)
    (hs : ∀ (i : ι) (φ : ℕ → ℕ), StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (u : E), StrictMono ψ ∧
        Tendsto (fun k => toWeakSpace ℝ E (x (φ (ψ k)) i)) atTop (𝓝 (toWeakSpace ℝ E u))) :
    ∃ (φ : ℕ → ℕ) (u : ι → E), StrictMono φ ∧
      ∀ i, Tendsto (fun k => toWeakSpace ℝ E (x (φ k) i)) atTop (𝓝 (toWeakSpace ℝ E (u i))) := by
  classical
  have hfin (s : Finset ι) : ∃ (φ : ℕ → ℕ) (u : ι → E), StrictMono φ ∧
      ∀ i ∈ s, Tendsto (fun k => toWeakSpace ℝ E (x (φ k) i)) atTop
        (𝓝 (toWeakSpace ℝ E (u i))) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, x 0, strictMono_id, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨φ, u, hφ, hu⟩ := ih
      obtain ⟨ψ, v, hψ, hv⟩ := hs i φ hφ
      refine ⟨φ ∘ ψ, Function.update u i v, hφ.comp hψ, ?_⟩
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa only [Function.comp_apply, Function.update_self] using hv
      · have hjs := (Finset.mem_insert.mp hj).resolve_left hji
        simpa only [Function.comp_def, Function.update_of_ne hji] using
          (hu j hjs).comp hψ.tendsto_atTop
  obtain ⟨φ, u, hφ, hu⟩ := hfin Finset.univ
  exact ⟨φ, u, hφ, fun i => hu i (Finset.mem_univ i)⟩

/-- Weak convergence against a continuous compactly supported test function, expressed using
the representatives of the `Lᵖ` classes. -/
private theorem tendsto_integral_mul_of_weak {n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [IsFiniteMeasure (volume.restrict U)] {f : ℕ → Vec n → ℝ}
    (hf : ∀ k, MemLp (f k) p (volume.restrict U)) {z : Lp ℝ p (volume.restrict U)}
    (h : Tendsto (fun k => toWeakSpace ℝ _ ((hf k).toLp (f k))) atTop
      (𝓝 (toWeakSpace ℝ _ z))) {ψ : Vec n → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun k => ∫ x in U, f k x * ψ x) atTop (𝓝 (∫ x in U, z x * ψ x)) := by
  obtain ⟨B, hB⟩ := hψ.bounded_above_of_compact_support hc
  let ℓ := integralMulCLM (volume.restrict U) p ψ hψ.aestronglyMeasurable B
    (fun x => by simpa only [Real.norm_eq_abs] using hB x)
  have he (k : ℕ) : ℓ ((hf k).toLp (f k)) = ∫ x in U, f k x * ψ x := by
    change (∫ x in U, ψ x * ((hf k).toLp (f k)) x) = _
    refine integral_congr_ae ?_
    filter_upwards [(hf k).coeFn_toLp] with x hx
    rw [hx, mul_comm]
  have hz : ℓ z = ∫ x in U, z x * ψ x := by
    change (∫ x in U, ψ x * z x) = _
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm (ψ x) (z x))
  simpa only [he, hz] using tendsto_toWeakSpace_iff.mp h ℓ

/-- The weak coordinate limits of Sobolev data still satisfy the gradient identity. -/
private theorem hasWeakGradientOn_of_weak_limits {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [IsFiniteMeasure (volume.restrict U)] (v : ℕ → SobolevPair m n U p)
    {z : SobolevLpData m n U p}
    (hu : ∀ a, Tendsto (fun k => toWeakSpace ℝ _ ((v k).lpData.1 a)) atTop
      (𝓝 (toWeakSpace ℝ _ (z.1 a))))
    (hD : ∀ a i, Tendsto (fun k => toWeakSpace ℝ _ ((v k).lpData.2 a i)) atTop
      (𝓝 (toWeakSpace ℝ _ (z.2 a i)))) :
    ∀ a, HasWeakGradientOn U (fun x => z.1 a x) (fun x i => z.2 a i x) := by
  intro a i ψ hψ hψc hψU
  have hdψ : Continuous (fun x => (fderiv ℝ ψ x) (basisVec i)) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψc : HasCompactSupport (fun x => (fderiv ℝ ψ x) (basisVec i)) :=
    hψc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have hl := tendsto_integral_mul_of_weak (fun k => (v k).property.1 a) (hu a) hdψ hdψc
  have hr := tendsto_integral_mul_of_weak (fun k => (v k).property.2.1 a i) (hD a i) hψ.continuous hψc
  exact tendsto_nhds_unique hl (hr.neg.congr fun k =>
    ((v k).property.2.2 a i ψ hψ hψc hψU).symm)

/-- Every bounded sequence of Sobolev pairs on an open box admits a weakly convergent subsequence
when `1 < p < ∞`. -/
theorem exists_sobolev_weak_selection {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpt : p ≠ ⊤) (hU : IsOpenBox U)
    (x : ℕ → SobolevPair m n U p) {R : ℝ} (hb : ∀ k, ‖(x k).lpData‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (u : SobolevPair m n U p), StrictMono φ ∧
      SobolevWeaklyConverges (fun k => x (φ k)) u := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.volume_lt_top.ne
  let f (k : ℕ) : Fin m ⊕ (Fin m × Fin n) → Lp ℝ p (volume.restrict U) :=
    Sum.elim (x k).lpData.1 (fun ai => (x k).lpData.2 ai.1 ai.2)
  have hf (k : ℕ) (i : Fin m ⊕ (Fin m × Fin n)) : ‖f k i‖ ≤ R := by
    rcases i with a | ⟨a, i⟩
    · exact (norm_le_pi_norm (x k).lpData.1 a).trans ((norm_fst_le _).trans (hb k))
    · exact (norm_le_pi_norm ((x k).lpData.2 a) i).trans
        ((norm_le_pi_norm (x k).lpData.2 a).trans ((norm_snd_le _).trans (hb k)))
  obtain ⟨φ, w, hφ, hw⟩ := exists_common_weak_subseq f fun i ρ _ =>
    exists_weakLp_selection hp hpt hU.isBounded (fun k => f (ρ k) i) (fun k => hf (ρ k) i)
  let z : SobolevLpData m n U p := (fun a => w (.inl a), fun a i => w (.inr (a, i)))
  have hv (a : Fin m) : Tendsto (fun k => toWeakSpace ℝ _ ((x (φ k)).lpData.1 a)) atTop
      (𝓝 (toWeakSpace ℝ _ (z.1 a))) := hw (.inl a)
  have hg (a : Fin m) (i : Fin n) : Tendsto (fun k => toWeakSpace ℝ _ ((x (φ k)).lpData.2 a i))
      atTop (𝓝 (toWeakSpace ℝ _ (z.2 a i))) := hw (.inr (a, i))
  let u : SobolevPair m n U p :=
    ⟨(fun y a => z.1 a y, fun y a i => z.2 a i y), fun a => Lp.memLp (z.1 a),
      fun a i => Lp.memLp (z.2 a i), hasWeakGradientOn_of_weak_limits (fun k => x (φ k)) hv hg⟩
  refine ⟨φ, u, hφ, ?_⟩
  change WeaklyConverges (fun k => (x (φ k)).toSobolevMap) u.toSobolevMap
  refine weaklyConverges_of_forall_component (fun a => ?_) (fun a i => ?_)
  · change Tendsto (fun k => toWeakSpace ℝ _ ((x (φ k)).lpData.1 a)) atTop
      (𝓝 (toWeakSpace ℝ _ (u.lpData.1 a)))
    rw [show u.lpData.1 a = z.1 a from Lp.toLp_coeFn _ (Lp.memLp _)]
    exact hv a
  · change Tendsto (fun k => toWeakSpace ℝ _ ((x (φ k)).lpData.2 a i)) atTop
      (𝓝 (toWeakSpace ℝ _ (u.lpData.2 a i)))
    rw [show u.lpData.2 a i = z.2 a i from Lp.toLp_coeFn _ (Lp.memLp _)]
    exact hg a i

end GClosure.Registry
