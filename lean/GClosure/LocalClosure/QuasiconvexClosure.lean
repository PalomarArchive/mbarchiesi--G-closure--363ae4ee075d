module

public import GClosure.LocalClosure.EntrywiseGrowth
public import GClosure.LocalClosure.QuasiconvexMidpoint
public import GClosure.LocalClosure.PhaseStability

@[expose] public section

/-!
# Section 6: every density in `G_θ` is quasiconvex

Section 6 of `G_closure.tex`, the paragraph "Every density in G_θ is quasiconvex" after the
definitions (6.3) and (6.4) of `P_θ` and `G_θ`:
the densities of `P_θ` are quasiconvex (periodic
homogenization theorem), and quasiconvexity passes to pointwise limits with common growth
(dominated convergence on the unit cube, the test gradients being bounded). Hence every density
of `G_θ` is quasiconvex.

We also upgrade pointwise convergence of quasiconvex functions with common `p`-growth from a
dense set of matrices to all matrices, using the local Lipschitz estimate for quasiconvex
functions proved here (`quasiconvexLocallyLipschitz`), and give an
almost-everywhere version for `x`-dependent densities.

Main results:
* `quasiconvexLocallyLipschitz`;
* `isQuasiconvex_of_tendsto`;
* `inGrowthClass_and_isQuasiconvex_of_mem_periodicHomogenizedClass`;
* `isQuasiconvex_of_mem_periodicClosureClass`;
* `tendsto_of_tendsto_on_dense`;
* `ae_forall_tendsto_of_dense`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 1. The uniform local Lipschitz estimate -/

/-- **Former H7.** The same constant works for every continuous quasiconvex density
with the prescribed nonnegativity and upper growth bound. -/
theorem quasiconvexLocallyLipschitz (m n : ℕ) (p : ℝ≥0∞) :
    QuasiconvexLocallyLipschitz m n p :=
  quasiconvexLocallyLipschitz_of_midpoint m n p quasiconvex_midpoint

/-! ## 2. Pointwise limits of quasiconvex functions -/

/-- **Pointwise limits of quasiconvex functions with common growth are quasiconvex.** -/
theorem isQuasiconvex_of_tendsto {m n : ℕ} {p : ℝ≥0∞} {α₃ : ℝ} {V : ℕ → Mat m n → ℝ}
    {Vlim : Mat m n → ℝ}
    (hVc : ∀ k, Continuous (V k)) (hVq : ∀ k, IsQuasiconvex (V k))
    (hVb : ∀ k ξ, 0 ≤ V k ξ ∧ V k ξ ≤ α₃ * (1 + matNorm ξ ^ p.toReal))
    (_hlimc : Continuous Vlim)
    (hlim : ∀ ξ, Tendsto (fun k => V k ξ) atTop (𝓝 (Vlim ξ))) : IsQuasiconvex Vlim := by
  intro ξ φ _
  obtain ⟨K, hK⟩ := exists_abs_gradMatrix_le φ
  set G := gradMatrix φ.val with hGdef
  set R := ∑ a : Fin m, ∑ i : Fin n, (|ξ a i| + K)
  have hR : ∀ x, matNorm (ξ + G x) ≤ R := fun x =>
    frobeniusNorm_add_le_of_abs_le ξ (G x) (hK x)
  have hα : 0 ≤ α₃ := by
    have h0 := hVb 0 0
    have hc : 0 < 1 + matNorm (0 : Mat m n) ^ p.toReal :=
      add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (matNorm_nonneg _) _)
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h0.1.trans h0.2) hc
  set B := α₃ * (1 + R ^ p.toReal)
  have hbd : ∀ k x, ‖V k (ξ + G x)‖ ≤ B := by
    intro k x
    rw [Real.norm_eq_abs, abs_of_nonneg (hVb k _).1]
    refine (hVb k _).2.trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow (matNorm_nonneg _) (hR x) ENNReal.toReal_nonneg)) hα
  have hGm : Measurable G := measurable_gradMatrix _
  have hmeas : ∀ k, AEStronglyMeasurable (fun x => V k (ξ + G x))
      (volume.restrict (supercellOpen n 1)) := fun k =>
    ((hVc k).measurable.comp ((continuous_const.add continuous_id).measurable.comp hGm)).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict (supercellOpen n 1)) :=
    isFiniteMeasure_restrict.2 (volume_supercellOpen_one_ne_top n)
  have hint : ∀ k, IntegrableOn (fun x => V k (ξ + G x)) (supercellOpen n 1) volume := fun k =>
    Integrable.of_bound (hmeas k) B (ae_of_all _ (hbd k))
  have hconv : Tendsto (fun k => ∫ x in supercellOpen n 1, V k (ξ + G x)) atTop
      (𝓝 (∫ x in supercellOpen n 1, Vlim (ξ + G x))) :=
    tendsto_integral_of_dominated_convergence (fun _ => B) hmeas (integrable_const B)
      (fun k => ae_of_all _ (hbd k)) (ae_of_all _ fun x => hlim _)
  exact le_of_tendsto_of_tendsto' (hlim ξ) hconv fun k => hVq k ξ φ (hint k)

/-! ## 3. The classes `P_θ` and `G_θ` -/

/-- **Members of `P_θ` are in the growth class and quasiconvex**, by the periodic
homogenization theorem (derived separately from H1 in `PeriodicHomogenization.lean`). -/
theorem inGrowthClass_and_isQuasiconvex_of_mem_periodicHomogenizedClass {m n N : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hhom : PeriodicHomogenizationTheorem m n p α₁ α₂ α₃)
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) {θ : Fin N → ℝ}
    (hθ : IsFractionVector θ)
    {V : Mat m n → ℝ} (hV : V ∈ PeriodicHomogenizedClass p W θ) :
    InGrowthClass p α₁ α₂ α₃ V ∧ IsQuasiconvex V := by
  obtain ⟨χ, hχm, hper, -, hVeq⟩ := hV
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; have := hθ.2; simp at this
    · exact h
  have hfun : V = fun ξ => (homogenizedEnergy p (mixtureDensity W χ) ξ).toReal := funext hVeq
  have h := hhom hp hp_top (mixtureDensity W χ)
    (isPeriodicCaratheodoryDensity_mixtureDensity hW hχm hper)
    (hasPGrowth_mixtureDensity hW hN χ)
  rw [hfun]
  exact ⟨h.1, h.2.1⟩

/-- **Every density of `G_θ` is quasiconvex** (Section 6 of the paper, after (6.4)), given the periodic
homogenization theorem as a hypothesis. -/
theorem isQuasiconvex_of_mem_periodicClosureClass {m n N : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hhom : PeriodicHomogenizationTheorem m n p α₁ α₂ α₃)
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) {θ : Fin N → ℝ}
    (hθ : IsFractionVector θ)
    {V : Mat m n → ℝ} (hV : V ∈ PeriodicClosureClass p α₁ α₂ α₃ W θ) : IsQuasiconvex V := by
  obtain ⟨hVg, Vk, hVk, hconv⟩ := hV
  have hk := fun k =>
    inGrowthClass_and_isQuasiconvex_of_mem_periodicHomogenizedClass hp hp_top hhom hW hθ (hVk k)
  exact isQuasiconvex_of_tendsto (p := p) (α₃ := α₃) (fun k => (hk k).1.2.2.2.1)
    (fun k => (hk k).2)
    (fun k ξ => ⟨((hk k).1.2.2.2.2 ξ).1, ((hk k).1.2.2.2.2 ξ).2.2⟩) hVg.2.2.2.1 hconv

/-! ## 4. Upgrade of pointwise convergence from a dense set -/

/-- The Frobenius norm is continuous. -/
theorem continuous_matNorm_entries {m n : ℕ} : Continuous (matNorm : Mat m n → ℝ) := by
  unfold matNorm
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2).sqrt

/-- The Frobenius norm of the zero matrix vanishes. -/
theorem matNorm_zero_matrix {m n : ℕ} : matNorm (0 : Mat m n) = 0 := by
  simp [matNorm]

/-- **Upgrade of convergence from a dense set.** Quasiconvex functions with common `p`-growth
that converge on a dense set of matrices to a continuous limit converge everywhere, by the
local Lipschitz estimate `quasiconvexLocallyLipschitz`. -/
theorem tendsto_of_tendsto_on_dense {m n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_lt : 1 < p) {α₃ : ℝ} {V : ℕ → Mat m n → ℝ}
    {Vlim : Mat m n → ℝ}
    (hVc : ∀ k, Continuous (V k)) (hVq : ∀ k, IsQuasiconvex (V k))
    (hVb : ∀ k ξ, 0 ≤ V k ξ ∧ V k ξ ≤ α₃ * (1 + matNorm ξ ^ p.toReal))
    (hlimc : Continuous Vlim) {D : Set (Mat m n)} (hD : Dense D)
    (hlim : ∀ ξ ∈ D, Tendsto (fun k => V k ξ) atTop (𝓝 (Vlim ξ))) :
    ∀ ξ, Tendsto (fun k => V k ξ) atTop (𝓝 (Vlim ξ)) := by
  obtain ⟨C, hC0, hC⟩ := quasiconvexLocallyLipschitz m n p hp_lt hp_top.lt_top α₃
  intro ξ
  have hq : 0 ≤ p.toReal - 1 := by
    have : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simp at this
    linarith
  set q := p.toReal - 1
  set M := C * (1 + matNorm ξ ^ q + (matNorm ξ + 1) ^ q)
  have hc1 : Continuous fun η : Mat m n => matNorm (ξ - η) :=
    continuous_matNorm_entries.comp (continuous_const.sub continuous_id)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  set U : Set (Mat m n) := {η | M * matNorm (ξ - η) < ε / 3} ∩
    {η | matNorm η < matNorm ξ + 1} ∩ {η | dist (Vlim η) (Vlim ξ) < ε / 3}
  have hUo : IsOpen U :=
    ((isOpen_lt (continuous_const.mul hc1) continuous_const).inter
      (isOpen_lt continuous_matNorm_entries continuous_const)).inter
      (isOpen_lt (hlimc.dist continuous_const) continuous_const)
  have hξU : ξ ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show M * matNorm (ξ - ξ) < ε / 3
      rw [sub_self, matNorm_zero_matrix, mul_zero]; exact hε3
    · show matNorm ξ < matNorm ξ + 1
      linarith
    · show dist (Vlim ξ) (Vlim ξ) < ε / 3
      rw [dist_self]; exact hε3
  obtain ⟨η, ⟨⟨hη1, hη2⟩, hη3⟩, hηD⟩ :=
    mem_closure_iff_nhds.1 (hD ξ) U (hUo.mem_nhds hξU)
  have hη1 : M * matNorm (ξ - η) < ε / 3 := hη1
  have hη2 : matNorm η < matNorm ξ + 1 := hη2
  have hη3 : dist (Vlim η) (Vlim ξ) < ε / 3 := hη3
  have hLk : ∀ k, dist (V k ξ) (V k η) < ε / 3 := by
    intro k
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ((hC (V k) (hVc k) (hVq k) (hVb k) ξ η).trans ?_) hη1
    refine mul_le_mul_of_nonneg_right ?_ (matNorm_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ hC0
    exact add_le_add le_rfl (Real.rpow_le_rpow (matNorm_nonneg _) hη2.le hq)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlim η hηD) (ε / 3) hε3
  refine ⟨N, fun k hk => ?_⟩
  calc dist (V k ξ) (Vlim ξ)
      ≤ dist (V k ξ) (V k η) + dist (V k η) (Vlim η) + dist (Vlim η) (Vlim ξ) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact hLk k
        · exact hN k hk
    _ = ε := by ring

/-- **Almost-everywhere upgrade of convergence from a countable dense set** for `x`-dependent
densities of `𝓕(α, p, Ω)` that are quasiconvex in the matrix variable: if `V ℓ (x, ξ) → V(x, ξ)`
for every `ξ` in a countable dense set and almost every `x`, then for almost every `x` the
convergence holds for every `ξ`. -/
theorem ae_forall_tendsto_of_dense {m n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_lt : 1 < p) {α₁ α₂ α₃ : ℝ} {Ω : Set (Vec n)}
    {V : ℕ → Vec n → Mat m n → ℝ} {Vlim : Vec n → Mat m n → ℝ}
    (hV : ∀ ℓ, InGrowthClassOn p α₁ α₂ α₃ Ω (V ℓ)) (hVlim : InGrowthClassOn p α₁ α₂ α₃ Ω Vlim)
    (hVq : ∀ ℓ, ∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (V ℓ x))
    {D : Set (Mat m n)} (hDc : D.Countable) (hD : Dense D)
    (hlim : ∀ ξ ∈ D, ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun ℓ => V ℓ x ξ) atTop (𝓝 (Vlim x ξ))) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, Tendsto (fun ℓ => V ℓ x ξ) atTop (𝓝 (Vlim x ξ)) := by
  have h1 : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ ∈ D,
      Tendsto (fun ℓ => V ℓ x ξ) atTop (𝓝 (Vlim x ξ)) := (ae_ball_iff hDc).2 hlim
  have h2 : ∀ᵐ x ∂volume.restrict Ω, ∀ ℓ, InGrowthClass p α₁ α₂ α₃ (V ℓ x) :=
    ae_all_iff.2 fun ℓ => (hV ℓ).2
  have h3 : ∀ᵐ x ∂volume.restrict Ω, ∀ ℓ, IsQuasiconvex (V ℓ x) := ae_all_iff.2 hVq
  filter_upwards [h1, h2, h3, hVlim.2] with x hx1 hx2 hx3 hx4
  exact tendsto_of_tendsto_on_dense hp hp_top hp_lt (fun ℓ => (hx2 ℓ).2.2.2.1) hx3
    (fun ℓ ξ => ⟨((hx2 ℓ).2.2.2.2 ξ).1, ((hx2 ℓ).2.2.2.2 ξ).2.2⟩) hx4.2.2.2.1 hD hx1

end GClosure.Registry
