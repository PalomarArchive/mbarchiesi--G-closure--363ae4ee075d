module

public import GClosure.LocalClosure.TentWaves
public import GClosure.LocalClosure.Definitions
public import Mathlib.Data.Matrix.Basis

@[expose] public section

/-!
# Midpoint convexity along a matrix entry

Pair a Lipschitz test with its negative. Where the scalar wave has slope `±1` in
one coordinate, the sum of the two test energies is independent of the sign.
Continuity on a compact box of gradients gives a common bound for dominated convergence.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 1. Test gradients are bounded and measurable -/

/-- The gradient matrix of any map is measurable. -/
theorem measurable_gradMatrix {m n : ℕ} (u : Vec n → Vec m) : Measurable (gradMatrix u) := by
  refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
  exact measurable_fderiv_apply_const ℝ (fun y => u y a) (Pi.single b 1)

/-- The same Lipschitz bound works for every entry, including at the points where
the Fréchet derivative is defined to be zero. -/
theorem abs_gradMatrix_le_of_lipschitz {m n : ℕ} {u : Vec n → Vec m} {K : ℝ≥0}
    (hK : LipschitzWith K u) (x : Vec n) (a : Fin m) (b : Fin n) :
    |gradMatrix u x a b| ≤ K := by
  have hl : LipschitzWith K (fun y => u y a) := by
    have h := (LipschitzWith.eval (α := fun _ : Fin m => ℝ) a).comp hK
    rw [one_mul] at h
    exact h
  have h1 := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hl
  have h2 := (fderiv ℝ (fun y => u y a) x).le_opNorm (Pi.single b 1)
  have h3 : ‖(Pi.single b (1 : ℝ) : Vec n)‖ = 1 := by simp [Pi.norm_single]
  rw [h3, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h2.trans h1

/-- The entries of the gradient of a test map are uniformly bounded. -/
theorem exists_abs_gradMatrix_le {m n : ℕ} (φ : ZeroBoundaryLipschitz m n) :
    ∃ K : ℝ, ∀ x a b, |gradMatrix φ.val x a b| ≤ K := by
  obtain ⟨⟨K, hK⟩, -⟩ := φ.property
  exact ⟨K, abs_gradMatrix_le_of_lipschitz hK⟩

/-- The open unit cube has finite volume. -/
theorem volume_supercellOpen_one_ne_top (n : ℕ) : volume (supercellOpen n 1) ≠ ⊤ := by
  rw [volume_supercellOpen n zero_le_one]; simp

/-! ## 2. Lift a scalar wave to one row of a test map -/

private noncomputable def rowWave {m n : ℕ} (a : Fin m) (t : ℝ) (w : Vec n → ℝ)
    (x : Vec n) : Vec m := w x • Pi.single a t

private lemma lipschitz_rowWave {m n : ℕ} (a : Fin m) (t : ℝ) {w : Vec n → ℝ}
    (hw : LipschitzWith 1 w) : LipschitzWith ‖t‖₊ (rowWave a t w) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hw.dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h
  simp only [rowWave, dist_eq_norm, ← sub_smul, norm_smul, Pi.norm_single,
    coe_nnnorm]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg t)

private lemma gradMatrix_rowWave {m n : ℕ} (a : Fin m) (i : Fin n) (t : ℝ)
    {w : Vec n → ℝ} {x : Vec n} {s : ℝ}
    (h : ∀ b : Fin n, fderiv ℝ w x (Pi.single b 1) = if b = i then s else 0) :
    gradMatrix (rowWave a t w) x = Matrix.single a i (t * s) := by
  ext c b
  have e : (fun y => rowWave a t w y c) = (Pi.single a t : Vec m) c • w := by
    funext y
    simp [rowWave, mul_comm]
  unfold gradMatrix
  rw [e, fderiv_const_smul_field, Pi.smul_apply, smul_apply, h]
  rw [Matrix.single_apply, Pi.single_apply, smul_eq_mul]
  by_cases hc : c = a
  · subst c
    by_cases hb : b = i
    · subst b
      simp
    · simp [hb, Ne.symm hb]
  · simp [hc, Ne.symm hc]

/-- Every wave in a uniformly Lipschitz family has the same energy bound. -/
private lemma test_energy_bound {m n : ℕ} {V : Mat m n → ℝ} (hc : Continuous V)
    (ξ : Mat m n) (K : ℝ≥0) :
    ∃ B : ℝ, ∀ u : Vec n → Vec m, LipschitzWith K u →
      ∀ x, ‖V (ξ + gradMatrix u x)‖ ≤ B := by
  have hbox : IsCompact (Set.pi univ fun _ : Fin m =>
      Set.pi univ fun _ : Fin n => Set.Icc (-(K : ℝ)) K) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h : Continuous (fun X : Mat m n => V (ξ + X)) :=
    hc.comp (continuous_const.add continuous_id)
  obtain ⟨B, hB⟩ := hbox.exists_bound_of_continuousOn h.continuousOn
  exact ⟨B, fun u hu x => hB (gradMatrix u x) fun a _ b _ =>
    abs_le.mp (abs_gradMatrix_le_of_lipschitz hu x a b)⟩

/-! ## 3. Paired test energies -/

/-- Midpoint convexity along any one entry, obtained by opposite tests. -/
theorem quasiconvex_midpoint {m n : ℕ} (V : Mat m n → ℝ)
    (hc : Continuous V) (hq : IsQuasiconvex V) (ξ : Mat m n) (a : Fin m) (i : Fin n) (t : ℝ) :
    2 * V ξ ≤ V (ξ + Matrix.single a i t) + V (ξ - Matrix.single a i t) := by
  obtain ⟨w, hw, hzero, hslope⟩ := exists_tent_waves i
  let Q := supercellOpen n 1
  let μ := volume.restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (volume_supercellOpen_one_ne_top n)
  let E := fun (r : ℝ) (k : ℕ) (x : Vec n) => V (ξ + gradMatrix (rowWave a r (w k)) x)
  have hmeas : ∀ r k, AEStronglyMeasurable (E r k) μ := fun r k =>
    (hc.measurable.comp ((continuous_const.add continuous_id).measurable.comp
      (measurable_gradMatrix (rowWave a r (w k))))).aestronglyMeasurable
  have hbound (r : ℝ) : ∃ B : ℝ, ∀ k x, ‖E r k x‖ ≤ B := by
    obtain ⟨B, hB⟩ := test_energy_bound hc ξ ‖r‖₊
    exact ⟨B, fun k => hB _ (lipschitz_rowWave a r (hw k))⟩
  have hint (r : ℝ) (k : ℕ) : Integrable (E r k) μ := by
    obtain ⟨B, hB⟩ := hbound r
    exact Integrable.of_bound (hmeas r k) B (ae_of_all _ (hB k))
  have hlower (r : ℝ) (k : ℕ) : V ξ ≤ ∫ x, E r k x ∂μ := by
    exact hq ξ ⟨rowWave a r (w k), ⟨_, lipschitz_rowWave a r (hw k)⟩,
      fun x hx => by simp [rowWave, hzero k x hx]⟩ (hint r k)
  let L := V (ξ + Matrix.single a i t) + V (ξ - Matrix.single a i t)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => E t k x + E (-t) k x) atTop (𝓝 L) := by
    have hneg : Matrix.single a i (-t) = -Matrix.single a i t := by
      ext c b
      simp only [Matrix.single_apply, Matrix.neg_apply]
      split <;> simp
    filter_upwards [hslope] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with k hk
    obtain ⟨s, hs, hd⟩ := hk
    dsimp only [E, L]
    rw [gradMatrix_rowWave a i t hd, gradMatrix_rowWave a i (-t) hd]
    rcases hs with rfl | rfl
    · simp [hneg, sub_eq_add_neg]
    · simp [hneg, sub_eq_add_neg, add_comm]
  obtain ⟨B, hB⟩ := hbound t
  obtain ⟨C, hC⟩ := hbound (-t)
  have hconv : Tendsto (fun k => ∫ x, E t k x + E (-t) k x ∂μ) atTop (𝓝 (∫ _ : Vec n, L ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B + C)
      (fun k => (hmeas t k).add (hmeas (-t) k)) (integrable_const _)
      (fun k => ae_of_all _ fun x =>
        (norm_add_le _ _).trans (add_le_add (hB k x) (hC k x))) hlim
  have hvol : (∫ _ : Vec n, L ∂μ) = L := by
    rw [show μ = volume.restrict (supercellOpen n 1) from rfl, setIntegral_const,
      Measure.real_def, volume_toReal_unitCube, one_smul]
  rw [hvol] at hconv
  refine ge_of_tendsto hconv (Eventually.of_forall fun k => ?_)
  rw [two_mul, integral_add (hint t k) (hint (-t) k)]
  exact add_le_add (hlower t k) (hlower (-t) k)

end GClosure.Registry
