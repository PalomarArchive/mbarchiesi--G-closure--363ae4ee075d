module

public import GClosure.Foundations.JacobianContinuity
public import GClosure.Analysis.Compactness.WeakCompactnessL2
public import GClosure.Example.Density
public import GClosure.Example.WellsDistance

@[expose] public section

/-!
# Section 8: attainment of the minimum `δ_L` (Lemma 8.1, last sentence)

## What is available

* `GClosure/Foundations/PeriodicCorrector2D.lean`: the structure `SobolevPeriodicCorrector2D L`
  (two-dimensional `L`-periodic correctors with `L⁴` data on `(0,L)²` and a global weak
  gradient), `integral_gradient_eq_zero`, the Poincaré inequality
  `integral_pow_four_le_of_integral_eq_zero`, `normalizeZeroMean`, `subConst`,
  `sobolevZeroCorrector`, and the bridges `toRegistry` / `ofRegistry` with the registry type
  `PeriodicSobolevCorrector 2 2 4 L` (the gradients agree by `rfl`:
  `toRegistry_gradient`, `ofRegistry_gradient`).
* `GClosure/Foundations/JacobianContinuity.lean`: weak continuity of the determinant
  (`ae_eq_det_add_gradient_of_weak_limit`), Rellich compactness for periodic correctors
  (`exists_L2_subseq_of_sobolevPeriodicCorrector2D`), `det_sq_le_sum_entry_pow_four`,
  `entry_pow_four_le_matNorm_pow_four`.
* `GClosure/Analysis/Compactness/WeakCompactnessL2.lean`: `TendstoWeaklyL2On`,
  `exists_weakL2_subseq_of_bounded`, `le_liminf_integral_sq_mul_of_weak_limit`,
  `memLp_four_and_le_liminf_integral_pow_four_of_weak_limit`.
* `GClosure/Example/Density.lean` and `Wells.lean`: `twoPhaseDensity_apply`,
  `twoPhaseDensity_nonneg`, `exists_twoPhaseDensity_bounds` (two-sided quartic bounds for
  every `x`), `measurable_twoPhaseChi`, `continuous_twoPhaseW`, `det_twoPhaseP_ne_zero`.

## Proof route

The four statements are proved by the direct method, with the following ingredients.

* **Structure of the density.** With `s = twoPhaseChi x`, `P = twoPhaseP s`,
  `ℓ(A) = wellResidual (A * P⁻¹)` (linear in `A`, coefficients bounded and measurable in
  `x`, since `s` takes two values) and `det (A * P⁻¹) = det A / det P`:
  `twoPhaseDensity x A = |ℓ(A)|² + |ℓ(A)|⁴ + (det A / det P - 1)²`, where
  `|ℓ|² = ℓ₀² + ℓ₁²` and `|ℓ|⁴ = (ℓ₀² + ℓ₁²)²`.
* **Coercivity.** `α₁ |A|⁴ - α₂ ≤ twoPhaseDensity x A` (`exists_twoPhaseDensity_bounds`).
* **Integrability.** The energy of a corrector is integrable: this is the first theorem
  below (upper quartic bound and measurability).
* **Lower semicontinuity.** Under weak `L²` convergence of the entries, the two components
  of `ℓ(A_k)` converge weakly (bounded measurable coefficients); `∫ |ℓ|²` and
  `∫ (det A / det P - 1)²` are lower semicontinuous by
  `le_liminf_integral_sq_mul_of_weak_limit`, and `∫ |ℓ|⁴` by
  `memLp_four_and_le_liminf_integral_pow_four_of_weak_limit`.

The last theorem passes from real Bochner integrals to the `ℝ≥0∞`-valued formulation of the
statements file: `integralFunctional f U G = ∫⁻ x in U, ENNReal.ofReal (f x (G x))`, equal to
`ENNReal.ofReal` of the Bochner integral for a nonnegative integrable integrand
(`ofReal_integral_eq_lintegral_ofReal`); `twoPhaseGap L` is the infimum over slopes and
registry correctors of `(ENNReal.ofReal (L ^ 2))⁻¹ * integralFunctional …`
(`twoPhaseGap_le_integralFunctional` in `Density.lean` is one inequality).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry GClosure.Compactness

/-- The energy density of a matrix field with entries in `L⁴((0,L)²)` is integrable. -/
theorem integrableOn_twoPhaseDensity_of_memLp_four (L : ℕ) {A : Vec 2 → Mat 2 2}
    (hA : ∀ i j, MemLp (fun x => A x i j) 4 (volume.restrict (supercellOpen 2 L))) :
    IntegrableOn (fun x => twoPhaseDensity x (A x)) (supercellOpen 2 L) volume := by
  obtain ⟨_, _, _, hg⟩ := exists_hasPGrowth_twoPhaseDensity
  exact (toPeriodicDensity twoPhaseDensity isPeriodicCaratheodoryDensity_twoPhaseDensity).integrableOn_comp_of_memLp
    (p := 4) (G := A) (by norm_num) (by norm_num)
    (hg.toVariational (hf := isPeriodicCaratheodoryDensity_twoPhaseDensity)).upper
    (Measure.QuasiMeasurePreserving.id volume) (finite_volume_supercell L) hA

private lemma integrable_fourth {μ : Measure (Vec 2)} {f : Vec 2 → ℝ} (hf : MemLp f 4 μ) :
    Integrable (fun x => f x ^ 4) μ := by
  simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using
    hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)

private lemma memLp_det_of_entries {μ : Measure (Vec 2)} {A : Vec 2 → Mat 2 2}
    (hA : ∀ i j, MemLp (fun x => A x i j) 4 μ) :
    MemLp (fun x => (A x).det) 2 μ := by
  simp_rw [Matrix.det_fin_two]
  exact (memLp_two_mul_of_memLp_four (hA 0 0) (hA 1 1)).sub
    (memLp_two_mul_of_memLp_four (hA 0 1) (hA 1 0))

private lemma entry_fourth_bound (L : ℕ) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ A : Vec 2 → Mat 2 2,
      (∀ i j, MemLp (fun x => A x i j) 4 (volume.restrict (supercellOpen 2 L))) →
      (∫ x in supercellOpen 2 L, twoPhaseDensity x (A x)) ≤ M →
      ∀ i j, ∫ x in supercellOpen 2 L, A x i j ^ 4 ≤ B := by
  let Q := supercellOpen 2 (L : ℝ)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  obtain ⟨α, β, _, hα, _, _, hbound⟩ := exists_twoPhaseDensity_bounds
  refine ⟨max 1 ((M + volume.real Q * β) / α), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun A hA hM i j => le_trans ?_ (le_max_right _ _)⟩
  have hmono : (∫ x in Q, (α * A x i j ^ 4 - β)) ≤
      ∫ x in Q, twoPhaseDensity x (A x) := by
    refine integral_mono (((integrable_fourth (hA i j)).const_mul α).sub (integrable_const β))
      (integrableOn_twoPhaseDensity_of_memLp_four L hA) fun x => ?_
    have h := mul_le_mul_of_nonneg_left (entry_pow_four_le_matNorm_pow_four (A x) i j) hα.le
    change α * A x i j ^ 4 - β ≤ twoPhaseDensity x (A x)
    linarith only [h, (hbound x (A x)).1]
  rw [integral_sub ((integrable_fourth (hA i j)).const_mul α) (integrable_const β),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
  rw [le_div_iff₀' hα]
  linarith

private lemma memLp_four_of_weak_limit {μ : Measure (Vec 2)} [IsFiniteMeasure μ]
    {f : ℕ → Vec 2 → ℝ} {g : Vec 2 → ℝ} {B : ℝ}
    (hf : ∀ k, MemLp (f k) 4 μ) (hg : MemLp g 2 μ) (hw : TendstoWeaklyL2On μ f g)
    (hb : ∀ k, ∫ x, f k x ^ 4 ∂μ ≤ B) : MemLp g 4 μ := by
  have heq (t : ℝ) : 1 * vecNorm (fun _ : Fin 2 => t) ^ 4 = 4 * t ^ 4 := by
    rw [vecNorm_pow_four_two]
    ring
  have hbound : ∀ k, ∫ x, 1 * vecNorm (fun _ : Fin 2 => f k x) ^ 4 ∂μ ≤ 4 * B := by
    intro k
    simp_rw [heq, integral_const_mul]
    linarith [hb k]
  exact (memLp_four_and_le_liminf_integral_pow_four_of_weak_limit
    (r := fun k x _ => f k x) (rLim := fun x _ => g x)
    (fun k _ => hf k) (fun _ => hg) (fun _ => hw)
    (b := fun _ => 1) measurable_const (C := 1) (fun _ => le_rfl) (fun _ => le_rfl)
    hbound).1 0

-- Track the integrability of each scalar field alongside its weak convergence.
private def WeakField (μ : Measure (Vec 2)) (p : ℝ≥0∞)
    (f : ℕ → Vec 2 → ℝ) (u : Vec 2 → ℝ) : Prop :=
  (∀ k, MemLp (f k) p μ) ∧ MemLp u p μ ∧ TendstoWeaklyL2On μ f u

section WeakFields

variable {μ : Measure (Vec 2)} {p : ℝ≥0∞} {f g : ℕ → Vec 2 → ℝ} {u v : Vec 2 → ℝ}

private lemma WeakField.mul_phase (hf : WeakField μ p f u) (c : Fin 2 → ℝ) :
    WeakField μ p (fun k x => f k x * c (twoPhaseChi x)) (fun x => u x * c (twoPhaseChi x)) := by
  have hm : AEStronglyMeasurable (fun x => c (twoPhaseChi x)) μ :=
    ((measurable_of_finite c).comp measurable_twoPhaseChi).aestronglyMeasurable
  have hb : ∀ s, ‖c s‖ ≤ max ‖c 0‖ ‖c 1‖ := by
    intro s
    fin_cases s
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hb' := fun x => hb (twoPhaseChi x)
  refine ⟨fun k => memLp_mul_bdd (hf.1 k) hm hb', memLp_mul_bdd hf.2.1 hm hb', ?_⟩
  have h := hf.2.2.mul_bdd hm hb'
  simp_rw [show ∀ k x, f k x * c (twoPhaseChi x) = c (twoPhaseChi x) * f k x from
    fun k x => mul_comm _ _, show ∀ x, u x * c (twoPhaseChi x) = c (twoPhaseChi x) * u x from
    fun x => mul_comm _ _]
  exact h

variable [IsFiniteMeasure μ]

private lemma WeakField.add (hf : WeakField μ p f u) (hg : WeakField μ p g v) (hp : 2 ≤ p) :
    WeakField μ p (fun k x => f k x + g k x) (fun x => u x + v x) :=
  ⟨fun k => (hf.1 k).add (hg.1 k), hf.2.1.add hg.2.1,
    TendstoWeaklyL2On.add (fun k => (hf.1 k).mono_exponent hp)
      (fun k => (hg.1 k).mono_exponent hp) (hf.2.1.mono_exponent hp)
      (hg.2.1.mono_exponent hp) hf.2.2 hg.2.2⟩

private lemma WeakField.sub (hf : WeakField μ p f u) (hg : WeakField μ p g v) (hp : 2 ≤ p) :
    WeakField μ p (fun k x => f k x - g k x) (fun x => u x - v x) :=
  ⟨fun k => (hf.1 k).sub (hg.1 k), hf.2.1.sub hg.2.1,
    TendstoWeaklyL2On.sub (fun k => (hf.1 k).mono_exponent hp)
      (fun k => (hg.1 k).mono_exponent hp) (hf.2.1.mono_exponent hp)
      (hg.2.1.mono_exponent hp) hf.2.2 hg.2.2⟩

-- A nonnegative term with lower semicontinuous integral on bounded sequences.
private def EnergyLimit (μ : Measure (Vec 2)) (f : ℕ → Vec 2 → ℝ) (u : Vec 2 → ℝ) : Prop :=
  (∀ k, Integrable (f k) μ) ∧ Integrable u μ ∧ (∀ k x, 0 ≤ f k x) ∧
    ∀ M : ℝ, (∀ k, ∫ x, f k x ∂μ ≤ M) →
      (∫ x, u x ∂μ) ≤ Filter.liminf (fun k => ∫ x, f k x ∂μ) atTop

omit [IsFiniteMeasure μ] in
private lemma EnergyLimit.add (hf : EnergyLimit μ f u) (hg : EnergyLimit μ g v) :
    EnergyLimit μ (fun k x => f k x + g k x) (fun x => u x + v x) := by
  refine ⟨fun k => (hf.1 k).add (hg.1 k), hf.2.1.add hg.2.1,
    fun k x => add_nonneg (hf.2.2.1 k x) (hg.2.2.1 k x), fun M hb => ?_⟩
  let F := fun k => ∫ x, f k x ∂μ
  let G := fun k => ∫ x, g k x ∂μ
  have hF : ∀ k, 0 ≤ F k := fun k => integral_nonneg (hf.2.2.1 k)
  have hG : ∀ k, 0 ≤ G k := fun k => integral_nonneg (hg.2.2.1 k)
  have heq : ∀ k, (∫ x, (f k x + g k x) ∂μ) = F k + G k :=
    fun k => integral_add (hf.1 k) (hg.1 k)
  simp_rw [heq] at hb ⊢
  have hFM : ∀ k, F k ≤ M := fun k => by linarith only [hb k, hG k]
  have hGM : ∀ k, G k ≤ M := fun k => by linarith only [hb k, hF k]
  rw [integral_add hf.2.1 hg.2.1]
  refine (add_le_add (hf.2.2.2 M hFM) (hg.2.2.2 M hGM)).trans ?_
  exact le_liminf_add (u := F) (v := G) (f := atTop)
    (isBoundedUnder_of ⟨0, hF⟩) (isBoundedUnder_of ⟨M, hFM⟩)
    (isBoundedUnder_of ⟨0, hG⟩) (isCoboundedUnder_ge_of_le atTop (x := M) hGM)

private lemma WeakField.square (hf : WeakField μ p f u) (hp : 2 ≤ p) :
    EnergyLimit μ (fun k x => f k x ^ 2) (fun x => u x ^ 2) := by
  have h2 := fun k => (hf.1 k).mono_exponent hp
  have hu := hf.2.1.mono_exponent hp
  refine ⟨fun k => (h2 k).integrable_sq, hu.integrable_sq, fun _ _ => sq_nonneg _,
    fun M hb => ?_⟩
  simpa only [one_mul] using le_liminf_integral_sq_mul_of_weak_limit h2 hu hf.2.2
    (b := fun _ => 1) measurable_const (C := 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (M := M) (by simpa only [one_mul] using hb)

omit [IsFiniteMeasure μ] in
private lemma integrable_vecNorm_fourth {r : Vec 2 → Vec 2}
    (hr : ∀ i, MemLp (fun x => r x i) 4 μ) : Integrable (fun x => vecNorm (r x) ^ 4) μ := by
  have hi (i : Fin 2) : MemLp (fun x => r x i ^ 2) 2 μ := by
    simpa only [sq] using memLp_two_mul_of_memLp_four (hr i) (hr i)
  simp_rw [vecNorm_pow_four_two]
  exact ((hi 0).add (hi 1)).integrable_sq

private lemma residual_fourth_limit {r : ℕ → Vec 2 → Vec 2} {rLim : Vec 2 → Vec 2}
    (hr : ∀ i, WeakField μ 4 (fun k x => r k x i) (fun x => rLim x i)) :
    EnergyLimit μ (fun k x => vecNorm (r k x) ^ 4) (fun x => vecNorm (rLim x) ^ 4) := by
  have hrk : ∀ k i, MemLp (fun x => r k x i) 4 μ := fun k i => (hr i).1 k
  have hl : ∀ i, MemLp (fun x => rLim x i) 4 μ := fun i => (hr i).2.1
  refine ⟨fun k => integrable_vecNorm_fourth (r := r k) (hrk k),
    integrable_vecNorm_fourth (r := rLim) hl, fun _ _ => by positivity, fun M hb => ?_⟩
  simpa only [one_mul] using (memLp_four_and_le_liminf_integral_pow_four_of_weak_limit
    (r := r) (rLim := rLim) hrk (fun i => (hl i).mono_exponent (by norm_num))
    (fun i => (hr i).2.2) (b := fun _ => 1) measurable_const (C := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (M := M) (by simpa only [one_mul] using hb)).2

private lemma transformed_density_limit {A : ℕ → Vec 2 → Mat 2 2} {ALim : Vec 2 → Mat 2 2}
    (hA : ∀ i j, WeakField μ 4 (fun k x => A k x i j) (fun x => ALim x i j))
    (hdet : TendstoWeaklyL2On μ (fun k x => (A k x).det) (fun x => (ALim x).det)) :
    EnergyLimit μ (fun k x => twoPhaseDensity x (A k x)) (fun x => twoPhaseDensity x (ALim x)) := by
  let Q : Fin 2 → Mat 2 2 := fun s => (twoPhaseP s)⁻¹
  let T (B : Vec 2 → Mat 2 2) (x : Vec 2) := B x * Q (twoPhaseChi x)
  have hT : ∀ i j, WeakField μ 4 (fun k x => T (A k) x i j) (fun x => T ALim x i j) := by
    intro i j
    simp only [T, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hA i 0).mul_phase (fun s => Q s 0 j)).add
      ((hA i 1).mul_phase (fun s => Q s 1 j)) (by norm_num)
  let r (B : Vec 2 → Mat 2 2) (x : Vec 2) := wellResidual (T B x)
  have hr : ∀ i, WeakField μ 4 (fun k x => r (A k) x i) (fun x => r ALim x i) := by
    have e₀ (B : Mat 2 2) : wellResidual B 0 = B 0 1 + B 1 0 := by
      simp [wellResidual, matCol, matVecMul, Fin.sum_univ_two]
    have e₁ (B : Mat 2 2) : wellResidual B 1 = B 1 1 - B 0 0 := by
      simp [wellResidual, matCol, matVecMul, Fin.sum_univ_two]
    intro i
    fin_cases i
    · simp only [r, Fin.zero_eta, e₀]
      exact (hT 0 1).add (hT 1 0) (by norm_num)
    · simp only [r, Fin.mk_one, e₁]
      exact (hT 1 1).sub (hT 0 0) (by norm_num)
  have hd : WeakField μ 2 (fun k x => (A k x).det) (fun x => (ALim x).det) :=
    ⟨fun k => memLp_det_of_entries (A := A k) (fun i j => (hA i j).1 k),
      memLp_det_of_entries (A := ALim) (fun i j => (hA i j).2.1), hdet⟩
  have hone : WeakField μ 2 (fun _ _ => 1) (fun _ => 1) :=
    ⟨fun _ => memLp_const _, memLp_const _, tendstoWeaklyL2On_const μ _⟩
  have hdiff : WeakField μ 2 (fun k x => (T (A k) x).det - 1)
      (fun x => (T ALim x).det - 1) := by
    simp only [T, Matrix.det_mul]
    exact (hd.mul_phase (fun s => (Q s).det)).sub hone le_rfl
  have hs := ((hr 0).square (by norm_num)).add ((hr 1).square (by norm_num))
  have hq := residual_fourth_limit (r := fun k => r (A k)) (rLim := r ALim) hr
  change EnergyLimit μ
    (fun k x => vecNorm (r (A k) x) ^ 2 + vecNorm (r (A k) x) ^ 4 + ((T (A k) x).det - 1) ^ 2)
    (fun x => vecNorm (r ALim x) ^ 2 + vecNorm (r ALim x) ^ 4 + ((T ALim x).det - 1) ^ 2)
  simp_rw [vecNorm_sq_two]
  exact (hs.add hq).add (hdiff.square le_rfl)

end WeakFields

/-- **E5. Lower semicontinuity.** If the entries of `A k` converge weakly in `L²((0,L)²)` to
those of `ALim`, the determinants converge weakly in `L²` to the determinant of `ALim`, and
the energies are bounded, then the entries of `ALim` are in `L⁴` and
`∫ f(x, ALim) ≤ liminf ∫ f(x, A k)`. -/
theorem memLp_four_and_le_liminf_twoPhaseDensity_of_weak_limit (L : ℕ)
    {A : ℕ → Vec 2 → Mat 2 2} {ALim : Vec 2 → Mat 2 2}
    (hA_lp4 : ∀ k i j, MemLp (fun x => A k x i j) 4 (volume.restrict (supercellOpen 2 L)))
    (hALim_lp2 : ∀ i j, MemLp (fun x => ALim x i j) 2 (volume.restrict (supercellOpen 2 L)))
    (hwA : ∀ i j, TendstoWeaklyL2On (volume.restrict (supercellOpen 2 L))
      (fun k x => A k x i j) (fun x => ALim x i j))
    (hwDet : TendstoWeaklyL2On (volume.restrict (supercellOpen 2 L))
      (fun k x => (A k x).det) (fun x => (ALim x).det))
    {M : ℝ} (hM : ∀ k, ∫ x in supercellOpen 2 L, twoPhaseDensity x (A k x) ≤ M) :
    (∀ i j, MemLp (fun x => ALim x i j) 4 (volume.restrict (supercellOpen 2 L))) ∧
      (∫ x in supercellOpen 2 L, twoPhaseDensity x (ALim x)) ≤
        Filter.liminf (fun k => ∫ x in supercellOpen 2 L, twoPhaseDensity x (A k x)) atTop := by
  let μ := volume.restrict (supercellOpen 2 L)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  obtain ⟨B, _, hbound⟩ := entry_fourth_bound L M
  have hlim : ∀ i j, MemLp (fun x => ALim x i j) 4 μ := by
    intro i j
    exact memLp_four_of_weak_limit (f := fun k x => A k x i j) (B := B)
      (fun k => hA_lp4 k i j) (hALim_lp2 i j) (hwA i j)
      (fun k => hbound (A k) (hA_lp4 k) (hM k) i j)
  have h := transformed_density_limit (μ := μ) (A := A) (ALim := ALim)
    (fun i j => ⟨fun k => hA_lp4 k i j, hlim i j, hwA i j⟩) hwDet
  exact ⟨hlim, h.2.2.2 M hM⟩

private lemma slope_bound {L : ℕ} (hL : 1 ≤ L) (ξ : Mat 2 2)
    (φ : SobolevPeriodicCorrector2D L) {M_A4 : ℝ}
    (hA4_le : ∀ a b, ∫ x in supercellOpen 2 L, (ξ a b + φ.gradient x a b) ^ 4 ≤ M_A4) :
    ∀ a b, |ξ a b| ≤ M_A4 + 2 * (L : ℝ) ^ 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL2_one : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  let Q : Set (Vec 2) := supercellOpen 2 L
  let μ : Measure (Vec 2) := volume.restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  have hvolQ : volume.real Q = (L : ℝ) ^ 2 := by
    rw [Measure.real, volume_toReal_supercellOpen 2 hLpos.le]
  have hA_lp4 : ∀ a b, MemLp (fun x => ξ a b + φ.gradient x a b) 4 μ :=
    fun a b => (memLp_const (ξ a b)).add (φ.gradient_memLp a b)
  intro a b
  let c : ℝ := ξ a b
  have hint_A : (∫ x in Q, (c + φ.gradient x a b)) = (L : ℝ) ^ 2 * c := by
    rw [integral_add (integrable_const _) ((φ.gradient_memLp a b).integrable (by norm_num)),
      setIntegral_const, hvolQ, smul_eq_mul, φ.integral_gradient_eq_zero a b, add_zero]
  have habs_int : (L : ℝ) ^ 2 * |c| = |∫ x in Q, (c + φ.gradient x a b)| := by
    have h1 : |∫ x in Q, (c + φ.gradient x a b)| = |(L : ℝ) ^ 2 * c| := congrArg abs hint_A
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ) ^ 2)]
  have hle_int : |∫ x in Q, (c + φ.gradient x a b)| ≤
      ∫ x in Q, |c + φ.gradient x a b| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => c + φ.gradient x a b)
  have hle_pow4 : (∫ x in Q, |c + φ.gradient x a b|) ≤
      (∫ x in Q, (c + φ.gradient x a b) ^ 4) + 2 * (L : ℝ) ^ 2 := by
    have hmono : (∫ x in Q, |c + φ.gradient x a b|) ≤
        ∫ x in Q, ((c + φ.gradient x a b) ^ 4 + 2) :=
      integral_mono ((hA_lp4 a b).integrable (by norm_num)).norm
        ((integrable_fourth (hA_lp4 a b)).add (integrable_const 2))
        (fun x => abs_le_pow_four_add_two _)
    rw [integral_add (integrable_fourth (hA_lp4 a b)) (integrable_const 2),
      setIntegral_const, hvolQ, smul_eq_mul] at hmono
    linarith
  have hL2_xi : (L : ℝ) ^ 2 * |c| ≤ M_A4 + 2 * (L : ℝ) ^ 2 := by
    linarith [habs_int, hle_int, hle_pow4, hA4_le a b]
  nlinarith [abs_nonneg c]

private lemma gradient_fourth_bound {L : ℕ} (ξ : Mat 2 2)
    (φ : SobolevPeriodicCorrector2D L) {M_A4 M_xi : ℝ}
    (hA4_le : ∀ a b, ∫ x in supercellOpen 2 L, (ξ a b + φ.gradient x a b) ^ 4 ≤ M_A4)
    (hxi_le : ∀ a b, |ξ a b| ≤ M_xi) :
    ∀ a b, ∫ x in supercellOpen 2 L, φ.gradient x a b ^ 4 ≤
      8 * M_A4 + 8 * (L : ℝ) ^ 2 * M_xi ^ 4 := by
  let Q : Set (Vec 2) := supercellOpen 2 L
  let μ : Measure (Vec 2) := volume.restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  have hvolQ : volume.real Q = (L : ℝ) ^ 2 := by
    rw [Measure.real, volume_toReal_supercellOpen 2 (Nat.cast_nonneg L)]
  have hA_lp4 : ∀ a b, MemLp (fun x => ξ a b + φ.gradient x a b) 4 μ :=
    fun a b => (memLp_const (ξ a b)).add (φ.gradient_memLp a b)
  intro a b
  have hpt : ∀ x, (φ.gradient x a b) ^ 4 ≤
      8 * (ξ a b + φ.gradient x a b) ^ 4 + 8 * M_xi ^ 4 := by
    intro x
    have hdecomp : φ.gradient x a b = (ξ a b + φ.gradient x a b) + (-ξ a b) := by ring
    have h1 := add_pow_four_le_eight (ξ a b + φ.gradient x a b) (-ξ a b)
    rw [← hdecomp] at h1
    have hxi4 : (-ξ a b) ^ 4 ≤ M_xi ^ 4 := by
      have h2 : |-ξ a b| ≤ M_xi := by rw [abs_neg]; exact hxi_le a b
      have h3 := pow_le_pow_left₀ (abs_nonneg (-ξ a b)) h2 4
      rwa [Even.pow_abs (by decide : Even 4)] at h3
    linarith
  have hint1 : Integrable (fun x => 8 * (ξ a b + φ.gradient x a b) ^ 4) μ :=
    (integrable_fourth (hA_lp4 a b)).const_mul 8
  have hint2 : Integrable (fun _ : Vec 2 => 8 * M_xi ^ 4) μ := integrable_const _
  have hmono : (∫ x in Q, (φ.gradient x a b) ^ 4) ≤
      ∫ x in Q, (8 * (ξ a b + φ.gradient x a b) ^ 4 + 8 * M_xi ^ 4) :=
    integral_mono (integrable_fourth (φ.gradient_memLp a b)) (hint1.add hint2) hpt
  rw [integral_add hint1 hint2, integral_const_mul, setIntegral_const, hvolQ, smul_eq_mul] at hmono
  linarith [hA4_le a b]

private lemma det_integral_bound {μ : Measure (Vec 2)} {A : Vec 2 → Mat 2 2} {B : ℝ}
    (hA : ∀ i j, MemLp (fun x => A x i j) 4 μ)
    (hb : ∀ i j, ∫ x, A x i j ^ 4 ∂μ ≤ B) :
    ∫ x, (A x).det ^ 2 ∂μ ≤ 4 * B := by
  have hi := fun i j => integrable_fourth (hA i j)
  have hmono : (∫ x, (A x).det ^ 2 ∂μ) ≤
      ∫ x, (A x 0 0 ^ 4 + A x 1 1 ^ 4 + A x 0 1 ^ 4 + A x 1 0 ^ 4) ∂μ :=
    integral_mono (memLp_det_of_entries hA).integrable_sq
      ((((hi 0 0).add (hi 1 1)).add (hi 0 1)).add (hi 1 0))
      (fun x => det_sq_le_sum_entry_pow_four (A x))
  have hdiag : Integrable (fun x => A x 0 0 ^ 4 + A x 1 1 ^ 4) μ :=
    (hi 0 0).add (hi 1 1)
  have hthree : Integrable (fun x => A x 0 0 ^ 4 + A x 1 1 ^ 4 + A x 0 1 ^ 4) μ :=
    hdiag.add (hi 0 1)
  rw [integral_add hthree (hi 1 0), integral_add hdiag (hi 0 1),
    integral_add (hi 0 0) (hi 1 1)] at hmono
  linarith [hb 0 0, hb 1 1, hb 0 1, hb 1 0]

/-- **E1, E2. Uniform bounds.** For `L ≥ 1` and an energy level `E_max` there is `B` bounding
the slope, the corrector and its gradient (in `L²` and `L⁴` of `(0,L)²`) and the determinant
(in `L²`), for every slope `ξ` and every mean-zero corrector `φ` with
`∫_{(0,L)²} f(x, ξ + Dφ) ≤ E_max`. -/
theorem uniform_bounds_of_energy_le {L : ℕ} (hL : 1 ≤ L) (E_max : ℝ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (ξ : Mat 2 2) (φ : SobolevPeriodicCorrector2D L),
        (∀ a, ∫ x in supercellOpen 2 L, φ.toFun x a = 0) →
        (∫ x in supercellOpen 2 L, twoPhaseDensity x (ξ + φ.gradient x)) ≤ E_max →
        (∀ a b, |ξ a b| ≤ B) ∧
        (∀ a b, ∫ x in supercellOpen 2 L, (ξ a b + φ.gradient x a b) ^ 2 ≤ B) ∧
        (∀ a b, ∫ x in supercellOpen 2 L, (φ.gradient x a b) ^ 2 ≤ B) ∧
        (∀ a, ∫ x in supercellOpen 2 L, (φ.toFun x a) ^ 2 ≤ B) ∧
        (∀ a b, ∫ x in supercellOpen 2 L, (φ.gradient x a b) ^ 4 ≤ B) ∧
        (∀ a, ∫ x in supercellOpen 2 L, (φ.toFun x a) ^ 4 ≤ B) ∧
        (∫ x in supercellOpen 2 L, (ξ + φ.gradient x).det ^ 2 ≤ B) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL2_one : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  let Q : Set (Vec 2) := supercellOpen 2 L
  let μ : Measure (Vec 2) := volume.restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  have hvolQ : volume.real Q = (L : ℝ) ^ 2 := by
    rw [Measure.real, volume_toReal_supercellOpen 2 hLpos.le]
  obtain ⟨M_A4, hM_A4_pos, hentry⟩ := entry_fourth_bound L E_max
  let M_xi : ℝ := M_A4 + 2 * (L : ℝ) ^ 2
  let M_grad4 : ℝ := 8 * M_A4 + 8 * (L : ℝ) ^ 2 * M_xi ^ 4
  let M_u4 : ℝ := 72 + 8192 * (L : ℝ) ^ 4 + 4096 * (L : ℝ) ^ 4 * (2 * M_grad4)
  let B : ℝ := 4 * M_A4 + M_xi + M_grad4 + M_u4 + (L : ℝ) ^ 2
  have hBpos : 0 < B := by dsimp [B, M_xi, M_grad4, M_u4]; positivity
  refine ⟨B, hBpos, ?_⟩
  intro ξ φ hmean hE
  have hA_lp4 : ∀ a b, MemLp (fun x => ξ a b + φ.gradient x a b) 4 μ :=
    fun a b => (memLp_const (ξ a b)).add (φ.gradient_memLp a b)
  have hA4_le : ∀ a b, ∫ x in Q, (ξ a b + φ.gradient x a b) ^ 4 ≤ M_A4 :=
    hentry (fun x => ξ + φ.gradient x) hA_lp4 hE
  have hxi_le : ∀ a b, |ξ a b| ≤ M_xi := slope_bound hL ξ φ hA4_le
  have hgrad4_le : ∀ a b, ∫ x in Q, (φ.gradient x a b) ^ 4 ≤ M_grad4 :=
    gradient_fourth_bound ξ φ hA4_le hxi_le
  have hu4_le : ∀ a, ∫ x in Q, (φ.toFun x a) ^ 4 ≤ M_u4 := by
    intro a
    have hpoinc := φ.integral_pow_four_le_of_integral_eq_zero hL a (hmean a)
    rw [integral_add (integrable_fourth (φ.gradient_memLp a 0)) (integrable_fourth (φ.gradient_memLp a 1))] at hpoinc
    have h0 := hgrad4_le a 0
    have h1 := hgrad4_le a 1
    have hL4_nn : 0 ≤ (L : ℝ) ^ 4 := by positivity
    dsimp [M_u4]
    nlinarith only [hpoinc, h0, h1, hL4_nn]
  have hsq_bound_of_pow4 : ∀ {f : Vec 2 → ℝ}, MemLp f 4 μ →
      (∫ x in Q, (f x) ^ 2) ≤ (∫ x in Q, (f x) ^ 4) + (L : ℝ) ^ 2 := by
    intro f hf
    have hf2 : MemLp f 2 μ := hf.mono_exponent (by norm_num)
    have hmono : (∫ x in Q, (f x) ^ 2) ≤ ∫ x in Q, ((f x) ^ 4 + 1) :=
      integral_mono hf2.integrable_sq ((integrable_fourth hf).add (integrable_const 1))
        (fun x => sq_le_pow_four_add_one (f x))
    rw [integral_add (integrable_fourth hf) (integrable_const 1),
      setIntegral_const, hvolQ, smul_eq_mul, mul_one] at hmono
    exact hmono
  have hdet_sq_le : ∫ x in Q, (ξ + φ.gradient x).det ^ 2 ≤ 4 * M_A4 :=
    det_integral_bound (A := fun x => ξ + φ.gradient x) hA_lp4 hA4_le
  have hM_xi_nn : 0 ≤ M_xi := by dsimp [M_xi]; positivity
  have hM_grad4_nn : 0 ≤ M_grad4 := by dsimp [M_grad4]; positivity
  have hM_u4_nn : 0 ≤ M_u4 := by dsimp [M_u4]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    dsimp [B]
    linarith only [hxi_le a b, hM_A4_pos.le, hM_grad4_nn, hM_u4_nn, hL2_one]
  · intro a b
    have h2 := hsq_bound_of_pow4 (hA_lp4 a b)
    dsimp [B]
    linarith only [h2, hA4_le a b, hM_A4_pos.le, hM_xi_nn, hM_grad4_nn, hM_u4_nn]
  · intro a b
    have h2 := hsq_bound_of_pow4 (φ.gradient_memLp a b)
    dsimp [B]
    linarith only [h2, hgrad4_le a b, hM_A4_pos.le, hM_xi_nn, hM_u4_nn]
  · intro a
    have h2 := hsq_bound_of_pow4 (φ.memLp a)
    dsimp [B]
    linarith only [h2, hu4_le a, hM_A4_pos.le, hM_xi_nn, hM_grad4_nn]
  · intro a b
    dsimp [B]
    linarith only [hgrad4_le a b, hM_A4_pos.le, hM_xi_nn, hM_u4_nn, hL2_one]
  · intro a
    dsimp [B]
    linarith only [hu4_le a, hM_A4_pos.le, hM_xi_nn, hM_grad4_nn, hL2_one]
  · dsimp [B]
    linarith only [hdet_sq_le, hM_xi_nn, hM_grad4_nn, hM_u4_nn, hL2_one]

-- Normalize an approximating sequence without changing any of its gradients.
private lemma minimizing_sequence {L : ℕ} (hL : 1 ≤ L) :
    ∃ (m : ℝ) (ξ : ℕ → Mat 2 2) (φ : ℕ → SobolevPeriodicCorrector2D L),
      (∀ η (ψ : SobolevPeriodicCorrector2D L),
        m ≤ ∫ x in supercellOpen 2 L, twoPhaseDensity x (η + ψ.gradient x)) ∧
      (∀ k a, ∫ x in supercellOpen 2 L, (φ k).toFun x a = 0) ∧
      (∀ k, ∫ x in supercellOpen 2 L, twoPhaseDensity x (ξ k + (φ k).gradient x) ≤ m + 1) ∧
      Tendsto (fun k => ∫ x in supercellOpen 2 L, twoPhaseDensity x (ξ k + (φ k).gradient x))
        atTop (𝓝 m) := by
  let Q : Set (Vec 2) := supercellOpen 2 L
  let E : Mat 2 2 × SobolevPeriodicCorrector2D L → ℝ :=
    fun p => ∫ x in Q, twoPhaseDensity x (p.1 + p.2.gradient x)
  have hE_nn : ∀ p, 0 ≤ E p :=
    fun p => integral_nonneg fun x => twoPhaseDensity_nonneg x (p.1 + p.2.gradient x)
  have hE_bdd : BddBelow (Set.range E) := ⟨0, by rintro _ ⟨p, rfl⟩; exact hE_nn p⟩
  have hE_nonempty : (Set.range E).Nonempty := ⟨E (0, sobolevZeroCorrector L), ⟨(0, sobolevZeroCorrector L), rfl⟩⟩
  let m : ℝ := sInf (Set.range E)
  have hm_le : ∀ (ξ : Mat 2 2) (φ : SobolevPeriodicCorrector2D L), m ≤ E (ξ, φ) :=
    fun ξ φ => csInf_le hE_bdd ⟨(ξ, φ), rfl⟩
  -- Construct a zero-mean minimizing sequence `(ξ k, φ k)` with `E (ξ k, φ k) ≤ m + 1 / (k + 1)`
  have hex_seq : ∀ k : ℕ, ∃ p : Mat 2 2 × SobolevPeriodicCorrector2D L,
      (∀ a, ∫ x in Q, p.2.toFun x a = 0) ∧ E p ≤ m + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : m < m + 1 / ((k : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨⟨ξ_k, φ_k⟩, rfl⟩, hk⟩ := exists_lt_of_csInf_lt hE_nonempty hlt
    refine ⟨(ξ_k, φ_k.normalizeZeroMean), ?_, ?_⟩
    · exact fun a => φ_k.integral_normalizeZeroMean_eq_zero hL a
    · exact hk.le
  choose p hp_mean hp_energy using hex_seq
  let ξ : ℕ → Mat 2 2 := fun k => (p k).1
  let φ : ℕ → SobolevPeriodicCorrector2D L := fun k => (p k).2
  have hE_le_m1 : ∀ k : ℕ, E (ξ k, φ k) ≤ m + 1 := by
    intro k
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    linarith [hp_energy k]
  have hlim : Tendsto (fun k : ℕ => m + 1 / ((k : ℝ) + 1)) atTop (𝓝 m) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨m, ξ, φ, hm_le, hp_mean, hE_le_m1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => hm_le (ξ k) (φ k)) hp_energy⟩

-- Periodize the limits on the cell and recover the global weak gradient.
private lemma corrector_of_limits {L : ℕ} (hL : 1 ≤ L) (φ : ℕ → SobolevPeriodicCorrector2D L)
    {B : ℝ} (hu4 : ∀ k a, ∫ x in supercellOpen 2 L, (φ k).toFun x a ^ 4 ≤ B)
    (hD4 : ∀ k a b, ∫ x in supercellOpen 2 L, (φ k).gradient x a b ^ 4 ≤ B)
    (u : Vec 2 → Vec 2) (D : Vec 2 → Mat 2 2)
    (hu2 : ∀ a, MemLp (fun x => u x a) 2 (volume.restrict (supercellOpen 2 L)))
    (hD2 : ∀ a b, MemLp (fun x => D x a b) 2 (volume.restrict (supercellOpen 2 L)))
    (hu : ∀ a, Tendsto (fun k => ∫ x in supercellOpen 2 L, ((φ k).toFun x a - u x a) ^ 2)
      atTop (𝓝 0))
    (hD : ∀ a b, TendstoWeaklyL2On (volume.restrict (supercellOpen 2 L))
      (fun k x => (φ k).gradient x a b) (fun x => D x a b)) :
    ∃ ψ : SobolevPeriodicCorrector2D L,
      Tendsto (fun k => ∫ x in supercellOpen 2 L, ((φ k).toFun x 0 - ψ.toFun x 0) ^ 2)
        atTop (𝓝 0) ∧
      ∀ a b, TendstoWeaklyL2On (volume.restrict (supercellOpen 2 L))
        (fun k x => (φ k).gradient x a b) (fun x => ψ.gradient x a b) := by
  let Q : Set (Vec 2) := supercellOpen 2 L
  let μ : Measure (Vec 2) := volume.restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  let u_per : Vec 2 → Vec 2 := periodizeSupercell L u
  let D_per : Vec 2 → Mat 2 2 := periodizeSupercell L D
  have hu_per_isPer : IsPeriodicOnSupercell L u_per := isPeriodicOnSupercell_periodizeSupercell hL u
  have hD_per_isPer : IsPeriodicOnSupercell L D_per := isPeriodicOnSupercell_periodizeSupercell hL D
  have hu_per_eq_on_Q : ∀ a : Fin 2, (fun x => u_per x a) =ᵐ[μ] (fun x => u x a) := by
    intro a
    filter_upwards [(ae_restrict_iff' (measurableSet_supercellOpen 2 L)).mpr
      (Eventually.of_forall fun x hx => periodizeSupercell_eq_on_supercellOpen L u hx)] with x hx
    exact congrFun hx a
  have hD_per_eq_on_Q : ∀ a b : Fin 2, (fun x => D_per x a b) =ᵐ[μ] (fun x => D x a b) := by
    intro a b
    filter_upwards [(ae_restrict_iff' (measurableSet_supercellOpen 2 L)).mpr
      (Eventually.of_forall fun x hx => periodizeSupercell_eq_on_supercellOpen L D hx)] with x hx
    exact congrFun (congrFun hx a) b
  have hu_per_lp2 : ∀ a : Fin 2, MemLp (fun x => u_per x a) 2 μ :=
    fun a => (hu2 a).ae_eq (hu_per_eq_on_Q a).symm
  have hD_per_lp2 : ∀ a b : Fin 2, MemLp (fun x => D_per x a b) 2 μ :=
    fun a b => (hD2 a b).ae_eq (hD_per_eq_on_Q a b).symm
  have hu_per_conv : ∀ a : Fin 2,
      Tendsto (fun k => ∫ x in Q, ((φ k).toFun x a - u_per x a) ^ 2) atTop (𝓝 0) := by
    intro a
    have hcongr : ∀ k, (∫ x in Q, ((φ k).toFun x a - u_per x a) ^ 2) =
        ∫ x in Q, ((φ k).toFun x a - u x a) ^ 2 := by
      intro k
      refine integral_congr_ae ?_
      filter_upwards [hu_per_eq_on_Q a] with x hx
      rw [hx]
    simp_rw [hcongr]
    exact hu a
  have hu_per_weak : ∀ a : Fin 2, TendstoWeaklyL2On μ
      (fun k x => (φ k).toFun x a) (fun x => u_per x a) :=
    fun a => tendstoWeaklyL2On_of_tendsto_integral_sq_sub_zero
      (fun k => ((φ k).memLp a).mono_exponent (by norm_num)) (hu_per_lp2 a) (hu_per_conv a)
  have hD_per_weak : ∀ a b : Fin 2, TendstoWeaklyL2On μ
      (fun k x => (φ k).gradient x a b) (fun x => D_per x a b) :=
    fun a b => tendstoWeaklyL2On_congr_right (hD a b) (hD_per_eq_on_Q a b).symm
  have hu_per_lp4 : ∀ a, MemLp (fun x => u_per x a) 4 μ :=
    fun a => memLp_four_of_weak_limit (f := fun k x => (φ k).toFun x a) (B := B)
      (fun k => (φ k).memLp a) (hu_per_lp2 a) (hu_per_weak a) (fun k => hu4 k a)
  have hD_per_lp4 : ∀ a b, MemLp (fun x => D_per x a b) 4 μ :=
    fun a b => memLp_four_of_weak_limit (f := fun k x => (φ k).gradient x a b) (B := B)
      (fun k => (φ k).gradient_memLp a b) (hD_per_lp2 a b) (hD_per_weak a b) (fun k => hD4 k a b)
  have hwg_inf : ∀ a : Fin 2, HasWeakGradientOn Set.univ (fun x => u_per x a) (fun x b => D_per x a b) := by
    intro a
    exact hasWeakGradientOn_univ_of_tendstoWeaklyL2On hL
      (fun k => ((φ k).memLp a).mono_exponent (by norm_num))
      (fun k b => ((φ k).gradient_memLp a b).mono_exponent (by norm_num))
      (fun k x i => congrFun ((φ k).periodic_toFun x i) a)
      (fun k b x i => congrFun (congrFun ((φ k).periodic_gradient x i) a) b)
      (fun k => (φ k).hasWeakGradient a)
      (hu_per_lp2 a)
      (fun b => hD_per_lp2 a b)
      (fun x i => congrFun (hu_per_isPer x i) a)
      (fun b x i => congrFun (congrFun (hD_per_isPer x i) a) b)
      (hu_per_weak a)
      (fun b => hD_per_weak a b)
  let φ_inf : SobolevPeriodicCorrector2D L :=
    SobolevPeriodicCorrector2D.ofPeriodicL4 hL u_per D_per
      hu_per_isPer hD_per_isPer hu_per_lp4 hD_per_lp4 hwg_inf
  exact ⟨φ_inf, hu_per_conv 0, hD_per_weak⟩

private lemma corrector_subsequence {L : ℕ} (hL : 1 ≤ L) (φ : ℕ → SobolevPeriodicCorrector2D L)
    {B : ℝ} (hB : 0 ≤ B)
    (hu2 : ∀ k a, ∫ x in supercellOpen 2 L, (φ k).toFun x a ^ 2 ≤ B)
    (hD2 : ∀ k a b, ∫ x in supercellOpen 2 L, (φ k).gradient x a b ^ 2 ≤ B)
    (hu4 : ∀ k a, ∫ x in supercellOpen 2 L, (φ k).toFun x a ^ 4 ≤ B)
    (hD4 : ∀ k a b, ∫ x in supercellOpen 2 L, (φ k).gradient x a b ^ 4 ≤ B) :
    ∃ (σ : ℕ → ℕ) (ψ : SobolevPeriodicCorrector2D L), StrictMono σ ∧
      Tendsto (fun k => ∫ x in supercellOpen 2 L, ((φ (σ k)).toFun x 0 - ψ.toFun x 0) ^ 2)
        atTop (𝓝 0) ∧
      ∀ a b, TendstoWeaklyL2On (volume.restrict (supercellOpen 2 L))
        (fun k x => (φ (σ k)).gradient x a b) (fun x => ψ.gradient x a b) := by
  let μ := volume.restrict (supercellOpen 2 L)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  obtain ⟨σ₀, u₀, hσ₀, hu₀, hc₀⟩ := exists_L2_subseq_of_sobolevPeriodicCorrector2D hL φ 0 hB
    (fun k => hu2 k 0) (fun k => hD2 k 0)
  obtain ⟨σ₁, u₁, hσ₁, hu₁, hc₁⟩ := exists_L2_subseq_of_sobolevPeriodicCorrector2D hL
    (φ ∘ σ₀) 1 hB (fun k => hu2 (σ₀ k) 1) (fun k => hD2 (σ₀ k) 1)
  let τ := σ₀ ∘ σ₁
  obtain ⟨σ₂, d, hσ₂, hd, hw⟩ :=
    GClosure.Homogenization.Variational.exists_weakL2_subseq_of_bounded_finite μ
      (f := fun (ij : Fin 2 × Fin 2) k x => (φ (τ k)).gradient x ij.1 ij.2)
      (fun ij k => ((φ (τ k)).gradient_memLp ij.1 ij.2).mono_exponent (by norm_num))
      hB (fun ij k => hD2 (τ k) ij.1 ij.2)
  let σ := τ ∘ σ₂
  let u : Vec 2 → Vec 2 := fun x a => if a = 0 then u₀ x else u₁ x
  let D : Vec 2 → Mat 2 2 := fun x a b => d (a, b) x
  have hu : ∀ a, MemLp (fun x => u x a) 2 μ := by
    intro a
    fin_cases a
    · exact hu₀
    · exact hu₁
  have hc : ∀ a, Tendsto
      (fun k => ∫ x in supercellOpen 2 L, ((φ (σ k)).toFun x a - u x a) ^ 2) atTop (𝓝 0) := by
    intro a
    fin_cases a
    · exact hc₀.comp (hσ₁.comp hσ₂).tendsto_atTop
    · exact hc₁.comp hσ₂.tendsto_atTop
  obtain ⟨ψ, hψ, hgrad⟩ := corrector_of_limits hL (φ ∘ σ) (B := B)
    (fun k => hu4 (σ k)) (fun k => hD4 (σ k)) u D hu (fun a b => hd (a, b))
    hc (fun a b => hw (a, b))
  exact ⟨σ, ψ, (hσ₀.comp hσ₁).comp hσ₂, hψ, hgrad⟩

private lemma memLp_slope_add_gradient {L : ℕ} (ξ : Mat 2 2) (φ : SobolevPeriodicCorrector2D L) :
    ∀ a b, MemLp (fun x => (ξ + φ.gradient x) a b) 4 (volume.restrict (supercellOpen 2 L)) := by
  let : IsFiniteMeasure (volume.restrict (supercellOpen 2 L)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  exact fun a b => (memLp_const (ξ a b)).add (φ.gradient_memLp a b)

-- On a further subsequence the determinants have a weak limit. The Jacobian identity
-- identifies it using strong convergence of just the first component of the corrector.
private lemma energy_le_of_convergence {L : ℕ} (hL : 1 ≤ L)
    (ξ : ℕ → Mat 2 2) (φ : ℕ → SobolevPeriodicCorrector2D L)
    (η : Mat 2 2) (ψ : SobolevPeriodicCorrector2D L)
    (hξ : ∀ a b, Tendsto (fun k => ξ k a b) atTop (𝓝 (η a b)))
    (hu : Tendsto (fun k => ∫ x in supercellOpen 2 L, ((φ k).toFun x 0 - ψ.toFun x 0) ^ 2)
      atTop (𝓝 0))
    (hD : ∀ a b, TendstoWeaklyL2On (volume.restrict (supercellOpen 2 L))
      (fun k x => (φ k).gradient x a b) (fun x => ψ.gradient x a b))
    {B : ℝ} (hB : 0 ≤ B)
    (hA2 : ∀ k a b, ∫ x in supercellOpen 2 L, (ξ k a b + (φ k).gradient x a b) ^ 2 ≤ B)
    (hd2 : ∀ k, ∫ x in supercellOpen 2 L, (ξ k + (φ k).gradient x).det ^ 2 ≤ B)
    {m : ℝ} (hE : ∀ k, ∫ x in supercellOpen 2 L, twoPhaseDensity x (ξ k + (φ k).gradient x) ≤ m + 1)
    (hlim : Tendsto (fun k => ∫ x in supercellOpen 2 L, twoPhaseDensity x (ξ k + (φ k).gradient x))
      atTop (𝓝 m)) :
    ∫ x in supercellOpen 2 L, twoPhaseDensity x (η + ψ.gradient x) ≤ m := by
  let μ := volume.restrict (supercellOpen 2 L)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  let A (k : ℕ) (x : Vec 2) := ξ k + (φ k).gradient x
  let ALim (x : Vec 2) := η + ψ.gradient x
  have hw : ∀ a b, TendstoWeaklyL2On μ (fun k x => A k x a b) (fun x => ALim x a b) := by
    intro a b
    have hc : TendstoWeaklyL2On μ (fun k _ => ξ k a b) (fun _ => η a b) := by
      intro v _
      simp_rw [integral_const_mul]
      exact (hξ a b).mul_const _
    exact TendstoWeaklyL2On.add (fun k => memLp_const (ξ k a b))
      (fun k => ((φ k).gradient_memLp a b).mono_exponent (by norm_num))
      (memLp_const (η a b)) ((ψ.gradient_memLp a b).mono_exponent (by norm_num)) hc (hD a b)
  have hd : ∀ k, MemLp (fun x => (A k x).det) 2 μ :=
    fun k => memLp_det_of_entries (A := A k) (memLp_slope_add_gradient (ξ k) (φ k))
  obtain ⟨σ, δ, hσ, hδ, _, hwδ⟩ :=
    exists_weakL2_subseq_of_bounded μ (f := fun k x => (A k x).det) hd hB hd2
  have hae : δ =ᵐ[μ] fun x => (ALim x).det :=
    ae_eq_det_add_gradient_of_weak_limit hL (ξ := ξ ∘ σ) (φ := φ ∘ σ) (ξ_inf := η) (φ_inf := ψ)
      (fun a b => (hξ a b).comp hσ.tendsto_atTop) (hu.comp hσ.tendsto_atTop)
      (fun a b => (hw a b).comp_strictMono hσ) hB (fun a b k => hA2 (σ k) a b) hδ hwδ
  have hlsc := (memLp_four_and_le_liminf_twoPhaseDensity_of_weak_limit L
    (A := A ∘ σ) (ALim := ALim) (fun k => memLp_slope_add_gradient (ξ (σ k)) (φ (σ k)))
    (fun a b => (memLp_slope_add_gradient η ψ a b).mono_exponent (by norm_num))
    (fun a b => (hw a b).comp_strictMono hσ) (tendstoWeaklyL2On_congr_right hwδ hae)
    (M := m + 1) (fun k => hE (σ k))).2
  exact hlsc.trans (hlim.comp hσ.tendsto_atTop).liminf_eq.le

/-- **E3-E6. Existence of a minimizer** over all slopes and all correctors, for the real
(Bochner) energy on `(0,L)²`. -/
theorem exists_minimizer_supercell_energy {L : ℕ} (hL : 1 ≤ L) :
    ∃ (ξ₀ : Mat 2 2) (φ₀ : SobolevPeriodicCorrector2D L),
      ∀ (ξ : Mat 2 2) (φ : SobolevPeriodicCorrector2D L),
        (∫ x in supercellOpen 2 L, twoPhaseDensity x (ξ₀ + φ₀.gradient x)) ≤
          ∫ x in supercellOpen 2 L, twoPhaseDensity x (ξ + φ.gradient x) := by
  obtain ⟨m, ξ, φ, hm, hmean, hE, hlim⟩ := minimizing_sequence hL
  obtain ⟨B, hB, hbounds⟩ := uniform_bounds_of_energy_le hL (m + 1)
  have hb := fun k => hbounds (ξ k) (φ k) (hmean k) (hE k)
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 =>
      Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k, ξ k ∈ (Set.pi Set.univ fun _ : Fin 2 =>
      Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-B) B) :=
    fun k a _ b _ => abs_le.mp ((hb k).1 a b)
  obtain ⟨η, _, σ, hσ, hη⟩ := hK.tendsto_subseq hmem
  obtain ⟨τ, ψ, hτ, hu, hD⟩ := corrector_subsequence hL (φ ∘ σ) hB.le
    (fun k => (hb (σ k)).2.2.2.1) (fun k => (hb (σ k)).2.2.1)
    (fun k => (hb (σ k)).2.2.2.2.2.1) (fun k => (hb (σ k)).2.2.2.2.1)
  let ρ := σ ∘ τ
  have hs : ∀ a b, Tendsto (fun k => ξ (ρ k) a b) atTop (𝓝 (η a b)) :=
    fun a b => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hη a) b).comp hτ.tendsto_atTop
  have hmin := energy_le_of_convergence hL (ξ ∘ ρ) (φ ∘ ρ) η ψ hs hu hD hB.le
    (fun k => (hb (ρ k)).2.1) (fun k => (hb (ρ k)).2.2.2.2.2.2)
    (m := m) (fun k => hE (ρ k)) (hlim.comp (hσ.comp hτ).tendsto_atTop)
  exact ⟨η, ψ, fun ξ' φ' => hmin.trans (hm ξ' φ')⟩

private lemma integralFunctional_slope_add_gradient {L : ℕ} (ξ : Mat 2 2)
    (φ : SobolevPeriodicCorrector2D L) :
    integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ + φ.gradient x) =
      ENNReal.ofReal (∫ x in supercellOpen 2 L, twoPhaseDensity x (ξ + φ.gradient x)) := by
  have hint := integrableOn_twoPhaseDensity_of_memLp_four L (A := fun x => ξ + φ.gradient x)
    (memLp_slope_add_gradient ξ φ)
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => twoPhaseDensity_nonneg x (ξ + φ.gradient x))).symm

/-- **Attainment of `δ_L`** in the formulation of the statements file: for each `L ≥ 1` there
are a slope `ξ₀` and a corrector `φ₀ ∈ W^{1,4}_per(LQ; ℝ²)` whose mean energy is
`δ_L = inf_ξ c_L(f, ξ)`. -/
theorem exists_minimizer_twoPhaseGap {L : ℕ} (hL : 1 ≤ L) :
    ∃ (ξ₀ : Mat 2 2) (φ₀ : PeriodicSobolevCorrector 2 2 4 L),
      (ENNReal.ofReal ((L : ℝ) ^ 2))⁻¹ *
        integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ₀ + φ₀.val.2 x) =
      twoPhaseGap L := by
  obtain ⟨ξ₀, φ₀, hmin⟩ := exists_minimizer_supercell_energy hL
  refine ⟨ξ₀, φ₀.toRegistry hL, le_antisymm ?_
    (twoPhaseGap_le_integralFunctional L ξ₀ (φ₀.toRegistry hL))⟩
  refine le_iInf fun ξ => le_iInf fun φ => mul_le_mul_of_nonneg_left ?_ zero_le
  let ψ := SobolevPeriodicCorrector2D.ofRegistry hL φ
  change integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ₀ + φ₀.gradient x) ≤
    integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ + ψ.gradient x)
  rw [integralFunctional_slope_add_gradient, integralFunctional_slope_add_gradient]
  exact ENNReal.ofReal_le_ofReal (hmin ξ ψ)

end GClosure.Example
