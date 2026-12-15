module

/-
Adapted from the Carleson project contributors.
Released under Apache 2.0; see LICENSE-Carleson.txt in this directory.

The covering argument is adapted from Carleson/ToMathlib/HardyLittlewood.lean,
commit a65358ea0b72c5fce7b51d98aeb60d171b52ec24.
Only the weak (1,1) covering argument is ported; real interpolation is not assumed.
-/
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

open MeasureTheory Metric Set TopologicalSpace Vitali Filter ENNReal
open scoped NNReal ENNReal Topology

noncomputable section
namespace GClosure.Analysis.Maximal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

section MeasureBiUnionBall

variable {C : ℝ≥0∞}
variable (hfour : ∀ x r, μ (ball x (4 * r)) ≤ C * μ (ball x r))

variable {ι : Type*} {𝓑 : Set ι} {c : ι → X} {r : ι → ℝ}

include hfour in
theorem measure_biUnion_le_lintegral_aux [OpensMeasurableSpace X] [SeparableSpace X]
    (l : ℝ≥0∞) (u : X → ℝ≥0∞) (R : ℝ) (hR : ∀ a ∈ 𝓑, r a ≤ R)
    (h2u : ∀ i ∈ 𝓑, l * μ (ball (c i) (r i)) ≤ ∫⁻ x in ball (c i) (r i), u x ∂μ) :
    l * μ (⋃ i ∈ 𝓑, ball (c i) (r i)) ≤ C * ∫⁻ x, u x ∂μ  := by
  let 𝓑' := { a ∈ 𝓑 | 0 < r a }
  obtain ⟨B, hB𝓑, hB, h2B⟩ := exists_disjoint_subfamily_covering_enlargement_ball
    𝓑' c r R (fun a ha => hR a ha.1) (2 ^ 2) (by norm_num)
  have : Countable B := hB.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun a ha => nonempty_ball.mpr (hB𝓑 ha).right)
  have disj := fun i j hij ↦
    hB (Subtype.coe_prop i) (Subtype.coe_prop j) (Subtype.coe_ne_coe.mpr hij)
  calc
    l * μ (⋃ i ∈ 𝓑, ball (c i) (r i)) ≤ l * μ (⋃ i ∈ B, ball (c i) (2 ^ 2 * r i)) := by
      refine mul_right_mono (μ.mono fun x hx ↦ ?_)
      push _ ∈ _ at hx
      rcases hx with ⟨i, i𝓑, hi⟩
      have i𝓑' : i ∈ 𝓑' := .intro i𝓑 (nonempty_ball.mp (nonempty_of_mem hi))
      obtain ⟨b, bB, hb⟩ := h2B i i𝓑'
      exact mem_iUnion₂.mpr ⟨b, bB, hb <| mem_ball.mpr hi⟩
    _ ≤ l * ∑' i : B, μ (ball (c i) (2 ^ 2 * r i)) :=
      mul_right_mono <| measure_biUnion_le μ this fun i ↦ ball (c i) (2 ^ 2 * r i)
    _ ≤ l * ∑' i : B, C * μ (ball (c i) (r i)) := by
      refine mul_right_mono <| ENNReal.tsum_le_tsum (fun i ↦ ?_)
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hfour (c i) (r i)
    _ = C * ∑' i : B, l * μ (ball (c i) (r i)) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← mul_assoc, ← mul_assoc, mul_comm l]
    _ ≤ C * ∑' i : B, ∫⁻ x in ball (c i) (r i), u x ∂μ := by
      gcongr; exact h2u _ (hB𝓑 (Subtype.coe_prop _)).left
    _ = C * ∫⁻ x in ⋃ i ∈ B, ball (c i) (r i), u x ∂μ := by
      congr; simpa using (lintegral_iUnion (fun i ↦ measurableSet_ball) disj u).symm
    _ ≤ C * ∫⁻ x, u x ∂μ := by
      gcongr; exact Measure.restrict_le_self

variable (𝓑 r) in
def tr (k : ℕ) : Set ι := {i | i ∈ 𝓑 ∧ r i ≤ k}

lemma tr_mono : Monotone (tr 𝓑 r) := by
  intro i j hij
  rintro k ⟨hi₁, hi₂⟩
  exact ⟨hi₁, hi₂.trans (Nat.cast_le.mpr hij)⟩

lemma tr_union (𝓑) (r : ι → ℝ) : 𝓑 = ⋃ k, tr 𝓑 r k := by
  apply eq_of_subset_of_subset
  · intro i hi
    rcases exists_nat_ge (r i) with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨k, hi, hk⟩
  · intro i hi
    exact (mem_iUnion.mp hi).elim (fun _ p => p.left)

include hfour in
theorem measure_biUnion_le_lintegral [OpensMeasurableSpace X] [SeparableSpace X]
    (𝓑 : Set ι) (l : ℝ≥0∞) (u : X → ℝ≥0∞)
    (h2u : ∀ i ∈ 𝓑, l * μ (ball (c i) (r i)) ≤ ∫⁻ x in ball (c i) (r i), u x ∂μ) :
    l * μ (⋃ i ∈ 𝓑, ball (c i) (r i)) ≤ C * ∫⁻ x, u x ∂μ  := by
  have : μ (⋃ i ∈ 𝓑, ball (c i) (r i)) = ⨆ k, μ (⋃ i ∈ tr 𝓑 r k, ball (c i) (r i)) := by
    conv_lhs => rw [tr_union 𝓑 r, biUnion_iUnion]
    have : Monotone (⋃ x ∈ tr 𝓑 r ·, ball (c x) (r x)) :=
      fun i j hij ↦ biUnion_mono (tr_mono hij) (fun _ _ ↦ by rfl)
    rw [this.measure_iUnion]
  rw [this, mul_iSup]
  exact iSup_le fun R ↦
    measure_biUnion_le_lintegral_aux hfour l u R (fun i hi ↦ hi.2) (fun i hi ↦ h2u i hi.1)

end MeasureBiUnionBall

/-- Uncentered continuum Hardy--Littlewood maximal operator on a nonnegative density.
The supremum ranges over every real radius and every center. -/
def maximalDensity (μ : Measure X) (g : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ (z : X) (r : ℝ), (ball z r).indicator (fun _ ↦ ⨍⁻ y in ball z r, g y ∂μ) x

/-- Every ball average is controlled by the maximal density at every point of that ball. -/
lemma laverage_le_maximalDensity (g : X → ℝ≥0∞) {z x : X} {r : ℝ}
    (hx : x ∈ ball z r) :
    (⨍⁻ y in ball z r, g y ∂μ) ≤ maximalDensity μ g x := by
  exact le_iSup_of_le z (le_iSup_of_le r (by rw [indicator_of_mem hx]))

lemma lowerSemicontinuous_maximalDensity (g : X → ℝ≥0∞) :
    LowerSemicontinuous (maximalDensity μ g) := by
  intro x t hxt
  obtain ⟨z, hz⟩ := lt_iSup_iff.mp hxt
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp hz
  have hx : x ∈ ball z r := mem_of_indicator_ne_zero (hr.trans_le' bot_le |>.ne.symm)
  rw [indicator_of_mem hx] at hr
  apply eventually_of_mem (isOpen_ball.mem_nhds hx)
  intro y hy
  exact hr.trans_le (le_iSup_of_le z (le_iSup_of_le r (by rw [indicator_of_mem hy])))

lemma measurable_maximalDensity [BorelSpace X] (g : X → ℝ≥0∞) :
    Measurable (maximalDensity μ g) :=
  (lowerSemicontinuous_maximalDensity g).measurable

/-- Weak (1,1) estimate, proved by Vitali covering, for any fourfold doubling measure. -/
theorem maximalDensity_weak [OpensMeasurableSpace X] [SeparableSpace X]
    {C : ℝ≥0∞} (hfour : ∀ z r, μ (ball z (4 * r)) ≤ C * μ (ball z r))
    (g : X → ℝ≥0∞) (t : ℝ≥0∞) :
    t * μ {x | t < maximalDensity μ g x} ≤ C * ∫⁻ x, g x ∂μ := by
  let B : Set (X × ℝ) := {i | t * μ (ball i.1 i.2) ≤ ∫⁻ y in ball i.1 i.2, g y ∂μ}
  apply le_trans _ (measure_biUnion_le_lintegral hfour B t g (fun _ h ↦ h))
  apply mul_right_mono
  apply μ.mono
  intro x hx
  change t < maximalDensity μ g x at hx
  unfold maximalDensity at hx
  obtain ⟨z, hz⟩ := lt_iSup_iff.mp hx
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp hz
  have hxball : x ∈ ball z r :=
    mem_of_indicator_ne_zero (hr.trans_le' bot_le |>.ne.symm)
  refine mem_iUnion₂.mpr ⟨(z, r), ?_, hxball⟩
  change t * μ (ball z r) ≤ ∫⁻ y in ball z r, g y ∂μ
  exact ENNReal.mul_le_of_le_div (le_of_lt (by
    simpa only [indicator_of_mem hxball, setLAverage_eq] using hr))

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The concrete dilation bound for Euclidean volume. -/
lemma volume_ball_four_le (z : E) (r : ℝ) :
    volume (ball z (4 * r)) ≤ (4 : ℝ≥0∞) ^ Module.finrank ℝ E * volume (ball z r) := by
  obtain hE | hE := subsingleton_or_nontrivial E
  · have hball : ∀ s : ℝ, ball z s = if 0 < s then Set.univ else ∅ := by
      intro s
      ext y
      have hy : y = z := Subsingleton.elim _ _
      subst y
      split_ifs <;> simp_all
    simp_rw [hball, Module.finrank_zero_of_subsingleton]
    have hpos : 0 < 4 * r ↔ 0 < r := by constructor <;> intro h <;> linarith
    simp [hpos]
  · simp_rw [InnerProductSpace.volume_ball, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      mul_pow, mul_assoc]
    simp

/-- A concrete continuum weak (1,1) theorem in every finite dimensional real inner product space. -/
theorem maximalDensity_volume_weak (g : E → ℝ≥0∞) (t : ℝ≥0∞) :
    t * volume {x | t < maximalDensity volume g x} ≤
      (4 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ x, g x :=
  maximalDensity_weak volume_ball_four_le g t

/-- Maximal bad sets of a density have the quantitative inverse-threshold bound. -/
theorem maximalDensity_volume_badSet_le (g : E → ℝ≥0∞) {t : ℝ≥0∞}
    (ht : t ≠ 0) (htop : t ≠ ⊤) :
    volume {x | t < maximalDensity volume g x} ≤
      ((4 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ x, g x) / t := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl htop)).mpr
  simpa only [mul_comm] using maximalDensity_volume_weak g t

/-- Finite total energy makes the actual continuum maximal bad-set volumes vanish. -/
theorem maximalDensity_volume_badSet_tendsto_zero (g : E → ℝ≥0∞)
    (hg : ∫⁻ x, g x ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ volume {x | (n + 1 : ℕ) < maximalDensity volume g x})
      atTop (𝓝 0) := by
  let K := (4 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ x, g x
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hg
  have hlim : Tendsto (fun n : ℕ ↦ K / (n + 1 : ℕ)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_div
      (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)) (Or.inr hK)
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n; exact bot_le
  · intro n
    exact maximalDensity_volume_badSet_le g (by simp) (by finiteness)

/-- Apply the maximal bad-set estimate directly to any proposed gradient field.
No weak differentiability or Lipschitz replacement is asserted by this theorem. -/
theorem gradientEnergy_badSet_le {F : Type*} [NormedAddCommGroup F]
    (D : E → F) {t : ℝ≥0∞} (ht : t ≠ 0) (htop : t ≠ ⊤) :
    volume {x | t < maximalDensity volume (fun y ↦ ‖D y‖ₑ ^ 2) x} ≤
      ((4 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ x, ‖D x‖ₑ ^ 2) / t :=
  maximalDensity_volume_badSet_le _ ht htop

end Euclidean

end GClosure.Analysis.Maximal
