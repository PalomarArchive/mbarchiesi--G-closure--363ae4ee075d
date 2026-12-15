module

public import GClosure.Foundations.Quasiconvexity
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-!
# Oscillating tents on the unit cube

The norm on the additive circle of period `p` gives a tent profile with slopes `±1`.
Clipping it by the distance to the complement of the cube gives zero boundary values.
As `p` tends to zero this clipping is inactive locally at each interior point.
-/

open GClosure.Foundations MeasureTheory Set Filter Topology

namespace GClosure.Registry

private noncomputable def tentProfile (p t : ℝ) : ℝ := ‖(t : AddCircle p)‖

private theorem tentProfile_lipschitz (p : ℝ) : LipschitzWith 1 (tentProfile p) := by
  change LipschitzWith 1 (fun t : ℝ => ‖(t : AddCircle p)‖)
  simp_rw [QuotientAddGroup.norm_mk]
  exact Metric.lipschitz_infDist_pt _

private noncomputable def tentWave {n : ℕ} (p : ℝ) (i : Fin n) (x : Vec n) : ℝ :=
  min (Metric.infDist x (supercellOpen n 1)ᶜ) (tentProfile p (x i))

private theorem tentWave_lipschitz {n : ℕ} (p : ℝ) (i : Fin n) :
    LipschitzWith 1 (tentWave p i) := by
  have hi : LipschitzWith 1 (fun x : Vec n => x i) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by
      simpa only [NNReal.coe_one, one_mul] using dist_le_pi_dist x y i
  have h := (Metric.lipschitz_infDist_pt (supercellOpen n 1)ᶜ).min
    ((tentProfile_lipschitz p).comp hi)
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  simpa only [tentWave, one_mul, max_self, Function.comp_apply] using h.dist_le_mul x y

private theorem round_eventually_eq {t : ℝ} (ht : ∀ z : ℤ, t ≠ (z : ℝ) / 2) :
    ∀ᶠ u in 𝓝 t, round u = round t := by
  have h : t ∈ Ico ((round t : ℝ) - 1 / 2) ((round t : ℝ) + 1 / 2) :=
    round_eq_iff.mp rfl
  have hlt : (round t : ℝ) - 1 / 2 < t := by
    refine lt_of_le_of_ne h.1 ?_
    intro he
    apply ht (2 * round t - 1)
    push_cast
    linarith
  filter_upwards [Ioo_mem_nhds hlt h.2] with u hu
  exact round_eq_iff.mpr ⟨hu.1.le, hu.2⟩

private theorem tentWave_fderiv {n : ℕ} {p : ℝ} (hp : 0 < p) (i : Fin n) (x : Vec n)
    (hx : ∀ z : ℤ, x i ≠ (z : ℝ) * (p / 2))
    (hgap : p / 2 < Metric.infDist x (supercellOpen n 1)ᶜ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ b : Fin n, fderiv ℝ (tentWave p i) x (Pi.single b 1) = if b = i then s else 0 := by
  let coord : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let z : ℤ := round (p⁻¹ * x i)
  have hscaled : ∀ m : ℤ, p⁻¹ * x i ≠ (m : ℝ) / 2 := by
    intro m hm
    apply hx m
    calc
      x i = p * (p⁻¹ * x i) := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
      _ = (m : ℝ) * (p / 2) := by
        rw [hm]
        ring
  have hround : ∀ᶠ y : Vec n in 𝓝 x, round (p⁻¹ * y i) = z :=
    (continuous_const.mul coord.continuous).continuousAt.eventually (round_eventually_eq hscaled)
  have hcut : ∀ᶠ y : Vec n in 𝓝 x, p / 2 < Metric.infDist y (supercellOpen n 1)ᶜ :=
    (Metric.continuous_infDist_pt (supercellOpen n 1)ᶜ).continuousAt.eventually (Ioi_mem_nhds hgap)
  have hlocal : tentWave p i =ᶠ[𝓝 x] fun y => |y i - (z : ℝ) * p| := by
    filter_upwards [hround, hcut] with y hy hycut
    have hbound : tentProfile p (y i) ≤ p / 2 := by
      simpa only [tentProfile, abs_of_pos hp] using
        (AddCircle.norm_le_half_period p (x := (y i : AddCircle p)) hp.ne')
    rw [tentWave, min_eq_right (hbound.trans hycut.le), tentProfile, AddCircle.norm_eq, hy]
  have hnonzero : x i - (z : ℝ) * p ≠ 0 := by
    intro hz
    apply hx (2 * z)
    calc
      x i = (z : ℝ) * p := sub_eq_zero.mp hz
      _ = ((2 * z : ℤ) : ℝ) * (p / 2) := by
        push_cast
        ring
  have haffine : HasFDerivAt (fun y : Vec n => y i - (z : ℝ) * p) coord x :=
    coord.hasFDerivAt.sub_const _
  rcases lt_or_gt_of_ne hnonzero with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun b => ?_⟩
    rw [((haffine.abs_of_neg hneg).congr_of_eventuallyEq hlocal).fderiv]
    by_cases h : b = i
    · subst b
      simp [coord]
    · simp [coord, h]
  · refine ⟨1, Or.inl rfl, fun b => ?_⟩
    rw [((haffine.abs_of_pos hpos).congr_of_eventuallyEq hlocal).fderiv]
    by_cases h : b = i
    · subst b
      simp [coord]
    · simp [coord, h]

/-- There are zero-boundary Lipschitz tents with unit slopes in the chosen coordinate,
eventually at almost every point of the open unit cube. -/
theorem exists_tent_waves {n : ℕ} (i : Fin n) :
    ∃ w : ℕ → Vec n → ℝ, (∀ k, LipschitzWith 1 (w k)) ∧
      (∀ k, ∀ x ∉ supercellOpen n 1, w k x = 0) ∧
      ∀ᵐ x ∂volume.restrict (supercellOpen n 1), ∀ᶠ k in atTop,
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ b : Fin n, fderiv ℝ (w k) x (Pi.single b 1) = if b = i then s else 0 := by
  let p : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)⁻¹
  have hp (k : ℕ) : 0 < p k := by
    dsimp [p]
    positivity
  refine ⟨fun k => tentWave (p k) i, fun k => tentWave_lipschitz _ i, ?_, ?_⟩
  · intro k x hx
    change min (Metric.infDist x (supercellOpen n 1)ᶜ) (tentProfile (p k) (x i)) = 0
    rw [Metric.infDist_zero_of_mem (show x ∈ (supercellOpen n 1)ᶜ from hx)]
    exact min_eq_left (norm_nonneg _)
  have hae : ∀ᵐ x : Vec n ∂volume, ∀ (k : ℕ) (z : ℤ), x i ≠ (z : ℝ) * (p k / 2) := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun z => ?_
    exact Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i _
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (measurableSet_supercellOpen n 1)]
    with x hx hmem
  have hne : (supercellOpen n 1)ᶜ.Nonempty := by
    refine ⟨0, ?_⟩
    intro h
    exact lt_irrefl (0 : ℝ) (h i).1
  have hdist : 0 < Metric.infDist x (supercellOpen n 1)ᶜ :=
    ((isOpen_supercellOpen n 1).isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hmem)
  have hp0 : Tendsto p atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsmall : ∀ᶠ k in atTop, p k / 2 < Metric.infDist x (supercellOpen n 1)ᶜ :=
    (hp0.div_const 2).eventually (Iio_mem_nhds (by simpa only [zero_div] using hdist))
  exact hsmall.mono fun k hk => tentWave_fderiv (hp k) i x (hx k) hk

end GClosure.Registry
