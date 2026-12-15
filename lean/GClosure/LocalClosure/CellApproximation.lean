module

public import GClosure.LocalClosure.GammaBasics
public import Mathlib.MeasureTheory.Covering.DensityTheorem

@[expose] public section

/-!
# Piecewise-constant approximation on grid cells

Replacement for the Lusin / Scorza–Dragoni step in the proof of (ii) ⇒ (i) of Theorem 1.1
(`G_closure.tex`, Step 4 of the proof, up to (6.9), `eq:local-approximation`). We partition
(most of) a bounded open `Ω` into the cells of
the grid of mesh `1/(ℓ+1)` whose closures lie in `Ω`, and choose in every cell a point at which
countably many functions are close, in the mean, to their values on the cell.

* `CellApprox`: grid cells (`cell`, `ccell`, `idx`, `lo`, `hi`, `kept`) and their geometry;
  Lebesgue differentiation along cells (`ae_tendsto_cell_lintegral`, from Mathlib's
  `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`); the combined discrepancy `cdist`;
  selection of points by a first-moment argument (`exists_good_point`); extraction of an a.e.
  convergent subsequence (`exists_subseq_ae_tendsto_zero`).
* `exists_cell_approximation_finset`, `exists_cell_approximation`: the main results.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

namespace CellApprox

variable {n : ℕ}

/-- The mesh of the grid of level `ℓ`. -/
noncomputable def mesh (ℓ : ℕ) : ℝ := 1 / ((ℓ : ℝ) + 1)

theorem mesh_pos (ℓ : ℕ) : 0 < mesh ℓ := by unfold mesh; positivity

theorem tendsto_mesh : Tendsto mesh atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall mesh_pos⟩

/-- The integer index of the level-`ℓ` grid cell containing `x`. -/
noncomputable def idx (ℓ : ℕ) (x : Vec n) : Fin n → ℤ := fun i => ⌊x i / mesh ℓ⌋

/-- Lower corner of the cell `z`. -/
noncomputable def lo (ℓ : ℕ) (z : Fin n → ℤ) : Vec n := fun i => mesh ℓ * z i

/-- Upper corner of the cell `z`. -/
noncomputable def hi (ℓ : ℕ) (z : Fin n → ℤ) : Vec n := fun i => mesh ℓ * (z i + 1)

/-- Centre of the cell `z`. -/
noncomputable def ctr (ℓ : ℕ) (z : Fin n → ℤ) : Vec n := fun i => mesh ℓ * (z i + 1 / 2)

/-- The half-open grid cell of index `z`. -/
def cell (ℓ : ℕ) (z : Fin n → ℤ) : Set (Vec n) := {x | idx ℓ x = z}

/-- The closed grid cell of index `z`. -/
def ccell (ℓ : ℕ) (z : Fin n → ℤ) : Set (Vec n) :=
  Set.univ.pi fun i => Icc (lo ℓ z i) (hi ℓ z i)

theorem lo_lt_hi (ℓ : ℕ) (z : Fin n → ℤ) (i : Fin n) : lo ℓ z i < hi ℓ z i := by
  have := mesh_pos ℓ; simp only [lo, hi]; nlinarith

theorem mem_cell_iff {ℓ : ℕ} {z : Fin n → ℤ} {x : Vec n} :
    x ∈ cell ℓ z ↔ ∀ i, lo ℓ z i ≤ x i ∧ x i < hi ℓ z i := by
  have hm := mesh_pos ℓ
  simp only [cell, mem_ofPred_eq, funext_iff, idx, Int.floor_eq_iff, lo, hi]
  refine forall_congr' fun i => ?_
  rw [le_div_iff₀ hm, div_lt_iff₀ hm, mul_comm, mul_comm (_ + 1 : ℝ)]

theorem cell_eq_pi (ℓ : ℕ) (z : Fin n → ℤ) :
    cell ℓ z = Set.univ.pi fun i => Ico (lo ℓ z i) (hi ℓ z i) := by
  ext x; simp [mem_cell_iff]

theorem mem_cell_idx (ℓ : ℕ) (x : Vec n) : x ∈ cell ℓ (idx ℓ x) := rfl

theorem measurable_idx (ℓ : ℕ) : Measurable (idx (n := n) ℓ) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).div_const _).floor

theorem measurableSet_cell (ℓ : ℕ) (z : Fin n → ℤ) : MeasurableSet (cell ℓ z) :=
  measurable_idx ℓ (measurableSet_singleton z)

/-- The common volume of the cells of level `ℓ`. -/
noncomputable def cvol (n ℓ : ℕ) : ℝ≥0∞ := ENNReal.ofReal (mesh ℓ ^ n)

theorem cvol_ne_zero (n ℓ : ℕ) : cvol n ℓ ≠ 0 := by
  simp only [cvol, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact pow_pos (mesh_pos ℓ) n

theorem cvol_ne_top (n ℓ : ℕ) : cvol n ℓ ≠ ⊤ := ENNReal.ofReal_ne_top

theorem volume_cell (ℓ : ℕ) (z : Fin n → ℤ) : volume (cell ℓ z) = cvol n ℓ := by
  rw [cell_eq_pi, Real.volume_pi_Ico, cvol, ENNReal.ofReal_pow (mesh_pos ℓ).le]
  simp [lo, hi, mul_add]

theorem volume_openBox_cell (ℓ : ℕ) (z : Fin n → ℤ) :
    volume (openBox (lo ℓ z) (hi ℓ z)) = cvol n ℓ := by
  rw [volume_openBox, cvol, ENNReal.ofReal_pow (mesh_pos ℓ).le]
  simp [lo, hi, mul_add]

theorem openBox_subset_cell (ℓ : ℕ) (z : Fin n → ℤ) : openBox (lo ℓ z) (hi ℓ z) ⊆ cell ℓ z :=
  fun _ hx => mem_cell_iff.2 fun i => ⟨(hx i).1.le, (hx i).2⟩

theorem cell_subset_ccell (ℓ : ℕ) (z : Fin n → ℤ) : cell ℓ z ⊆ ccell ℓ z :=
  fun _ hx i _ => ⟨(mem_cell_iff.1 hx i).1, (mem_cell_iff.1 hx i).2.le⟩

theorem volume_cell_diff (ℓ : ℕ) (z : Fin n → ℤ) :
    volume (cell ℓ z \ openBox (lo ℓ z) (hi ℓ z)) = 0 := by
  rw [measure_sdiff (openBox_subset_cell ℓ z) (measurableSet_openBox _ _).nullMeasurableSet
    (by rw [volume_openBox_cell]; exact cvol_ne_top n ℓ), volume_cell, volume_openBox_cell,
    tsub_self]

theorem mem_openBox_cell_iff {ℓ : ℕ} {z : Fin n → ℤ} {x : Vec n}
    (hx : x ∈ openBox (lo ℓ z) (hi ℓ z)) : idx ℓ x = z := openBox_subset_cell ℓ z hx

theorem disjoint_openBox_cell {ℓ : ℕ} {z z' : Fin n → ℤ} (h : z ≠ z') :
    Disjoint (openBox (lo ℓ z) (hi ℓ z)) (openBox (lo ℓ z') (hi ℓ z')) :=
  Set.disjoint_left.2 fun _ hx hx' => h ((mem_openBox_cell_iff hx).symm.trans
    (mem_openBox_cell_iff hx'))

theorem cell_subset_closedBall (ℓ : ℕ) (z : Fin n → ℤ) :
    cell ℓ z ⊆ closedBall (ctr ℓ z) (mesh ℓ / 2) := by
  intro x hx
  rw [mem_closedBall, dist_pi_le_iff (by linarith [mesh_pos ℓ])]
  intro i
  have := mem_cell_iff.1 hx i
  simp only [lo, hi] at this
  rw [Real.dist_eq, abs_le]; simp only [ctr]; constructor <;> nlinarith

theorem volume_closedBall_ctr (ℓ : ℕ) (z : Fin n → ℤ) :
    volume (closedBall (ctr ℓ z) (mesh ℓ / 2)) = cvol n ℓ := by
  rw [Real.volume_pi_closedBall _ (by linarith [mesh_pos ℓ]), cvol, Fintype.card_fin]
  congr 2; ring

/-- Points of the closed cell are within `mesh ℓ` of every point of the cell. -/
theorem dist_le_of_mem_ccell {ℓ : ℕ} {x y : Vec n} (hy : y ∈ ccell ℓ (idx ℓ x)) :
    dist y x ≤ mesh ℓ := by
  rw [dist_pi_le_iff (mesh_pos ℓ).le]
  intro i
  have h1 := mem_cell_iff.1 (mem_cell_idx ℓ x) i
  have h2 := hy i (mem_univ i)
  simp only [lo, hi] at h1 h2
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith [h2.1, h2.2]

/-- The cells of level `ℓ` whose closure lies in `Ω`. -/
def keptSet (Ω : Set (Vec n)) (ℓ : ℕ) : Set (Fin n → ℤ) := {z | ccell ℓ z ⊆ Ω}

theorem lo_mem_ccell (ℓ : ℕ) (z : Fin n → ℤ) : lo ℓ z ∈ ccell ℓ z :=
  fun i _ => ⟨le_rfl, (lo_lt_hi ℓ z i).le⟩

theorem keptSet_finite {Ω : Set (Vec n)} (hΩb : Bornology.IsBounded Ω) (ℓ : ℕ) :
    (keptSet Ω ℓ).Finite := by
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
  have hm := mesh_pos ℓ
  set N : ℤ := ⌈R / mesh ℓ⌉
  refine (Set.Finite.pi (t := fun _ : Fin n => Icc (-N) N) fun _ => finite_Icc _ _).subset ?_
  intro z hz i _
  have h := hR (hz (lo_mem_ccell ℓ z))
  rw [mem_closedBall, dist_zero_right] at h
  have hi : |mesh ℓ * z i| ≤ R := (norm_le_pi_norm (lo ℓ z) i).trans h
  rw [abs_le] at hi
  have hN : R / mesh ℓ ≤ N := Int.le_ceil _
  rw [div_le_iff₀ hm] at hN
  constructor
  · have : ((-N : ℤ) : ℝ) ≤ z i := by push_cast; nlinarith
    exact_mod_cast this
  · have : (z i : ℝ) ≤ N := by nlinarith
    exact_mod_cast this

/-- The finite set of kept cells of level `ℓ`. -/
noncomputable def kept {Ω : Set (Vec n)} (hΩb : Bornology.IsBounded Ω) (ℓ : ℕ) :
    Finset (Fin n → ℤ) := (keptSet_finite hΩb ℓ).toFinset

theorem mem_kept {Ω : Set (Vec n)} (hΩb : Bornology.IsBounded Ω) {ℓ : ℕ} {z : Fin n → ℤ} :
    z ∈ kept hΩb ℓ ↔ ccell ℓ z ⊆ Ω := by
  simp [kept, keptSet]

/-- Every point of an open set lies, for all large levels, in a kept cell. -/
theorem eventually_idx_mem_kept {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : Vec n} (hx : x ∈ Ω) : ∀ᶠ ℓ in atTop, idx ℓ x ∈ kept hΩb ℓ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hev : ∀ᶠ ℓ in atTop, mesh ℓ < r :=
    (tendsto_nhdsWithin_iff.1 tendsto_mesh).1.eventually (gt_mem_nhds hr)
  filter_upwards [hev] with ℓ hℓ
  rw [mem_kept]
  exact fun y hy => hball (mem_ball.2 ((dist_le_of_mem_ccell hy).trans_lt hℓ))

/-- Almost every point lies, at every level, in the open cell of its index. -/
theorem ae_mem_openBox_idx : ∀ᵐ x : Vec n, ∀ ℓ, x ∈ openBox (lo ℓ (idx ℓ x)) (hi ℓ (idx ℓ x)) := by
  refine ae_all_iff.2 fun ℓ => ?_
  rw [ae_iff]
  refine measure_mono_null (show {x : Vec n | ¬ x ∈ openBox (lo ℓ (idx ℓ x)) (hi ℓ (idx ℓ x))} ⊆
      ⋃ z, cell ℓ z \ openBox (lo ℓ z) (hi ℓ z) from
    fun x hx => mem_iUnion.2 ⟨idx ℓ x, mem_cell_idx ℓ x, hx⟩)
    (measure_iUnion_null fun z => volume_cell_diff ℓ z)

/-! ## Lebesgue differentiation along the grid cells -/

/-- **Lebesgue differentiation along grid cells**: for a locally integrable `f`, at almost every
`x` the mean of `|f y - f x|` over the level-`ℓ` cell containing `x` tends to `0`. -/
theorem ae_tendsto_cell_lintegral {f : Vec n → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, Tendsto (fun ℓ => (∫⁻ y in cell ℓ (idx ℓ x), ENNReal.ofReal ‖f y - f x‖) *
      (cvol n ℓ)⁻¹) atTop (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hf 1]
    with x hx
  have hδ : Tendsto (fun ℓ => mesh ℓ / 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_nhdsWithin_iff.1 tendsto_mesh).1.div_const 2,
      Eventually.of_forall fun ℓ => half_pos (mesh_pos ℓ)⟩
  have h := hx (fun ℓ => ctr ℓ (idx ℓ x)) (fun ℓ => mesh ℓ / 2) hδ
    (Eventually.of_forall fun ℓ => by
      rw [one_mul]; exact cell_subset_closedBall ℓ _ (mem_cell_idx ℓ x))
  have h' := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le) ?_
  intro ℓ
  have hBfin : volume (closedBall (ctr ℓ (idx ℓ x)) (mesh ℓ / 2)) ≠ ⊤ := by
    rw [volume_closedBall_ctr]; exact cvol_ne_top n ℓ
  have hint : IntegrableOn (fun y => ‖f y - f x‖) (closedBall (ctr ℓ (idx ℓ x)) (mesh ℓ / 2))
      volume :=
    ((hf.integrableOn_isCompact (isCompact_closedBall _ _)).sub (integrableOn_const hBfin)).norm
  dsimp only
  rw [ofReal_average hint (ae_of_all _ fun _ => norm_nonneg _), Measure.restrict_apply_univ,
    volume_closedBall_ctr, div_eq_mul_inv]
  gcongr
  exact cell_subset_closedBall ℓ _

/-! ## The combined distance -/

section Distance

variable (f : ℕ → Vec n → ℝ)

/-- The truncated discrepancy of the `s`-th function between `x` and `y`. -/
noncomputable def term (s : ℕ) (x y : Vec n) : ℝ≥0∞ := min 1 (ENNReal.ofReal ‖f s y - f s x‖)

/-- The combined discrepancy `D(x, y) = ∑ₛ 2⁻ˢ min 1 |f_s(y) - f_s(x)|`. -/
noncomputable def cdist (x y : Vec n) : ℝ≥0∞ := ∑' s, 2⁻¹ ^ s * term f s x y

/-- Mean of `D(x, ·)` over the level-`ℓ` cell containing `x`. -/
noncomputable def avg (ℓ : ℕ) (x : Vec n) : ℝ≥0∞ :=
  (∫⁻ y in cell ℓ (idx ℓ x), cdist f x y) * (cvol n ℓ)⁻¹

variable {f}

theorem tsum_inv_two_pow : ∑' s : ℕ, (2⁻¹ : ℝ≥0∞) ^ s = 2 := by
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

theorem measurable_term (hf : ∀ s, Measurable (f s)) (s : ℕ) :
    Measurable (Function.uncurry (term f s)) :=
  measurable_const.min (ENNReal.measurable_ofReal.comp
    (((hf s).comp measurable_snd).sub ((hf s).comp measurable_fst)).norm)

theorem measurable_cdist_comp (hf : ∀ s, Measurable (f s)) {α : Type*} [MeasurableSpace α]
    {u v : α → Vec n} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => cdist f (u a) (v a) := by
  unfold cdist term
  exact Measurable.tsum fun s => measurable_const.mul (measurable_const.min
    (ENNReal.measurable_ofReal.comp (((hf s).comp hv).sub ((hf s).comp hu)).norm))

theorem measurable_cdist (hf : ∀ s, Measurable (f s)) :
    Measurable (Function.uncurry (cdist f)) :=
  measurable_cdist_comp hf measurable_fst measurable_snd

theorem cdist_le_two (x y : Vec n) : cdist f x y ≤ 2 :=
  (ENNReal.tsum_le_tsum fun _ => mul_le_of_le_one_right' (min_le_left _ _)).trans
    tsum_inv_two_pow.le

theorem term_le_cdist (s : ℕ) (x y : Vec n) : 2⁻¹ ^ s * term f s x y ≤ cdist f x y :=
  ENNReal.le_tsum (f := fun s => 2⁻¹ ^ s * term f s x y) s

theorem measurable_avg (hf : ∀ s, Measurable (f s)) (ℓ : ℕ) : Measurable (avg f ℓ) := by
  have hS : MeasurableSet {p : Vec n × Vec n | idx ℓ p.2 = idx ℓ p.1} := by
    have : {p : Vec n × Vec n | idx ℓ p.2 = idx ℓ p.1} = ⋃ z, cell ℓ z ×ˢ cell ℓ z := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, mem_prod, cell]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨z, h1, h2⟩ => h2.trans h1.symm⟩
    rw [this]
    exact MeasurableSet.iUnion fun z => (measurableSet_cell ℓ z).prod (measurableSet_cell ℓ z)
  have heq : avg f ℓ = fun x =>
      (∫⁻ y, {p : Vec n × Vec n | idx ℓ p.2 = idx ℓ p.1}.indicator
        (Function.uncurry (cdist f)) (x, y)) * (cvol n ℓ)⁻¹ := by
    funext x
    rw [avg, ← lintegral_indicator (measurableSet_cell ℓ _)]
    rfl
  rw [heq]
  exact (((measurable_cdist hf).indicator hS).lintegral_prod_right').mul_const _

theorem avg_le_two (ℓ : ℕ) (x : Vec n) : avg f ℓ x ≤ 2 := by
  calc avg f ℓ x ≤ (∫⁻ _ in cell ℓ (idx ℓ x), (2 : ℝ≥0∞)) * (cvol n ℓ)⁻¹ := by
        rw [avg]; gcongr with y; exact cdist_le_two x y
    _ = 2 := by
        rw [setLIntegral_const, volume_cell, mul_assoc,
          ENNReal.mul_inv_cancel (cvol_ne_zero n ℓ) (cvol_ne_top n ℓ), mul_one]

/-- A series with geometric weights of terms bounded by `1` and tending to `0` tends to `0`. -/
theorem tendsto_tsum_geom_zero {a : ℕ → ℕ → ℝ≥0∞} (hle : ∀ s ℓ, a s ℓ ≤ 1)
    (h : ∀ s, Tendsto (a s) atTop (𝓝 0)) :
    Tendsto (fun ℓ => ∑' s, 2⁻¹ ^ s * a s ℓ) atTop (𝓝 0) := by
  have := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := fun ℓ s => 2⁻¹ ^ s * a s ℓ) (f := fun _ => 0) (fun s => 2⁻¹ ^ s)
    (fun _ => measurable_of_countable _)
    (fun ℓ => ae_of_all _ fun s => mul_le_of_le_one_right' (hle s ℓ))
    (by rw [lintegral_count, tsum_inv_two_pow]; exact ENNReal.ofNat_ne_top)
    (ae_of_all _ fun s => by
      simpa using ENNReal.Tendsto.const_mul (h s) (Or.inr (ENNReal.pow_ne_top
        (ENNReal.inv_ne_top.2 two_ne_zero))))
  simpa [lintegral_count] using this

/-- Lebesgue differentiation for the combined discrepancy. -/
theorem ae_tendsto_avg (hf : ∀ s, Measurable (f s)) (hfi : ∀ s, LocallyIntegrable (f s) volume) :
    ∀ᵐ x, Tendsto (fun ℓ => avg f ℓ x) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.2 fun s => ae_tendsto_cell_lintegral (hfi s)] with x hx
  have hmt : ∀ s, Measurable fun y => term f s x y := fun s =>
    (measurable_term hf s).comp (measurable_const.prodMk measurable_id)
  have heq : ∀ ℓ, avg f ℓ x = ∑' s, 2⁻¹ ^ s *
      ((∫⁻ y in cell ℓ (idx ℓ x), term f s x y) * (cvol n ℓ)⁻¹) := by
    intro ℓ
    rw [avg]
    unfold cdist
    rw [lintegral_tsum fun s => ((hmt s).const_mul _).aemeasurable,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun s => ?_
    rw [lintegral_const_mul _ (hmt s), mul_assoc]
  simp_rw [heq]
  refine tendsto_tsum_geom_zero (fun s ℓ => ?_) (fun s => ?_)
  · calc (∫⁻ y in cell ℓ (idx ℓ x), term f s x y) * (cvol n ℓ)⁻¹
          ≤ (∫⁻ _ in cell ℓ (idx ℓ x), (1 : ℝ≥0∞)) * (cvol n ℓ)⁻¹ := by
            gcongr with y; exact min_le_left _ _
      _ = 1 := by
          rw [setLIntegral_const, volume_cell, one_mul,
            ENNReal.mul_inv_cancel (cvol_ne_zero n ℓ) (cvol_ne_top n ℓ)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hx s)
      (fun _ => zero_le) (fun ℓ => ?_)
    dsimp only
    gcongr with y
    exact min_le_right _ _

/-- The integral over `Ω` of the cell means tends to `0`. -/
theorem tendsto_lintegral_avg (hf : ∀ s, Measurable (f s))
    (hfi : ∀ s, LocallyIntegrable (f s) volume) {Ω : Set (Vec n)} (hΩfin : volume Ω ≠ ⊤) :
    Tendsto (fun ℓ => ∫⁻ x in Ω, avg f ℓ x) atTop (𝓝 0) := by
  have := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict Ω) (f := fun _ => 0)
    (fun _ => 2) (measurable_avg hf) (fun ℓ => ae_of_all _ (avg_le_two ℓ))
    (by rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hΩfin)
    (ae_restrict_of_ae (ae_tendsto_avg hf hfi))
  simpa using this

/-! ## Selection of the points -/

/-- In a cell whose closure lies in `Ω`, there is a point of the open cell, outside any given
`volume.restrict Ω`-null set, at which `∫_C D(x, y) dx` is at most `∫_C avg`. -/
theorem exists_good_point (hf : ∀ s, Measurable (f s)) {Ω : Set (Vec n)} (hΩm : MeasurableSet Ω)
    {ℓ : ℕ} {z : Fin n → ℤ} (hz : ccell ℓ z ⊆ Ω) {G : Set (Vec n)}
    (hG : ∀ᵐ x ∂volume.restrict Ω, x ∈ G) :
    ∃ y, y ∈ openBox (lo ℓ z) (hi ℓ z) ∧ y ∈ G ∧
      ∫⁻ x in cell ℓ z, cdist f x y ≤ ∫⁻ x in cell ℓ z, avg f ℓ x := by
  have hCm := measurableSet_cell ℓ z
  have hμ : volume.restrict (cell ℓ z) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, volume_cell]; exact cvol_ne_zero n ℓ
  have hG0 : volume (Gᶜ ∩ Ω) = 0 := by
    rw [ae_iff, Measure.restrict_apply' hΩm] at hG; exact hG
  have hN : volume.restrict (cell ℓ z) ((openBox (lo ℓ z) (hi ℓ z))ᶜ ∪ Gᶜ) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.restrict_apply' hCm, inter_comm, ← sdiff_eq]; exact volume_cell_diff ℓ z
    · rw [Measure.restrict_apply' hCm]
      exact measure_mono_null (inter_subset_inter_right _ ((cell_subset_ccell ℓ z).trans hz)) hG0
  have hsw : Measurable (Function.uncurry fun y x => cdist f x y) :=
    measurable_cdist_comp hf measurable_snd measurable_fst
  have hFm : AEMeasurable (fun y => ∫⁻ x in cell ℓ z, cdist f x y) (volume.restrict (cell ℓ z)) :=
    hsw.lintegral_prod_right'.aemeasurable
  have : IsFiniteMeasure (volume.restrict (cell ℓ z)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_cell]; exact (cvol_ne_top n ℓ).lt_top⟩
  obtain ⟨y, hyN, hy⟩ := exists_notMem_null_le_laverage hμ hFm hN
  simp only [mem_union, mem_compl_iff, not_or, not_not] at hyN
  refine ⟨y, hyN.1, hyN.2, hy.trans (le_of_eq ?_)⟩
  rw [laverage_eq, Measure.restrict_apply_univ, volume_cell,
    lintegral_lintegral_swap hsw.aemeasurable, div_eq_mul_inv,
    ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (cvol_ne_zero n ℓ))]
  refine setLIntegral_congr_fun hCm fun x hx => ?_
  have hx' : idx ℓ x = z := hx
  simp only [avg, hx']

/-! ## The error functions and the extraction of a subsequence -/

/-- The error at level `ℓ` of the selection `pt`. -/
noncomputable def err (f : ℕ → Vec n → ℝ) (K : ℕ → Finset (Fin n → ℤ))
    (pt : ℕ → (Fin n → ℤ) → Vec n) (ℓ : ℕ) (x : Vec n) : ℝ≥0∞ :=
  ∑ z ∈ K ℓ, (cell ℓ z).indicator (fun x => cdist f x (pt ℓ z)) x

theorem measurable_err (hf : ∀ s, Measurable (f s)) (K : ℕ → Finset (Fin n → ℤ))
    (pt : ℕ → (Fin n → ℤ) → Vec n) (ℓ : ℕ) : Measurable (err f K pt ℓ) :=
  Finset.measurable_sum _ fun z _ =>
    (measurable_cdist_comp hf measurable_id measurable_const).indicator
      (measurableSet_cell ℓ z)

theorem err_eq {K : ℕ → Finset (Fin n → ℤ)} {pt : ℕ → (Fin n → ℤ) → Vec n} {ℓ : ℕ} {x : Vec n}
    (hx : idx ℓ x ∈ K ℓ) : err f K pt ℓ x = cdist f x (pt ℓ (idx ℓ x)) := by
  rw [err, Finset.sum_eq_single (idx ℓ x)]
  · exact indicator_of_mem (mem_cell_idx ℓ x) _
  · intro z _ hz
    exact indicator_of_notMem (fun h => hz h.symm) _
  · exact fun h => absurd hx h

theorem lintegral_err_le {Ω : Set (Vec n)} {K : ℕ → Finset (Fin n → ℤ)}
    {pt : ℕ → (Fin n → ℤ) → Vec n} (hf : ∀ s, Measurable (f s)) (ℓ : ℕ)
    (hK : ∀ z ∈ K ℓ, cell ℓ z ⊆ Ω)
    (hpt : ∀ z ∈ K ℓ, ∫⁻ x in cell ℓ z, cdist f x (pt ℓ z) ≤ ∫⁻ x in cell ℓ z, avg f ℓ x) :
    ∫⁻ x, err f K pt ℓ x ≤ ∫⁻ x in Ω, avg f ℓ x := by
  have hmeas : ∀ z, Measurable fun x => cdist f x (pt ℓ z) := fun z =>
    measurable_cdist_comp hf measurable_id measurable_const
  simp only [err]
  rw [lintegral_finsetSum _ fun z _ => (hmeas z).indicator (measurableSet_cell ℓ z)]
  simp_rw [lintegral_indicator (measurableSet_cell ℓ _)]
  calc ∑ z ∈ K ℓ, ∫⁻ x in cell ℓ z, cdist f x (pt ℓ z)
        ≤ ∑ z ∈ K ℓ, ∫⁻ x in cell ℓ z, avg f ℓ x := Finset.sum_le_sum hpt
    _ = ∫⁻ x in ⋃ z ∈ K ℓ, cell ℓ z, avg f ℓ x :=
        (lintegral_biUnion_finset (fun z _ z' _ h => Set.disjoint_left.2 fun x hx hx' =>
          h ((show idx ℓ x = z from hx).symm.trans hx')) (fun z _ => measurableSet_cell ℓ z)
          _).symm
    _ ≤ ∫⁻ x in Ω, avg f ℓ x := lintegral_mono_set (iUnion₂_subset hK)

end Distance

/-- A sequence of functions whose integrals tend to `0` has a subsequence converging to `0`
almost everywhere. -/
theorem exists_subseq_ae_tendsto_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : ℕ → α → ℝ≥0∞) (hu : ∀ ℓ, Measurable (u ℓ))
    (h : Tendsto (fun ℓ => ∫⁻ x, u ℓ x ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun j => u (φ j) x) atTop (𝓝 0) := by
  have hev : ∀ j, ∀ᶠ ℓ in atTop, ∫⁻ x, u ℓ x ∂μ ≤ 2⁻¹ ^ j := fun j =>
    h.eventually (ge_mem_nhds (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) j))
  obtain ⟨φ, hφ, hφle⟩ := extraction_forall_of_eventually hev
  refine ⟨φ, hφ, ?_⟩
  have hsum : ∫⁻ x, ∑' j, u (φ j) x ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun j => (hu _).aemeasurable]
    exact ne_top_of_le_ne_top (by rw [tsum_inv_two_pow]; exact ENNReal.ofNat_ne_top)
      (ENNReal.tsum_le_tsum hφle)
  filter_upwards [ae_lt_top (Measurable.tsum fun j => hu _) hsum] with x hx
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne

end CellApprox

/-! ## Assembly -/

open CellApprox in
/-- **Piecewise-constant approximation on grid cells** (indexed by finite sets of integer
vectors). For a bounded open `Ω`, countably many a.e.-measurable functions `g s` on `Ω` and a
property `P` holding a.e. on `Ω`, there are, for every level `ℓ`, finitely many pairwise
disjoint nondegenerate open boxes `openBox (a ℓ z) (b ℓ z)` (`z ∈ K ℓ`) with closures in `Ω`,
and points `y ℓ z` of these boxes where `P` holds, such that for a.e. `x ∈ Ω`: `x` lies in one of
the boxes of level `ℓ` for all large `ℓ`, and `g s (y ℓ z) → g s x` uniformly over the boxes
of level `ℓ` containing `x`, for every `s`. No boundedness of the `g s` is needed. -/
theorem exists_cell_approximation_finset {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (g : ℕ → Vec n → ℝ) (hgm : ∀ s, AEMeasurable (g s) (volume.restrict Ω))
    (P : Vec n → Prop) (hP : ∀ᵐ x ∂volume.restrict Ω, P x) :
    ∃ (K : ℕ → Finset (Fin n → ℤ)) (a b y : ℕ → (Fin n → ℤ) → Vec n),
      (∀ ℓ, ∀ z ∈ K ℓ, (∀ i, a ℓ z i < b ℓ z i) ∧
        (Set.univ.pi fun i => Icc (a ℓ z i) (b ℓ z i)) ⊆ Ω ∧
        y ℓ z ∈ openBox (a ℓ z) (b ℓ z) ∧ P (y ℓ z)) ∧
      (∀ ℓ, ∀ z ∈ K ℓ, ∀ z' ∈ K ℓ, z ≠ z' →
        Disjoint (openBox (a ℓ z) (b ℓ z)) (openBox (a ℓ z') (b ℓ z'))) ∧
      ∀ᵐ x ∂volume.restrict Ω,
        (∀ᶠ ℓ in atTop, ∃ z ∈ K ℓ, x ∈ openBox (a ℓ z) (b ℓ z)) ∧
        ∀ (s : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ ℓ in atTop, ∀ z ∈ K ℓ,
          x ∈ openBox (a ℓ z) (b ℓ z) → |g s (y ℓ z) - g s x| < ε := by
  -- bounded measurable modifications
  set gm : ℕ → Vec n → ℝ := fun s => (hgm s).mk (g s) with hgm_def
  set f : ℕ → Vec n → ℝ := fun s x => Real.arctan (gm s x) with hf_def
  have hf : ∀ s, Measurable (f s) := fun s =>
    Real.continuous_arctan.measurable.comp (hgm s).measurable_mk
  have hfi : ∀ s, LocallyIntegrable (f s) volume := fun s =>
    locallyIntegrable_iff.2 fun k hk => IntegrableOn.of_bound hk.measure_lt_top
      (hf s).aestronglyMeasurable (Real.pi / 2) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  -- the good set
  set G : Set (Vec n) := {x | P x ∧ ∀ s, gm s x = g s x} with hG_def
  have hG : ∀ᵐ x ∂volume.restrict Ω, x ∈ G := by
    filter_upwards [hP, ae_all_iff.2 fun s => (hgm s).ae_eq_mk] with x h1 h2
    exact ⟨h1, fun s => (h2 s).symm⟩
  -- selection of the points
  have hsel : ∀ ℓ z, z ∈ kept hΩb ℓ → ∃ y, y ∈ openBox (lo ℓ z) (hi ℓ z) ∧ y ∈ G ∧
      ∫⁻ x in cell ℓ z, cdist f x y ≤ ∫⁻ x in cell ℓ z, avg f ℓ x := fun ℓ z hz =>
    exists_good_point hf hΩ.measurableSet ((mem_kept hΩb).1 hz) hG
  choose! pt hpt using hsel
  -- the errors tend to zero in `L¹`
  have hΩfin : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hEint : Tendsto (fun ℓ => ∫⁻ x, err f (kept hΩb) pt ℓ x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_lintegral_avg hf hfi hΩfin) (fun _ => zero_le) fun ℓ =>
        lintegral_err_le hf ℓ
          (fun z hz => (cell_subset_ccell ℓ z).trans ((mem_kept hΩb).1 hz))
          (fun z hz => (hpt ℓ z hz).2.2)
  obtain ⟨φ, hφ, hφae⟩ := exists_subseq_ae_tendsto_zero _ (measurable_err hf _ pt) hEint
  refine ⟨fun j => kept hΩb (φ j), fun j => lo (φ j), fun j => hi (φ j), fun j => pt (φ j),
    fun j z hz => ⟨lo_lt_hi _ z, (mem_kept hΩb).1 hz, (hpt _ z hz).1, (hpt _ z hz).2.1.1⟩,
    fun j z _ z' _ h => disjoint_openBox_cell h, ?_⟩
  filter_upwards [ae_restrict_mem hΩ.measurableSet, hG, ae_restrict_of_ae ae_mem_openBox_idx,
    ae_restrict_of_ae hφae] with x hxΩ hxG hxgrid hxE
  have hkept : ∀ᶠ j in atTop, idx (φ j) x ∈ kept hΩb (φ j) :=
    hφ.tendsto_atTop.eventually (eventually_idx_mem_kept hΩ hΩb hxΩ)
  refine ⟨hkept.mono fun j hj => ⟨_, hj, hxgrid _⟩, fun s ε hε => ?_⟩
  -- convergence of the `s`-th discrepancy
  have h1 : Tendsto (fun j => term f s x (pt (φ j) (idx (φ j) x))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j => 2 ^ s * err f (kept hΩb) pt (φ j) x) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hxE (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hkept] with j hj
    rw [err_eq hj]
    calc term f s x (pt (φ j) (idx (φ j) x))
        = 2 ^ s * (2⁻¹ ^ s * term f s x (pt (φ j) (idx (φ j) x))) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ 2 ^ s * cdist f x (pt (φ j) (idx (φ j) x)) := by gcongr; exact term_le_cdist s _ _
  have h3 : Tendsto (fun j => f s (pt (φ j) (idx (φ j) x))) atTop (𝓝 (f s x)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (min δ 1) := ENNReal.ofReal_pos.2 (lt_min hδ one_pos)
    filter_upwards [h1.eventually (gt_mem_nhds hpos)] with j hj
    have hle : ENNReal.ofReal (min δ 1) ≤ 1 := ENNReal.ofReal_le_one.2 (min_le_right _ _)
    rw [term, min_lt_iff] at hj
    rcases hj with hj | hj
    · exact absurd (hj.trans_le hle) (lt_irrefl _)
    · rw [ENNReal.ofReal_lt_ofReal_iff (lt_min hδ one_pos)] at hj
      rw [dist_eq_norm]
      exact hj.trans_le (min_le_left _ _)
  have hcont : ContinuousAt Real.tan (f s x) :=
    Real.continuousOn_tan_Ioo.continuousAt (Ioo_mem_nhds (Real.neg_pi_div_two_lt_arctan _)
      (Real.arctan_lt_pi_div_two _))
  have h4 : Tendsto (fun j => g s (pt (φ j) (idx (φ j) x))) atTop (𝓝 (g s x)) := by
    have h5 := hcont.tendsto.comp h3
    rw [hf_def] at h5
    simp only [Function.comp_def, Real.tan_arctan] at h5
    rw [hxG.2 s] at h5
    refine h5.congr' ?_
    filter_upwards [hkept] with j hj
    exact (hpt _ _ hj).2.1.2 s
  filter_upwards [hkept, Metric.tendsto_nhds.1 h4 ε hε] with j hj hjε z _ hxz
  obtain rfl := mem_openBox_cell_iff hxz
  rw [Real.dist_eq] at hjε
  exact hjε

/-- **Piecewise-constant approximation on grid cells** (Theorem 1.1, (ii) ⇒ (i), Step 4
of the proof in `G_closure.tex`, up to (6.9), with Lusin/Scorza–Dragoni replaced by Lebesgue differentiation).
For a bounded open `Ω ⊆ ℝⁿ`, countably many a.e.-measurable functions `g s` on `Ω` and a
property `P` holding a.e. on `Ω`, there are, for every level `ℓ`, `R ℓ` pairwise disjoint
nondegenerate open boxes with closures in `Ω` and points `y ℓ r` of these boxes where `P`
holds, such that for a.e. `x ∈ Ω`, `x` lies in one of the boxes of level `ℓ` for all large `ℓ`,
and `g s (y ℓ r) → g s x` uniformly over the boxes of level `ℓ` containing `x`.
Neither `0 < n` nor any boundedness of the `g s` is needed. -/
theorem exists_cell_approximation {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (g : ℕ → Vec n → ℝ) (hgm : ∀ s, AEMeasurable (g s) (volume.restrict Ω))
    (P : Vec n → Prop) (hP : ∀ᵐ x ∂volume.restrict Ω, P x) :
    ∃ (R : ℕ → ℕ) (a b y : ℕ → ℕ → Vec n),
      (∀ ℓ, ∀ r < R ℓ, (∀ i, a ℓ r i < b ℓ r i) ∧ openBox (a ℓ r) (b ℓ r) ⊆ Ω ∧
        (Set.univ.pi fun i => Icc (a ℓ r i) (b ℓ r i)) ⊆ Ω ∧
        y ℓ r ∈ openBox (a ℓ r) (b ℓ r) ∧ P (y ℓ r)) ∧
      (∀ ℓ, ∀ r < R ℓ, ∀ r' < R ℓ, r ≠ r' →
        Disjoint (openBox (a ℓ r) (b ℓ r)) (openBox (a ℓ r') (b ℓ r'))) ∧
      ∀ᵐ x ∂volume.restrict Ω,
        (∀ᶠ ℓ in atTop, ∃ r < R ℓ, x ∈ openBox (a ℓ r) (b ℓ r)) ∧
        ∀ (s : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ ℓ in atTop, ∀ r < R ℓ,
          x ∈ openBox (a ℓ r) (b ℓ r) → |g s (y ℓ r) - g s x| < ε := by
  obtain ⟨K, a, b, y, h1, h2, h3⟩ := exists_cell_approximation_finset hΩ hΩb g hgm P hP
  let w : ℕ → ℕ → (Fin n → ℤ) := fun ℓ r =>
    if h : r < (K ℓ).card then ((K ℓ).equivFin.symm ⟨r, h⟩ : Fin n → ℤ) else 0
  have hw : ∀ ℓ r (h : r < (K ℓ).card), w ℓ r = (K ℓ).equivFin.symm ⟨r, h⟩ :=
    fun ℓ r h => by simp only [w, h, ↓reduceDIte]
  have hwK : ∀ ℓ r, r < (K ℓ).card → w ℓ r ∈ K ℓ := fun ℓ r h => by
    rw [hw ℓ r h]; exact Subtype.property _
  have hwinj : ∀ ℓ r r', ∀ (h : r < (K ℓ).card) (h' : r' < (K ℓ).card), r ≠ r' →
      w ℓ r ≠ w ℓ r' := by
    intro ℓ r r' h h' hne heq
    rw [hw ℓ r h, hw ℓ r' h'] at heq
    exact hne (congrArg Fin.val ((K ℓ).equivFin.symm.injective (Subtype.ext heq)))
  have hwsurj : ∀ ℓ, ∀ z ∈ K ℓ, ∃ r < (K ℓ).card, w ℓ r = z := by
    intro ℓ z hz
    refine ⟨((K ℓ).equivFin ⟨z, hz⟩ : ℕ), ((K ℓ).equivFin ⟨z, hz⟩).isLt, ?_⟩
    rw [hw ℓ _ ((K ℓ).equivFin ⟨z, hz⟩).isLt]
    simp
  refine ⟨fun ℓ => (K ℓ).card, fun ℓ r => a ℓ (w ℓ r), fun ℓ r => b ℓ (w ℓ r),
    fun ℓ r => y ℓ (w ℓ r), fun ℓ r hr => ?_, fun ℓ r hr r' hr' hne =>
      h2 ℓ _ (hwK ℓ r hr) _ (hwK ℓ r' hr') (hwinj ℓ r r' hr hr' hne), ?_⟩
  · obtain ⟨hab, hcl, hy, hPy⟩ := h1 ℓ _ (hwK ℓ r hr)
    exact ⟨hab, fun x hx => hcl fun i _ => ⟨(hx i).1.le, (hx i).2.le⟩, hcl, hy, hPy⟩
  · filter_upwards [h3] with x hx
    refine ⟨hx.1.mono fun ℓ ⟨z, hz, hxz⟩ => ?_, fun s ε hε => (hx.2 s ε hε).mono
      fun ℓ h r hr hxr => h _ (hwK ℓ r hr) hxr⟩
    obtain ⟨r, hr, rfl⟩ := hwsurj ℓ z hz
    exact ⟨r, hr, hxz⟩

end GClosure.Registry
