module

public import GClosure.Homogenization.VariationalModel
public import GClosure.Foundations.PeriodicSobolev
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

@[expose] public section

/-!
# Periodic Rescaling, Carathéodory Measurability, and Smooth Periodic Mollification

This module generalizes the periodic Sobolev infrastructure from $\mathbb{R}^2$ to arbitrary
dimension $n \ge 1$ and arbitrary exponent $1 \le p < \infty$, providing the foundation for
**Theorem 2.1** (`Registry.homogenization_continuity`):

1. **$n$-Dimensional Multi-Cell Periodic Tiling (`periodicBoxN`, `supercellHalfOpenN`)**:
   - Integer lattice shifts `intShiftVecN L m` for $m : \mathrm{Fin}\,n \to \mathbb{Z}$.
   - Pointwise tiling of $[-N L, (N+1) L)^n$ by $(2 N + 1)^n$ shifted copies of $[0, L)^n$
     via `Finset.prod_univ_sum`.
   - Local integrability, $L^p$ bounds on arbitrary boxes and balls, test-function folding, and
     weak-$L^2$ preservation of `HasWeakGradientOn Set.univ` in arbitrary dimension $n$.
2. **Smart Constructors and Rescaling for `PeriodicCorrector m n p L`**:
   - `PeriodicCorrector.ofCellMemLp`: builds a `PeriodicCorrector` from $L$-periodic maps in
     $L^p((0, L)^n)$ with global weak gradient.
   - `PeriodicCorrector.rescaleToUnit` and `PeriodicCorrector.unscaleFromUnit`: the homogenization
     rescaling $\Psi(y) := L^{-1} \varphi(L y)$ between $L Q$ and $Q = (0, 1)^n$, together with
     the rescaled energy identity `supercellEnergy_eq_unit_lintegral`.
3. **Carathéodory Measurability and Vitali Energy Convergence**:
   - `PeriodicDensity.aemeasurable_comp`: proves via `SimpleFunc.approxOn` that composing a
     Carathéodory density `f : PeriodicDensity m n` with an a.e.-measurable matrix field is
     `AEMeasurable`.
   - `PeriodicCorrector.exists_smooth_unit_approx`: proves via periodic mollification and
     `tendsto_Lp_finite_of_tendsto_ae` (Vitali convergence) that any unit-cell corrector can be
     replaced by a smooth $1$-periodic corrector whose energy on $L \cdot y$ is arbitrarily close.
-/

open MeasureTheory Set Filter Topology Metric GClosure.Foundations GClosure.Homogenization
open scoped ENNReal NNReal Matrix Pointwise Convolution

namespace GClosure.Homogenization.Variational

/-! ## 1. $n$-Dimensional Integer Lattice Shifts and Multi-Cell Box Tiling -/

/-- Integer lattice shift vector $m L \in \mathbb{R}^n$ for $m : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
noncomputable def intShiftVecN {n : ℕ} (L : ℕ) (m : Fin n → ℤ) : Vec n :=
  fun i => (m i : ℝ) * (L : ℝ)

@[simp] lemma intShiftVecN_apply {n : ℕ} (L : ℕ) (m : Fin n → ℤ) (i : Fin n) :
    intShiftVecN L m i = (m i : ℝ) * (L : ℝ) := rfl

lemma intShiftVecN_eq_sum_single {n : ℕ} (L : ℕ) (m : Fin n → ℤ) :
    intShiftVecN L m = ∑ i : Fin n, Pi.single i ((m i : ℝ) * (L : ℝ)) := by
  ext j
  simp [intShiftVecN, Finset.sum_apply, Pi.single_apply]

/-- An $L$-periodic function on $\mathbb{R}^n$ is invariant under all integer lattice shifts
`intShiftVecN L m`. -/
theorem _root_.GClosure.Foundations.IsPeriodicOnSupercell.add_intShiftVecN
    {n : ℕ} {α : Type*} {L : ℕ} {F : Vec n → α}
    (hF : IsPeriodicOnSupercell L F) (x : Vec n) (m : Fin n → ℤ) :
    F (x + intShiftVecN L m) = F x := by
  rw [intShiftVecN_eq_sum_single]
  suffices ∀ s : Finset (Fin n),
      F (x + ∑ i ∈ s, Pi.single i ((m i : ℝ) * (L : ℝ))) = F x from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, ← add_assoc, add_right_comm x, hF.add_int_mul _ j (m j), ih]

/-- Coordinatewise reduction modulo $L$ into $[0, L)^n$. -/
noncomputable def modSupercellN (n L : ℕ) (x : Vec n) : Vec n :=
  fun i => modPeriod1D L (x i)

/-- Canonical $L$-periodic extension of $f : \mathrm{Vec}\,n \to \alpha$ from $[0, L)^n$ to $\mathbb{R}^n$. -/
noncomputable def periodizeSupercellN (n L : ℕ) {α : Type*} (f : Vec n → α) (x : Vec n) : α :=
  f (modSupercellN n L x)

theorem isPeriodicOnSupercell_periodizeSupercellN {n L : ℕ} (hL : 1 ≤ L)
    {α : Type*} (f : Vec n → α) :
    IsPeriodicOnSupercell L (periodizeSupercellN n L f) := by
  intro x i
  unfold periodizeSupercellN modSupercellN
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simp [modPeriod1D_add_nat hL]
  · simp [hj]

/-- The half-open multi-cell box $[-N L, (N+1) L)^n \subset \mathbb{R}^n$. -/
def periodicBoxN (n L N : ℕ) : Set (Vec n) :=
  Set.pi Set.univ (fun _ : Fin n => Set.Ico (-(N : ℝ) * (L : ℝ)) (((N : ℝ) + 1) * (L : ℝ)))

/-- The half-open single cell $[0, L)^n \subset \mathbb{R}^n$. -/
def supercellHalfOpenN (n L : ℕ) : Set (Vec n) :=
  Set.pi Set.univ (fun _ : Fin n => Set.Ico (0 : ℝ) (L : ℝ))

lemma measurableSet_periodicBoxN (n L N : ℕ) : MeasurableSet (periodicBoxN n L N) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

lemma measurableSet_supercellHalfOpenN (n L : ℕ) : MeasurableSet (supercellHalfOpenN n L) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem periodizeSupercellN_eq_on_supercellHalfOpenN (n L : ℕ) {α : Type*} (f : Vec n → α)
    {x : Vec n} (hx : x ∈ supercellHalfOpenN n L) :
    periodizeSupercellN n L f x = f x := by
  unfold periodizeSupercellN modSupercellN
  congr 1
  ext i
  exact modPeriod1D_eq_self (hx i (Set.mem_univ i))

theorem periodizeSupercellN_eq_on_cube (n L : ℕ) {α : Type*} (f : Vec n → α)
    {x : Vec n} (hx : x ∈ cube n L) :
    periodizeSupercellN n L f x = f x := by
  apply periodizeSupercellN_eq_on_supercellHalfOpenN n L f
  intro i _
  exact ⟨(hx i).1.le, (hx i).2⟩

theorem periodizeSupercellN_eq_self {n L : ℕ} {α : Type*} {F : Vec n → α}
    (hF : IsPeriodicOnSupercell L F) (x : Vec n) :
    periodizeSupercellN n L F x = F x := by
  unfold periodizeSupercellN
  let m : Fin n → ℤ := fun i => Int.floor (x i / (L : ℝ))
  have hx : modSupercellN n L x + intShiftVecN L m = x := by
    ext i
    change modPeriod1D L (x i) + (m i : ℝ) * (L : ℝ) = x i
    simp only [modPeriod1D, m]
    ring
  have hper := hF.add_intShiftVecN (modSupercellN n L x) m
  rw [hx] at hper
  exact hper.symm

lemma finite_volume_supercellOpen (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    volume (supercellOpen n L) ≠ ⊤ := by
  rw [volume_supercellOpen n hL]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma finite_volume_cube (n L : ℕ) : volume (cube n L) ≠ ⊤ :=
  finite_volume_supercellOpen n (Nat.cast_nonneg L)

lemma finite_volume_unitCube (n : ℕ) : volume (cube n 1) ≠ ⊤ :=
  finite_volume_supercellOpen n zero_le_one

lemma finite_volume_periodicBoxN (n L N : ℕ) : volume (periodicBoxN n L N) ≠ ⊤ := by
  change Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) (periodicBoxN n L N) ≠ ⊤
  unfold periodicBoxN
  rw [Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Ico]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- The half-open supercell $[0, L)^n$ and the open supercell $(0, L)^n$ are a.e. equal. -/
lemma supercellHalfOpenN_ae_eq_cube (n L : ℕ) :
    supercellHalfOpenN n L =ᵐ[volume] cube n L := by
  have hsub : cube n L ⊆ supercellHalfOpenN n L := by
    intro x hx i _
    exact ⟨(hx i).1.le, (hx i).2⟩
  have hvol_eq : volume (supercellHalfOpenN n L) = volume (cube n L) := by
    rw [volume_supercellOpen n (Nat.cast_nonneg L)]
    change Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) (supercellHalfOpenN n L) =
      (ENNReal.ofReal (L : ℝ)) ^ n
    unfold supercellHalfOpenN
    rw [Measure.pi_pi]
    simp [Real.volume_Ico]
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [measure_sdiff hsub (measurableSet_supercellOpen n L).nullMeasurableSet
      (finite_volume_cube n L), hvol_eq, tsub_self]
  · rw [sdiff_eq_empty.mpr hsub, measure_empty]

/-- The finite index set $\{-N, \dots, N\}^n$ of integer cell shifts in $\mathbb{R}^n$. -/
def cellIndexFinsetN (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ))

/-- Indicator of a product box equals the product of coordinate indicators. -/
private lemma indicator_univ_pi_const_one {n : ℕ} (A : Fin n → Set ℝ) (x : Vec n) :
    (Set.pi Set.univ A).indicator (fun _ => (1 : ℝ)) x =
      ∏ i : Fin n, (A i).indicator (fun _ => (1 : ℝ)) (x i) := by
  by_cases hx : x ∈ Set.pi Set.univ A
  · rw [Set.indicator_of_mem hx, Finset.prod_eq_one]
    intro i _
    exact Set.indicator_of_mem (hx i (Set.mem_univ i)) _
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

/-- Pointwise $n$-dimensional tiling identity: for any $H : \mathrm{Vec}\,n \to \mathbb{R}$,
$\mathbf{1}_{[-N L, (N+1) L)^n} H$ is the sum over $m \in \{-N, \dots, N\}^n$ of the shifted
single-cell pieces $\mathbf{1}_{[0, L)^n}(x - m L) H(x)$. -/
theorem indicator_periodicBoxN_eq_sum {n L : ℕ} (hL : 1 ≤ L) (N : ℕ)
    (H : Vec n → ℝ) (x : Vec n) :
    (periodicBoxN n L N).indicator H x =
      ∑ m ∈ cellIndexFinsetN n N,
        (supercellHalfOpenN n L).indicator (fun y => H (y + intShiftVecN L m))
          (x - intShiftVecN L m) := by
  let I : Set ℝ := Set.Ico (-(N : ℝ) * (L : ℝ)) (((N : ℝ) + 1) * (L : ℝ))
  have hbox_ind :
      (periodicBoxN n L N).indicator H x =
        H x * ∏ i : Fin n, I.indicator (fun _ => (1 : ℝ)) (x i) := by
    rw [← indicator_univ_pi_const_one (fun _ => I) x]
    change (Set.pi Set.univ (fun _ => I)).indicator H x = _
    by_cases hx : x ∈ Set.pi Set.univ (fun _ => I) <;> simp [hx]
  have h1D : ∀ i : Fin n,
      I.indicator (fun _ => (1 : ℝ)) (x i) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), cellIndicator1D L (x i - (k : ℝ) * (L : ℝ)) :=
    fun i => (sum_cellIndicator1D_eq_indicator_Ico hL N (x i)).symm
  rw [hbox_ind]
  simp_rw [h1D]
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod :
      (∏ i : Fin n, cellIndicator1D L (x i - (m i : ℝ) * (L : ℝ))) =
        (supercellHalfOpenN n L).indicator (fun _ => (1 : ℝ)) (x - intShiftVecN L m) := by
    unfold supercellHalfOpenN cellIndicator1D
    rw [indicator_univ_pi_const_one]
    rfl
  rw [hprod]
  by_cases hc : x - intShiftVecN L m ∈ supercellHalfOpenN n L
  · simp [hc, sub_add_cancel]
  · simp [hc]

/-- If $F$ is $L$-periodic and integrable on $(0, L)^n$, and $\eta$ is bounded and measurable,
then $F \cdot \eta$ is integrable on `periodicBoxN n L N` and its integral folds onto $(0, L)^n$. -/
theorem integrableOn_and_setIntegral_periodicBoxN_mul {n L : ℕ} (hL : 1 ≤ L) (N : ℕ)
    {F η : Vec n → ℝ}
    (hF_int : IntegrableOn F (cube n L) volume)
    (hF_per : IsPeriodicOnSupercell L F)
    (hη_meas : Measurable η) {C : ℝ} (hη_bdd : ∀ x, ‖η x‖ ≤ C) :
    IntegrableOn (fun x => F x * η x) (periodicBoxN n L N) volume ∧
      (∫ x in periodicBoxN n L N, F x * η x) =
        ∫ y in cube n L,
          F y * (∑ m ∈ cellIndexFinsetN n N, η (y + intShiftVecN L m)) := by
  have hF_half : IntegrableOn F (supercellHalfOpenN n L) volume :=
    (integrableOn_congr_set_ae (supercellHalfOpenN_ae_eq_cube n L)).mpr hF_int
  have hterm_cell : ∀ m : Fin n → ℤ,
      IntegrableOn (fun y => F y * η (y + intShiftVecN L m)) (supercellHalfOpenN n L) volume := by
    intro m
    have hη_shift : Measurable (fun y => η (y + intShiftVecN L m)) :=
      hη_meas.comp (measurable_id.add measurable_const)
    simpa [IntegrableOn, mul_comm] using
      hF_half.bdd_mul hη_shift.aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun y => hη_bdd (y + intShiftVecN L m))
  have hterm_open : ∀ m : Fin n → ℤ,
      IntegrableOn (fun y => F y * η (y + intShiftVecN L m)) (cube n L) volume := by
    intro m
    exact (integrableOn_congr_set_ae (supercellHalfOpenN_ae_eq_cube n L)).mp (hterm_cell m)
  let g : (Fin n → ℤ) → Vec n → ℝ := fun m x =>
    (supercellHalfOpenN n L).indicator (fun y => F y * η (y + intShiftVecN L m))
      (x - intShiftVecN L m)
  have hg_int : ∀ m : Fin n → ℤ, Integrable (g m) volume := by
    intro m
    exact ((hterm_cell m).integrable_indicator
      (measurableSet_supercellHalfOpenN n L)).comp_sub_right (intShiftVecN L m)
  have hbox_eq :
      (periodicBoxN n L N).indicator (fun x => F x * η x) =
        fun x => ∑ m ∈ cellIndexFinsetN n N, g m x := by
    funext x
    rw [indicator_periodicBoxN_eq_sum hL N (fun x => F x * η x) x]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [g]
    congr 1
    funext y
    rw [hF_per.add_intShiftVecN y m]
  have hbox_int : IntegrableOn (fun x => F x * η x) (periodicBoxN n L N) volume := by
    rw [← integrable_indicator_iff (measurableSet_periodicBoxN n L N), hbox_eq]
    exact integrable_finsetSum (cellIndexFinsetN n N) (fun m _ => hg_int m)
  refine ⟨hbox_int, ?_⟩
  rw [← integral_indicator (measurableSet_periodicBoxN n L N), hbox_eq,
    integral_finsetSum (cellIndexFinsetN n N) (fun m _ => hg_int m)]
  have hterm_int_eq : ∀ m ∈ cellIndexFinsetN n N,
      (∫ x, g m x) = ∫ y in cube n L, F y * η (y + intShiftVecN L m) := by
    intro m _
    dsimp [g]
    rw [integral_sub_right_eq_self
      ((supercellHalfOpenN n L).indicator (fun y => F y * η (y + intShiftVecN L m)))
      (intShiftVecN L m),
      integral_indicator (measurableSet_supercellHalfOpenN n L)]
    exact setIntegral_congr_set (supercellHalfOpenN_ae_eq_cube n L)
  rw [Finset.sum_congr rfl hterm_int_eq,
    ← integral_finsetSum (cellIndexFinsetN n N) (fun m _ => hterm_open m)]
  refine setIntegral_congr_fun (measurableSet_supercellOpen n L) fun y _ => ?_
  rw [Finset.mul_sum]

theorem integrableOn_and_setIntegral_periodicBoxN {n L : ℕ} (hL : 1 ≤ L) (N : ℕ)
    {F : Vec n → ℝ}
    (hF_int : IntegrableOn F (cube n L) volume)
    (hF_per : IsPeriodicOnSupercell L F) :
    IntegrableOn F (periodicBoxN n L N) volume ∧
      (∫ x in periodicBoxN n L N, F x) =
        ((cellIndexFinsetN n N).card : ℝ) * ∫ y in cube n L, F y := by
  have h := integrableOn_and_setIntegral_periodicBoxN_mul hL N (η := fun _ => (1 : ℝ))
    hF_int hF_per measurable_const (C := 1) (fun _ => by simp)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, integral_mul_const, mul_comm]

/-- Every `symmetricCube n R` is contained in `periodicBoxN n L N` for some $N$. -/
lemma exists_symmetricCube_subset_periodicBoxN {n L : ℕ} (hL : 1 ≤ L) (R : ℝ) :
    ∃ N : ℕ, symmetricCube n R ⊆ periodicBoxN n L N := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
  have hNR : R < (N : ℝ) := (le_max_left R 0).trans_lt hN
  refine ⟨N, ?_⟩
  intro x hx i _
  have hxi := hx i
  have hNL : (N : ℝ) ≤ (N : ℝ) * (L : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg N) hL1
  have hN1L : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) * (L : ℝ) :=
    le_mul_of_one_le_right (by positivity) hL1
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- Every compact set $K \subset \mathbb{R}^n$ is contained in `periodicBoxN n L N` for some $N$. -/
lemma exists_subset_periodicBoxN_of_isCompact {n L : ℕ} (hL : 1 ≤ L)
    {K : Set (Vec n)} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ periodicBoxN n L N := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_symmetricCube_subset_periodicBoxN (n := n) hL (R + 1)
  refine ⟨N, fun x hx => hN ?_⟩
  intro i
  have hxi : |x i| ≤ R := (norm_le_pi_norm x i).trans (hR x hx)
  rw [abs_le] at hxi
  exact ⟨by linarith, by linarith⟩

/-- An $L$-periodic function that is integrable on $(0, L)^n$ is locally integrable on $\mathbb{R}^n$. -/
theorem locallyIntegrable_of_isPeriodicOnSupercellN {n L : ℕ} (hL : 1 ≤ L)
    {F : Vec n → ℝ}
    (hF_int : IntegrableOn F (cube n L) volume)
    (hF_per : IsPeriodicOnSupercell L F) :
    LocallyIntegrable F volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨N, hKN⟩ := exists_subset_periodicBoxN_of_isCompact hL hK
  exact (integrableOn_and_setIntegral_periodicBoxN hL N hF_int hF_per).1.mono_set hKN

/-- Global test-function folding identity in $\mathbb{R}^n$. -/
theorem integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN
    {n L : ℕ} (hL : 1 ≤ L) (N : ℕ) {F η : Vec n → ℝ}
    (hF_int : IntegrableOn F (cube n L) volume)
    (hF_per : IsPeriodicOnSupercell L F)
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ periodicBoxN n L N) :
    (∫ x, F x * η x) =
      ∫ y in cube n L,
        F y * (∑ m ∈ cellIndexFinsetN n N, η (y + intShiftVecN L m)) := by
  obtain ⟨C, hC⟩ := (hη_supp.isCompact.image hη_cont).isBounded.exists_norm_le
  have hη_bdd : ∀ x, ‖η x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ tsupport η
    · exact (hC (η x) ⟨x, hx, rfl⟩).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right C 0
  have h := integrableOn_and_setIntegral_periodicBoxN_mul hL N hF_int hF_per
    hη_cont.measurable hη_bdd
  rw [← h.2, ← integral_indicator (measurableSet_periodicBoxN n L N)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ periodicBoxN n L N
  · simp [hx]
  · have hx_not : x ∉ tsupport η := fun hmem => hx (hη_sub hmem)
    simp [hx, image_eq_zero_of_notMem_tsupport hx_not]

/-- An $L$-periodic function in $L^p((0, L)^n)$ belongs to $L^p$ on every `periodicBoxN n L N`. -/
theorem memLp_periodicBoxN_of_isPeriodicOnSupercellN {n L : ℕ} (hL : 1 ≤ L) (N : ℕ)
    {p : ℝ≥0∞} {F : Vec n → ℝ}
    (hF_lp : MemLp F p (volume.restrict (cube n L)))
    (hF_per : IsPeriodicOnSupercell L F) :
    MemLp F p (volume.restrict (periodicBoxN n L N)) := by
  have hF_half : MemLp F p (volume.restrict (supercellHalfOpenN n L)) := by
    rwa [Measure.restrict_congr_set (supercellHalfOpenN_ae_eq_cube n L)]
  have hF_ind : MemLp ((supercellHalfOpenN n L).indicator F) p volume :=
    (memLp_indicator_iff_restrict (measurableSet_supercellHalfOpenN n L)).mpr hF_half
  let g : (Fin n → ℤ) → Vec n → ℝ := fun m x =>
    (supercellHalfOpenN n L).indicator F (x - intShiftVecN L m)
  have hg_lp : ∀ m : Fin n → ℤ, MemLp (g m) p volume := by
    intro m
    exact hF_ind.comp_measurePreserving (measurePreserving_sub_right volume (intShiftVecN L m))
  have hbox_eq : (periodicBoxN n L N).indicator F = fun x => ∑ m ∈ cellIndexFinsetN n N, g m x := by
    funext x
    rw [indicator_periodicBoxN_eq_sum hL N F x]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [g]
    congr 1
    funext y
    exact hF_per.add_intShiftVecN y m
  have hsum_lp : MemLp ((periodicBoxN n L N).indicator F) p volume := by
    rw [hbox_eq]
    exact memLp_finsetSum (cellIndexFinsetN n N) (fun m _ => hg_lp m)
  exact (memLp_indicator_iff_restrict (measurableSet_periodicBoxN n L N)).mp hsum_lp

/-- Weak-$L^2$ preservation of `HasWeakGradientOn Set.univ` in arbitrary dimension $n$. -/
theorem hasWeakGradientOn_univ_of_tendstoWeaklyL2OnN {n L : ℕ} (hL : 1 ≤ L)
    {u : ℕ → Vec n → ℝ} {D : ℕ → Vec n → Vec n}
    {u_inf : Vec n → ℝ} {D_inf : Vec n → Vec n}
    (hu_lp : ∀ k, MemLp (u k) 2 (volume.restrict (cube n L)))
    (hD_lp : ∀ k b, MemLp (fun x => D k x b) 2 (volume.restrict (cube n L)))
    (hu_per : ∀ k, IsPeriodicOnSupercell L (u k))
    (hD_per : ∀ k b, IsPeriodicOnSupercell L (fun x => D k x b))
    (hwg : ∀ k, HasWeakGradientOn Set.univ (u k) (D k))
    (hu_inf_lp : MemLp u_inf 2 (volume.restrict (cube n L)))
    (hD_inf_lp : ∀ b, MemLp (fun x => D_inf x b) 2 (volume.restrict (cube n L)))
    (hu_inf_per : IsPeriodicOnSupercell L u_inf)
    (hD_inf_per : ∀ b, IsPeriodicOnSupercell L (fun x => D_inf x b))
    (hu_weak : GClosure.Compactness.TendstoWeaklyL2On
      (volume.restrict (cube n L)) u u_inf)
    (hD_weak : ∀ b, GClosure.Compactness.TendstoWeaklyL2On
      (volume.restrict (cube n L))
      (fun k x => D k x b) (fun x => D_inf x b)) :
    HasWeakGradientOn Set.univ u_inf D_inf := by
  let : IsFiniteMeasure (volume.restrict (cube n L)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_cube n L)
  intro b φ hφ hφc _
  rw [setIntegral_univ, setIntegral_univ]
  obtain ⟨N, hN⟩ := exists_subset_periodicBoxN_of_isCompact hL hφc.isCompact
  have hdφ_cont : Continuous (fun x => (fderiv ℝ φ x) (basisVec b)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) (basisVec b)) :=
    hφc.fderiv_apply (𝕜 := ℝ) (basisVec b)
  have hdφ_sub : tsupport (fun x => (fderiv ℝ φ x) (basisVec b)) ⊆ periodicBoxN n L N :=
    (tsupport_fderiv_apply_subset ℝ (basisVec b)).trans hN
  let Ψ : Vec n → ℝ := fun y => ∑ m ∈ cellIndexFinsetN n N, φ (y + intShiftVecN L m)
  let Ψb : Vec n → ℝ := fun y =>
    ∑ m ∈ cellIndexFinsetN n N, (fderiv ℝ φ (y + intShiftVecN L m)) (basisVec b)
  have hΨ_cont : Continuous Ψ :=
    continuous_finsetSum _ fun m _ => hφ.continuous.comp (continuous_id.add continuous_const)
  have hΨb_cont : Continuous Ψb :=
    continuous_finsetSum _ fun m _ => hdφ_cont.comp (continuous_id.add continuous_const)
  have hK_cell : IsCompact (Set.Icc (0 : Vec n) (fun _ => (L : ℝ))) := isCompact_Icc
  have hcell_sub : cube n L ⊆ Set.Icc (0 : Vec n) (fun _ => (L : ℝ)) := by
    intro y hy
    exact ⟨fun i => (hy i).1.le, fun i => (hy i).2.le⟩
  have hΨ_lp : MemLp Ψ 2 (volume.restrict (cube n L)) := by
    obtain ⟨C, hC⟩ := (hK_cell.image hΨ_cont).isBounded.exists_norm_le
    exact MemLp.of_bound hΨ_cont.aestronglyMeasurable.restrict C
      ((ae_restrict_iff' (measurableSet_supercellOpen n L)).mpr
        (Filter.Eventually.of_forall fun y hy => hC (Ψ y) ⟨y, hcell_sub hy, rfl⟩))
  have hΨb_lp : MemLp Ψb 2 (volume.restrict (cube n L)) := by
    obtain ⟨C, hC⟩ := (hK_cell.image hΨb_cont).isBounded.exists_norm_le
    exact MemLp.of_bound hΨb_cont.aestronglyMeasurable.restrict C
      ((ae_restrict_iff' (measurableSet_supercellOpen n L)).mpr
        (Filter.Eventually.of_forall fun y hy => hC (Ψb y) ⟨y, hcell_sub hy, rfl⟩))
  have hk_id : ∀ k : ℕ,
      (∫ y in cube n L, u k y * Ψb y) =
        -(∫ y in cube n L, D k y b * Ψ y) := by
    intro k
    have hlhs := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN hL N
      ((hu_lp k).integrable one_le_two) (hu_per k) hdφ_cont hdφ_supp hdφ_sub
    have hrhs := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN hL N
      ((hD_lp k b).integrable one_le_two) (hD_per k b) hφ.continuous hφc hN
    have hwk := hwg k b φ hφ hφc (Set.subset_univ _)
    rw [setIntegral_univ, setIntegral_univ] at hwk
    rw [← hlhs, ← hrhs]
    exact hwk
  have hlhs_lim : Tendsto (fun k => ∫ y in cube n L, u k y * Ψb y)
      atTop (𝓝 (∫ y in cube n L, u_inf y * Ψb y)) :=
    hu_weak Ψb hΨb_lp
  have hrhs_lim' : Tendsto (fun k => -(∫ y in cube n L, D k y b * Ψ y))
      atTop (𝓝 (-(∫ y in cube n L, D_inf y b * Ψ y))) :=
    (hD_weak b Ψ hΨ_lp).neg
  have hcell_eq :
      (∫ y in cube n L, u_inf y * Ψb y) =
        -(∫ y in cube n L, D_inf y b * Ψ y) :=
    tendsto_nhds_unique (by simpa only [hk_id] using hlhs_lim) hrhs_lim'
  have hlhs_inf := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN hL N
    (hu_inf_lp.integrable one_le_two) hu_inf_per hdφ_cont hdφ_supp hdφ_sub
  have hrhs_inf := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBoxN hL N
    ((hD_inf_lp b).integrable one_le_two) (hD_inf_per b) hφ.continuous hφc hN
  rw [hlhs_inf, hrhs_inf]
  exact hcell_eq

/-! ## 2. Smart Constructors and Rescaling for `PeriodicCorrector m n p L` -/

/-- Build a `PeriodicCorrector m n p L` ($L \ge 1$) from $L$-periodic maps in $L^p((0, L)^n)$
with global weak gradient on $\mathbb{R}^n$. -/
noncomputable def PeriodicCorrector.ofCellMemLp {m n : ℕ} {p : ℝ≥0∞} {L : ℕ} (hL : 1 ≤ L)
    (value : Vec n → Vec m) (gradient : Vec n → Mat m n)
    (hper_val : ∀ x (i : Fin n), value (x + Pi.single i (L : ℝ)) = value x)
    (hper_grad : ∀ x (i : Fin n), gradient (x + Pi.single i (L : ℝ)) = gradient x)
    (hval_lp : ∀ a, MemLpOn (cube n L) p (fun x => value x a))
    (hgrad_lp : ∀ a i, MemLpOn (cube n L) p (fun x => gradient x a i))
    (hwg : ∀ a, HasWeakGradientOn univ (fun x => value x a) (fun x i => gradient x a i)) :
    PeriodicCorrector m n p L where
  value := value
  gradient := gradient
  periodic_value := hper_val
  periodic_gradient := hper_grad
  value_memLp_loc := fun R _ a => by
    obtain ⟨N, hN⟩ := exists_symmetricCube_subset_periodicBoxN (n := n) hL R
    exact memLpOn_mono hN (memLp_periodicBoxN_of_isPeriodicOnSupercellN hL N (hval_lp a)
      (fun x i => congrFun (hper_val x i) a))
  gradient_memLp_loc := fun R _ a i => by
    obtain ⟨N, hN⟩ := exists_symmetricCube_subset_periodicBoxN (n := n) hL R
    exact memLpOn_mono hN (memLp_periodicBoxN_of_isPeriodicOnSupercellN hL N (hgrad_lp a i)
      (fun x j => congrFun (congrFun (hper_grad x j) a) i))
  hasWeakGradient := hwg

theorem PeriodicCorrector.value_memLp_cube {m n : ℕ} {p : ℝ≥0∞} {L : ℕ}
    (φ : PeriodicCorrector m n p L) (a : Fin m) :
    MemLpOn (cube n L) p (fun x => φ.value x a) :=
  (φ.toSobolevMap a).memLp

theorem PeriodicCorrector.gradient_memLp_cube {m n : ℕ} {p : ℝ≥0∞} {L : ℕ}
    (φ : PeriodicCorrector m n p L) (a : Fin m) (i : Fin n) :
    MemLpOn (cube n L) p (fun x => φ.gradient x a i) :=
  (φ.toSobolevMap a).gradMemLp i

theorem PeriodicCorrector.value_locallyIntegrable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ} (hL : 1 ≤ L) (φ : PeriodicCorrector m n p L) (a : Fin m) :
    LocallyIntegrable (fun x => φ.value x a) volume := by
  let : IsFiniteMeasure (volume.restrict (cube n L)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_cube n L)
  exact locallyIntegrable_of_isPeriodicOnSupercellN hL
    ((φ.value_memLp_cube a).integrable Fact.out)
    (fun x i => congrFun (φ.periodic_value x i) a)

theorem PeriodicCorrector.gradient_locallyIntegrable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ} (hL : 1 ≤ L) (φ : PeriodicCorrector m n p L) (a : Fin m) (i : Fin n) :
    LocallyIntegrable (fun x => φ.gradient x a i) volume := by
  let : IsFiniteMeasure (volume.restrict (cube n L)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_cube n L)
  exact locallyIntegrable_of_isPeriodicOnSupercellN hL
    ((φ.gradient_memLp_cube a i).integrable Fact.out)
    (fun x j => congrFun (congrFun (φ.periodic_gradient x j) a) i)

/-- Scaling the unit cube $(0, 1)^n$ by $a > 0$ gives $(0, a)^n$. -/
lemma smul_unitCube_eq_supercellOpen (n : ℕ) {a : ℝ} (ha : 0 < a) :
    a • (cube n 1) = supercellOpen n a := by
  ext x
  simp only [Set.mem_smul_set, cube, supercellOpen, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hyi := hy i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_pos ha hyi.1, by nlinarith [hyi.2]⟩
  · intro hx
    refine ⟨a⁻¹ • x, fun i => ?_, smul_inv_smul₀ ha.ne' x⟩
    have hxi := hx i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_pos (inv_pos.mpr ha) hxi.1, (inv_mul_lt_iff₀ ha).mpr (by linarith [hxi.2])⟩

/-- Dilation invariance of global weak gradients on $\mathbb{R}^n$: if $u$ has weak gradient $D$
on `Set.univ`, then $y \mapsto a^{-1} u(a y)$ ($a > 0$) has weak gradient $y \mapsto D(a y)$
on `Set.univ`. -/
theorem HasWeakGradientOn.homogenizationRescale_univ {n : ℕ} {a : ℝ} (ha : 0 < a)
    {u : Vec n → ℝ} {D : Vec n → Vec n}
    (h : HasWeakGradientOn Set.univ u D) :
    HasWeakGradientOn Set.univ (fun x => a⁻¹ * u (a • x)) (fun x => D (a • x)) := by
  have huniv : a • (Set.univ : Set (Vec n)) = Set.univ := Set.smul_set_univ₀ ha.ne'
  intro i φ hφ hφ_supp _
  let ψ : Vec n → ℝ := fun y => φ (a⁻¹ • y)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_const_smul a⁻¹)
  have hψ_supp : HasCompactSupport ψ :=
    hφ_supp.comp_homeomorph (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))
  have hweak := h i ψ hψ_smooth hψ_supp (subset_univ _)
  have hderivψ : ∀ y : Vec n,
      (fderiv ℝ ψ y) (basisVec i) = a⁻¹ * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i) := by
    intro y
    have hd : fderiv ℝ (fun z : Vec n => φ (a⁻¹ • z)) y = a⁻¹ • fderiv ℝ φ (a⁻¹ • y) := by
      simpa [ψ] using (fderiv_comp_smul (𝕜 := ℝ) (f := φ) (x := y) a⁻¹)
    simpa [smul_eq_mul] using congrArg (fun L : Vec n →L[ℝ] ℝ => L (basisVec i)) hd
  have hweak_scaled :
      (∫ y, u y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i)) =
        -a * ∫ y, D y i * φ (a⁻¹ • y) := by
    rw [setIntegral_univ, setIntegral_univ] at hweak
    have hfun : (fun y => u y * (fderiv ℝ ψ y) (basisVec i)) =
        fun y => a⁻¹ * (u y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i)) := by
      funext y; rw [hderivψ y]; ring
    rw [hfun, integral_const_mul] at hweak
    have hmul := congrArg (fun t : ℝ => a * t) hweak
    dsimp only [ψ] at hmul
    have hcancel : a * (a⁻¹ * ∫ y, u y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i)) =
        ∫ y, u y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i) := by
      field_simp [ha.ne']
    linarith
  rw [setIntegral_univ, setIntegral_univ]
  have hchange_left :
      (∫ x, (a⁻¹ * u (a • x)) * (fderiv ℝ φ x) (basisVec i)) =
        (a ^ n)⁻¹ * a⁻¹ * ∫ y, u y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i) := by
    have h1 := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
      (μ := volume)
      (f := fun y : Vec n => (a⁻¹ * u y) * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i))
      (s := Set.univ) ha
    rw [huniv, setIntegral_univ, setIntegral_univ] at h1
    simp only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, smul_eq_mul,
      Module.finrank_fin_fun] at h1
    have h2 : (∫ y, (a⁻¹ * u y) * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i)) =
        a⁻¹ * ∫ y, u y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i) := by
      simp_rw [mul_assoc]
      exact integral_const_mul _ _
    rw [h1, h2, mul_assoc]
  have hchange_right :
      (∫ x, D (a • x) i * φ x) =
        (a ^ n)⁻¹ * ∫ y, D y i * φ (a⁻¹ • y) := by
    have h1 := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
      (μ := volume)
      (f := fun y : Vec n => D y i * φ (a⁻¹ • y))
      (s := Set.univ) ha
    rw [huniv, setIntegral_univ, setIntegral_univ] at h1
    simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, smul_eq_mul,
      Module.finrank_fin_fun] using h1
  rw [hchange_left, hchange_right, hweak_scaled]
  have hcancel : a⁻¹ * (-a * ∫ y, D y i * φ (a⁻¹ • y)) =
      -∫ y, D y i * φ (a⁻¹ • y) := by
    field_simp [ha.ne']
  linear_combination (a ^ n)⁻¹ * hcancel

/-- Precomposing an $L^p(a \cdot U)$ function with $x \mapsto a \cdot x$ ($a > 0$) gives an
$L^p(U)$ function. -/
lemma memLpOn_comp_smul {n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    {f : Vec n → ℝ} (hf : MemLpOn (a • U) p f) :
    MemLpOn U p (fun x => f (a • x)) := by
  have hmap := map_smul_volume_restrict (d := n) (a := a) ha U
  have hf_map : MemLp f p (Measure.map (fun x : Vec n => a • x) (volume.restrict U)) := by
    rw [hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact MemLp.comp_of_map hf_map (measurable_const_smul a).aemeasurable

/-- **Homogenization Rescaling to the Unit Torus (the rescaling $\varphi_k(x) = j_k^{-1} \Phi_k(j_k x)$ in the
proof of Lemma 3.1)**:
Rescales an $L$-periodic corrector $\varphi \in W^{1, p}_{\mathrm{per}}(L Q; \mathbb{R}^m)$
($L \ge 1$) to a $1$-periodic corrector $\Psi(y) := L^{-1} \varphi(L y) \in W^{1, p}_{\mathrm{per}}(Q; \mathbb{R}^m)$
with gradient $\nabla \Psi(y) = \nabla \varphi(L y)$. -/
noncomputable def PeriodicCorrector.rescaleToUnit {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ} (hL : 1 ≤ L) (φ : PeriodicCorrector m n p L) :
    PeriodicCorrector m n p 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  have hcube_eq : (L : ℝ) • (cube n (1 : ℕ)) = cube n L := by
    simpa [cube] using smul_unitCube_eq_supercellOpen n hLpos
  refine PeriodicCorrector.ofCellMemLp (le_refl 1)
    (fun x a => (L : ℝ)⁻¹ * φ.value ((L : ℝ) • x) a)
    (fun x a i => φ.gradient ((L : ℝ) • x) a i)
    (fun x i => ?_) (fun x i => ?_)
    (fun a => (memLpOn_comp_smul hLpos (hcube_eq.symm ▸ φ.value_memLp_cube a)).const_mul (L : ℝ)⁻¹)
    (fun a i => memLpOn_comp_smul hLpos (hcube_eq.symm ▸ φ.gradient_memLp_cube a i))
    (fun a => HasWeakGradientOn.homogenizationRescale_univ hLpos (φ.hasWeakGradient a))
  · ext a
    have hsmul : (L : ℝ) • (x + Pi.single i ((1 : ℕ) : ℝ)) = (L : ℝ) • x + Pi.single i (L : ℝ) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [mul_add]
      · simp [hj]
    rw [hsmul, φ.periodic_value]
  · ext a j
    have hsmul : (L : ℝ) • (x + Pi.single i ((1 : ℕ) : ℝ)) = (L : ℝ) • x + Pi.single i (L : ℝ) := by
      ext l
      by_cases hl : l = i
      · subst hl; simp [mul_add]
      · simp [hl]
    rw [hsmul, φ.periodic_gradient]

@[simp] theorem PeriodicCorrector.rescaleToUnit_value {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ} (hL : 1 ≤ L) (φ : PeriodicCorrector m n p L) (x : Vec n) (a : Fin m) :
    (φ.rescaleToUnit hL).value x a = (L : ℝ)⁻¹ * φ.value ((L : ℝ) • x) a := rfl

@[simp] theorem PeriodicCorrector.rescaleToUnit_gradient {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ} (hL : 1 ≤ L) (φ : PeriodicCorrector m n p L) (x : Vec n) :
    (φ.rescaleToUnit hL).gradient x = φ.gradient ((L : ℝ) • x) := rfl

/-- **Inverse Homogenization Rescaling from the Unit Torus to $L Q$**:
Unscales a $1$-periodic corrector $\Psi \in W^{1, p}_{\mathrm{per}}(Q; \mathbb{R}^m)$ back to
an $L$-periodic corrector $\varphi(x) := L \Psi(L^{-1} x) \in W^{1, p}_{\mathrm{per}}(L Q; \mathbb{R}^m)$
with gradient $\nabla \varphi(x) = \nabla \Psi(L^{-1} x)$. -/
noncomputable def PeriodicCorrector.unscaleFromUnit {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ} (hL : 1 ≤ L) (Ψ : PeriodicCorrector m n p 1) :
    PeriodicCorrector m n p L := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  have hLinv_pos : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.mpr hLpos
  have hcube_eq : (L : ℝ)⁻¹ • (cube n L) = cube n (1 : ℕ) := by
    ext y
    simp only [Set.mem_smul_set, cube, supercellOpen, Set.mem_ofPred_eq, Nat.cast_one]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      have hxi := hx i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_pos hLinv_pos hxi.1, (inv_mul_lt_iff₀ hLpos).mpr (by linarith [hxi.2])⟩
    · intro hy
      refine ⟨(L : ℝ) • y, fun i => ?_, inv_smul_smul₀ hLpos.ne' y⟩
      have hyi := hy i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_pos hLpos hyi.1, by nlinarith [hyi.2]⟩
  refine PeriodicCorrector.ofCellMemLp hL
    (fun x a => (L : ℝ) * Ψ.value ((L : ℝ)⁻¹ • x) a)
    (fun x a i => Ψ.gradient ((L : ℝ)⁻¹ • x) a i)
    (fun x i => ?_) (fun x i => ?_)
    (fun a => (memLpOn_comp_smul hLinv_pos (hcube_eq.symm ▸ Ψ.value_memLp_cube a)).const_mul (L : ℝ))
    (fun a i => memLpOn_comp_smul hLinv_pos (hcube_eq.symm ▸ Ψ.gradient_memLp_cube a i))
    (fun a => by
      simpa only [inv_inv] using
        HasWeakGradientOn.homogenizationRescale_univ hLinv_pos (Ψ.hasWeakGradient a))
  · ext a
    have hsmul : (L : ℝ)⁻¹ • (x + Pi.single i (L : ℝ)) =
        (L : ℝ)⁻¹ • x + Pi.single i ((1 : ℕ) : ℝ) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [mul_add, inv_mul_cancel₀ hLpos.ne']
      · simp [hj]
    rw [hsmul, Ψ.periodic_value]
  · ext a j
    have hsmul : (L : ℝ)⁻¹ • (x + Pi.single i (L : ℝ)) =
        (L : ℝ)⁻¹ • x + Pi.single i ((1 : ℕ) : ℝ) := by
      ext l
      by_cases hl : l = i
      · subst hl; simp [mul_add, inv_mul_cancel₀ hLpos.ne']
      · simp [hl]
    rw [hsmul, Ψ.periodic_gradient]

@[simp] theorem PeriodicCorrector.unscaleFromUnit_value {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ} (hL : 1 ≤ L) (Ψ : PeriodicCorrector m n p 1) (x : Vec n) (a : Fin m) :
    (Ψ.unscaleFromUnit hL).value x a = (L : ℝ) * Ψ.value ((L : ℝ)⁻¹ • x) a := rfl

@[simp] theorem PeriodicCorrector.unscaleFromUnit_gradient {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ} (hL : 1 ≤ L) (Ψ : PeriodicCorrector m n p 1) (x : Vec n) :
    (Ψ.unscaleFromUnit hL).gradient x = Ψ.gradient ((L : ℝ)⁻¹ • x) := rfl

/-- **Rescaled Supercell Energy Identity**:
For any $L \ge 1$ and any $\varphi \in W^{1, p}_{\mathrm{per}}(L Q; \mathbb{R}^m)$,
$$L^{-n} \int^-_{x \in L Q} f(x, \xi + \nabla\varphi(x))\,dx
  = \int^-_{y \in Q} f\bigl(L \cdot y, \xi + \nabla(\varphi.\mathrm{rescaleToUnit})(y)\bigr)\,dy.$$ -/
theorem supercellEnergy_eq_unit_lintegral {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : PeriodicDensity m n) {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n)
    (φ : PeriodicCorrector m n p L) :
    supercellEnergy f L ξ φ =
      ∫⁻ y in cube n 1,
        ENNReal.ofReal (f.toFun ((L : ℝ) • y) (ξ + (φ.rescaleToUnit hL).gradient y)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  have hcube_eq : (L : ℝ) • (cube n 1) = cube n L := by
    simpa [cube] using smul_unitCube_eq_supercellOpen n hLpos
  have hmap := map_smul_volume_restrict (d := n) (a := (L : ℝ)) hLpos (cube n 1)
  rw [hcube_eq] at hmap
  let e : Vec n ≃ᵐ Vec n := (Homeomorph.smulOfNeZero (L : ℝ) hLpos.ne').toMeasurableEquiv
  let g : Vec n → ℝ≥0∞ := fun x => ENNReal.ofReal (f.toFun x (ξ + φ.gradient x))
  have heq : (∫⁻ y in cube n 1, g (e y)) = ∫⁻ x, g x ∂(Measure.map e (volume.restrict (cube n 1))) :=
    (lintegral_map_equiv g e).symm
  have hmap' : Measure.map e (volume.restrict (cube n 1)) =
      ENNReal.ofReal (((L : ℝ) ^ n)⁻¹) • volume.restrict (cube n L) := hmap
  rw [hmap', lintegral_smul_measure] at heq
  have hinv : ENNReal.ofReal (((L : ℝ) ^ n)⁻¹) = (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ :=
    ENNReal.ofReal_inv_of_pos (pow_pos hLpos n)
  rw [hinv] at heq
  exact heq.symm

theorem supercellEnergy_unscaleFromUnit {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : PeriodicDensity m n) {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n)
    (Ψ : PeriodicCorrector m n p 1) :
    supercellEnergy f L ξ (Ψ.unscaleFromUnit hL) =
      ∫⁻ y in cube n 1,
        ENNReal.ofReal (f.toFun ((L : ℝ) • y) (ξ + Ψ.gradient y)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  rw [supercellEnergy_eq_unit_lintegral f hL ξ (Ψ.unscaleFromUnit hL)]
  congr 1 with y
  simp [smul_smul, inv_mul_cancel₀ hLpos.ne']

/-! ## 3. Carathéodory Measurability and Upper-Growth Integrability -/

/-- The Frobenius norm of a matrix is bounded by the sum of the absolute values of its entries. -/
lemma frobeniusNorm_le_sum_abs {m n : ℕ} (A : Mat m n) :
    frobeniusNorm A ≤ ∑ a : Fin m, ∑ i : Fin n, |A a i| := by
  unfold frobeniusNorm
  have hnn : 0 ≤ ∑ a : Fin m, ∑ i : Fin n, |A a i| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have hinner : ∀ a : Fin m,
      (∑ i : Fin n, (A a i) ^ 2) ≤ (∑ i : Fin n, |A a i|) ^ 2 := by
    intro a
    have hsq : (∑ i : Fin n, (A a i) ^ 2) = ∑ i : Fin n, |A a i| ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq_abs (A a i)).symm
    rw [hsq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (A a i)
  calc
    (∑ a : Fin m, ∑ i : Fin n, (A a i) ^ 2) ≤
        ∑ a : Fin m, (∑ i : Fin n, |A a i|) ^ 2 :=
      Finset.sum_le_sum fun a _ => hinner a
    _ ≤ (∑ a : Fin m, ∑ i : Fin n, |A a i|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun a _ =>
        Finset.sum_nonneg fun i _ => abs_nonneg (A a i)

lemma frobeniusNorm_nonneg {m n : ℕ} (A : Mat m n) : 0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

lemma quasiMeasurePreserving_restrict_volume {n : ℕ} (U : Set (Vec n)) :
    Measure.QuasiMeasurePreserving (id : Vec n → Vec n) (volume.restrict U) volume := by
  refine ⟨measurable_id, ?_⟩
  rw [Measure.map_id]
  exact Measure.restrict_le_self.absolutelyContinuous

/-- Any scaling $y \mapsto c \cdot y$ ($c > 0$) on $\mathbb{R}^n$ is quasi-measure-preserving for
Lebesgue measure. -/
lemma quasiMeasurePreserving_smul_of_pos (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Measure.QuasiMeasurePreserving (fun y : Vec n => c • y) volume volume := by
  refine ⟨measurable_const_smul c, ?_⟩
  have hmap := map_smul_volume_restrict (d := n) (a := c) hc Set.univ
  have huniv : c • (Set.univ : Set (Vec n)) = Set.univ := Set.smul_set_univ₀ hc.ne'
  rw [huniv, Measure.restrict_univ] at hmap
  rw [hmap]
  exact Measure.AbsolutelyContinuous.mk fun s _ hs => by simp [hs]

/-- **Carathéodory Measurability**:
For any `f : PeriodicDensity m n`, any quasi-measure-preserving map `s : Vec n → Vec n`
(such as `id` or `y ↦ c • y` for $c > 0$), any set $U \subseteq \mathbb{R}^n$, and any
a.e.-measurable matrix field $G : \mathrm{Vec}\,n \to \mathrm{Mat}\,m\,n$ on $U$, the composite
$x \mapsto f(s(x), G(x))$ is `AEMeasurable` on $U$. -/
theorem PeriodicDensity.aemeasurable_comp {m n : ℕ} (f : PeriodicDensity m n)
    {s : Vec n → Vec n} (hs : Measure.QuasiMeasurePreserving s volume volume)
    (U : Set (Vec n)) {G : Vec n → Mat m n}
    (hG : ∀ a i, AEMeasurable (fun x => G x a i) (volume.restrict U)) :
    AEMeasurable (fun x => f.toFun (s x) (G x)) (volume.restrict U) := by
  let μ := volume.restrict U
  have hs_μ : Measure.QuasiMeasurePreserving s μ volume :=
    hs.comp (quasiMeasurePreserving_restrict_volume U)
  have hG_mat : AEMeasurable (fun x : Vec n => (G x : Fin m → Fin n → ℝ)) μ :=
    AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun i => hG a i
  let G' : Vec n → (Fin m → Fin n → ℝ) := hG_mat.mk (fun x => G x)
  have hG'_meas : Measurable G' := hG_mat.measurable_mk
  have hG_ae : (fun x : Vec n => (G x : Fin m → Fin n → ℝ)) =ᵐ[μ] G' := hG_mat.ae_eq_mk
  let S : ℕ → SimpleFunc (Vec n) (Fin m → Fin n → ℝ) :=
    SimpleFunc.approxOn G' hG'_meas Set.univ 0 (Set.mem_univ 0)
  have hS_aemeas : ∀ k : ℕ, AEMeasurable (fun x => f.toFun (s x) (Matrix.of (S k x))) μ := by
    intro k
    have hsum : (fun x => f.toFun (s x) (Matrix.of (S k x))) =
        ∑ A ∈ (S k).range, ((S k) ⁻¹' {A}).indicator (fun y => f.toFun (s y) (Matrix.of A)) := by
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single (S k x)]
      · have hmem : x ∈ (S k) ⁻¹' {S k x} := Set.mem_preimage.mpr (Set.mem_singleton _)
        exact (Set.indicator_of_mem hmem (fun y => f.toFun (s y) (Matrix.of (S k x)))).symm
      · intro A _ hA_ne
        have hnot : x ∉ (S k) ⁻¹' {A} := fun hmem =>
          hA_ne (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hmem)).symm
        exact Set.indicator_of_notMem hnot (fun y => f.toFun (s y) (Matrix.of A))
      · intro hnot
        exact (hnot ((S k).mem_range_self x)).elim
    rw [hsum]
    refine Finset.aemeasurable_sum (S k).range fun A _ => ?_
    exact ((f.measurable_space (Matrix.of A)).comp_quasiMeasurePreserving hs_μ).indicator
      ((S k).measurableSet_fiber A)
  have hcont_ae : ∀ᵐ x ∂μ, Continuous (f.toFun (s x)) :=
    hs_μ.ae f.continuous_matrix
  have hlim_ae : ∀ᵐ x ∂μ,
      Tendsto (fun k => f.toFun (s x) (Matrix.of (S k x))) atTop
        (𝓝 (f.toFun (s x) (Matrix.of (G' x)))) := by
    filter_upwards [hcont_ae] with x hx
    have hcont' : Continuous (fun M : Fin m → Fin n → ℝ => f.toFun (s x) (Matrix.of M)) := hx
    exact (hcont'.tendsto (G' x)).comp
      (SimpleFunc.tendsto_approxOn hG'_meas (Set.mem_univ 0) (by simp))
  have hG'_aemeas : AEMeasurable (fun x => f.toFun (s x) (Matrix.of (G' x))) μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop hS_aemeas hlim_ae
  refine hG'_aemeas.congr ?_
  filter_upwards [hG_ae] with x hx
  have hmat : Matrix.of (G' x) = G x := by
    ext a i
    exact (congrFun (congrFun hx a) i).symm
  rw [hmat]

/-- Under `HasUpperPGrowth f p C` ($1 \le p < \infty$), any matrix field $G \in L^p(U; \mathrm{Mat}\,m\,n)$
on a finite-measure set $U$ produces an integrable energy $x \mapsto f(s(x), G(x))$ on $U$. -/
theorem PeriodicDensity.integrableOn_comp_of_memLp {m n : ℕ} (f : PeriodicDensity m n)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {C : ℝ} (hC : HasUpperPGrowth f p C)
    {s : Vec n → Vec n} (hs : Measure.QuasiMeasurePreserving s volume volume)
    {U : Set (Vec n)} (hU : volume U ≠ ⊤)
    {G : Vec n → Mat m n}
    (hG : ∀ a i, MemLp (fun x => G x a i) p (volume.restrict U)) :
    IntegrableOn (fun x => f.toFun (s x) (G x)) U volume := by
  let μ := volume.restrict U
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU
  have hs_μ : Measure.QuasiMeasurePreserving s μ volume :=
    hs.comp (quasiMeasurePreserving_restrict_volume U)
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let N : Vec n → ℝ := fun x => 1 + ∑ a : Fin m, ∑ i : Fin n, |G x a i|
  have hN_lp : MemLp N p μ :=
    (memLp_const (1 : ℝ)).add
      (memLp_finsetSum Finset.univ fun a _ =>
        memLp_finsetSum Finset.univ fun i _ => (hG a i).norm)
  have hNp_int : Integrable (fun x => ‖N x‖ ^ p.toReal) μ :=
    hN_lp.integrable_norm_rpow hp0 hp_top
  let C' : ℝ := 2 * max C 0
  have hdom : Integrable (fun x => C' * ‖N x‖ ^ p.toReal) μ := hNp_int.const_mul C'
  have hmeas : AEStronglyMeasurable (fun x => f.toFun (s x) (G x)) μ :=
    (f.aemeasurable_comp hs U fun a i => (hG a i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [hs_μ.ae f.nonneg, hs_μ.ae hC] with x hnn hup
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn (G x))]
  have h1_le_N : 1 ≤ N x := by
    dsimp [N]
    linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (G x a i)]
  have hN_pos : 0 ≤ N x := by linarith
  have hfrob_le : frobeniusNorm (G x) ≤ N x := by
    have h := frobeniusNorm_le_sum_abs (G x)
    dsimp [N]
    linarith
  have hpow_le : frobeniusNorm (G x) ^ p.toReal ≤ ‖N x‖ ^ p.toReal := by
    rw [Real.norm_eq_abs, abs_of_nonneg hN_pos]
    exact Real.rpow_le_rpow (frobeniusNorm_nonneg (G x)) hfrob_le hp_pos.le
  have h1_le_pow : 1 ≤ ‖N x‖ ^ p.toReal := by
    rw [Real.norm_eq_abs, abs_of_nonneg hN_pos]
    exact Real.one_le_rpow h1_le_N hp_pos.le
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have h1p : 0 ≤ 1 + frobeniusNorm (G x) ^ p.toReal :=
    add_nonneg zero_le_one (Real.rpow_nonneg (frobeniusNorm_nonneg _) _)
  calc
    f.toFun (s x) (G x) ≤ C * (1 + frobeniusNorm (G x) ^ p.toReal) := hup (G x)
    _ ≤ max C 0 * (1 + frobeniusNorm (G x) ^ p.toReal) := mul_le_mul_of_nonneg_right hC_le h1p
    _ ≤ max C 0 * (‖N x‖ ^ p.toReal + ‖N x‖ ^ p.toReal) :=
      mul_le_mul_of_nonneg_left (add_le_add h1_le_pow hpow_le) hC0
    _ = C' * ‖N x‖ ^ p.toReal := by dsimp [C']; ring

/-! ## 4. Vitali Convergence for Carathéodory Energies and Smooth $1$-Periodic Approximation -/

/-- If a sequence of scalar functions $N_k$ is `UnifIntegrable N_k p μ` ($1 \le p < \infty$),
then $|N_k|^p$ is `UnifIntegrable (fun k x => ‖N_k k x‖ ^ p.toReal) 1 μ`. -/
lemma unifIntegrable_norm_rpow_of_unifIntegrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {N : ℕ → α → ℝ} (hN_meas : ∀ k, AEStronglyMeasurable (N k) μ)
    (hui : UnifIntegrable N p μ) :
    UnifIntegrable (fun k x => ‖N k x‖ ^ p.toReal) 1 μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [unifIntegrable_iff] at hui ⊢
  intro ε hε
  by_cases hε_top : ε = ⊤
  · refine ⟨1, zero_lt_one, fun k s _ => by simp [hε_top]⟩
  have hε_rpow : 0 < ε ^ (1 / p.toReal) :=
    ENNReal.rpow_pos hε hε_top
  obtain ⟨δ, hδ, hδN⟩ := hui (ε ^ (1 / p.toReal)) hε_rpow
  refine ⟨δ, hδ, fun k s hs => ?_⟩
  have heq := eLpNorm_norm_rpow (N k) (p := 1) (μ := μ.restrict s)
    ((hN_meas k).mono_measure Measure.restrict_le_self) hp_pos
  simp only [one_mul, ENNReal.ofReal_toReal hp_top] at heq
  rw [heq]
  calc
    eLpNorm (N k) p (μ.restrict s) ^ p.toReal ≤
        (ε ^ (1 / p.toReal)) ^ p.toReal :=
      ENNReal.rpow_le_rpow (hδN k s hs) hp_pos.le
    _ = ε := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

/-- **Vitali Convergence for Carathéodory Energies**:
If $G_k \to G$ in $L^p(U; \mathrm{Mat}\,m\,n)$ ($1 \le p < \infty$, $\mathrm{vol}(U) < \infty$)
and `f : PeriodicDensity m n` satisfies `HasUpperPGrowth f p C`, then
$$\int_{x \in U} f(s(x), G_k(x))\,dx \to \int_{x \in U} f(s(x), G(x))\,dx.$$ -/
theorem PeriodicDensity.tendsto_integral_of_tendsto_eLpNorm {m n : ℕ} (f : PeriodicDensity m n)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {C : ℝ} (hC : HasUpperPGrowth f p C)
    {s : Vec n → Vec n} (hs : Measure.QuasiMeasurePreserving s volume volume)
    {U : Set (Vec n)} (hU : volume U ≠ ⊤)
    {GSeq : ℕ → Vec n → Mat m n} {G : Vec n → Mat m n}
    (hGSeq : ∀ k a i, MemLp (fun x => GSeq k x a i) p (volume.restrict U))
    (hG : ∀ a i, MemLp (fun x => G x a i) p (volume.restrict U))
    (hconv : ∀ a i, Tendsto (fun k => eLpNorm (fun x => GSeq k x a i - G x a i) p
      (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in U, f.toFun (s x) (GSeq k x)) atTop
      (𝓝 (∫ x in U, f.toFun (s x) (G x))) := by
  let μ := volume.restrict U
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU
  have hs_μ : Measure.QuasiMeasurePreserving s μ volume :=
    hs.comp (quasiMeasurePreserving_restrict_volume U)
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  -- Majorant sequence `NSeq k x = 1 + ∑ a, ∑ i, |GSeq k x a i|`
  let NSeq : ℕ → Vec n → ℝ := fun k x => 1 + ∑ a : Fin m, ∑ i : Fin n, |GSeq k x a i|
  have hNSeq_ui : UnifIntegrable NSeq p μ := by
    have h1 : UnifIntegrable (fun _ : ℕ => fun _ : Vec n => (1 : ℝ)) p μ :=
      unifIntegrable_const hp1 hp_top (memLp_const 1)
    have hsum : ∀ (S : Finset (Fin m × Fin n)),
        UnifIntegrable (fun k x => ∑ ai ∈ S, |GSeq k x ai.1 ai.2|) p μ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simpa using unifIntegrable_const hp1 hp_top (memLp_const (0 : ℝ))
      | @insert ai S hai ih =>
        have hai_ui : UnifIntegrable (fun k x => |GSeq k x ai.1 ai.2|) p μ := by
          apply unifIntegrable_of_tendsto_Lp hp1 hp_top
            (fun k => (hGSeq k ai.1 ai.2).norm) (hG ai.1 ai.2).norm
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv ai.1 ai.2)
            (fun _ => bot_le) (fun k => ?_)
          refine eLpNorm_mono_ae
            (((hGSeq k ai.1 ai.2).norm.sub (hG ai.1 ai.2).norm).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x => ?_)
          simpa [Real.norm_eq_abs] using abs_abs_sub_abs_le_abs_sub (GSeq k x ai.1 ai.2) (G x ai.1 ai.2)
        have hstep := hai_ui.add ih hp1
        refine hstep.ae_eq fun k => Filter.Eventually.of_forall fun x => ?_
        simp [Finset.sum_insert hai]
    have hprod := h1.add (hsum Finset.univ) hp1
    refine hprod.ae_eq fun k => Filter.Eventually.of_forall fun x => ?_
    simp [NSeq, ← Finset.sum_product']
  have hNp_ui : UnifIntegrable (fun k x => ‖NSeq k x‖ ^ p.toReal) 1 μ :=
    unifIntegrable_norm_rpow_of_unifIntegrable hp1 hp_top
      (fun k => ((memLp_const (1 : ℝ)).add
        (memLp_finsetSum Finset.univ fun a _ =>
          memLp_finsetSum Finset.univ fun i _ => (hGSeq k a i).norm)).aestronglyMeasurable)
      hNSeq_ui
  let C' : ℝ := 2 * max C 0
  have hdom_ui : UnifIntegrable (fun k x => C' * ‖NSeq k x‖ ^ p.toReal) 1 μ := by
    rw [unifIntegrable_iff] at hNp_ui ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδN⟩ := hNp_ui (ε / (ENNReal.ofReal C' + 1))
      (ENNReal.div_pos hε.ne' (by finiteness))
    refine ⟨δ, hδ, fun k t ht => ?_⟩
    have hle := eLpNorm_const_smul_le (c := C') (f := fun x => ‖NSeq k x‖ ^ p.toReal)
      (p := 1) (μ := μ.restrict t)
    have hC'_nn : 0 ≤ C' := by dsimp [C']; positivity
    have hC'_enorm : ‖C'‖ₑ ≤ ENNReal.ofReal C' + 1 := by
      rw [Real.enorm_of_nonneg hC'_nn]
      exact le_self_add
    calc
      eLpNorm (fun x => C' * ‖NSeq k x‖ ^ p.toReal) 1 (μ.restrict t) ≤
          (ENNReal.ofReal C' + 1) * eLpNorm (fun x => ‖NSeq k x‖ ^ p.toReal) 1 (μ.restrict t) :=
        hle.trans (mul_le_mul_of_nonneg_right hC'_enorm bot_le)
      _ ≤ (ENNReal.ofReal C' + 1) * (ε / (ENNReal.ofReal C' + 1)) :=
        mul_le_mul_of_nonneg_left (hδN k t ht) bot_le
      _ ≤ ε := ENNReal.mul_div_le
  let FSeq : ℕ → Vec n → ℝ := fun k x => f.toFun (s x) (GSeq k x)
  let F : Vec n → ℝ := fun x => f.toFun (s x) (G x)
  have hFSeq_meas : ∀ k, AEStronglyMeasurable (FSeq k) μ := fun k =>
    (f.aemeasurable_comp hs U fun a i =>
      (hGSeq k a i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hF_int : Integrable F μ := f.integrableOn_comp_of_memLp hp1 hp_top hC hs hU hG
  have hF_lp1 : MemLp F 1 μ := memLp_one_iff_integrable.mpr hF_int
  have hFSeq_ui : UnifIntegrable FSeq 1 μ := by
    refine hdom_ui.ae_mono hFSeq_meas fun k => ?_
    filter_upwards [hs_μ.ae f.nonneg, hs_μ.ae hC] with x hnn hup
    have h1_le_N : 1 ≤ NSeq k x := by
      dsimp [NSeq]
      linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) =>
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (GSeq k x a i)]
    have hN_pos : 0 ≤ NSeq k x := by linarith
    have hfrob_le : frobeniusNorm (GSeq k x) ≤ NSeq k x := by
      have h := frobeniusNorm_le_sum_abs (GSeq k x)
      dsimp [NSeq]
      linarith
    have hpow_le : frobeniusNorm (GSeq k x) ^ p.toReal ≤ ‖NSeq k x‖ ^ p.toReal := by
      rw [Real.norm_eq_abs, abs_of_nonneg hN_pos]
      exact Real.rpow_le_rpow (frobeniusNorm_nonneg (GSeq k x)) hfrob_le hp_pos.le
    have h1_le_pow : 1 ≤ ‖NSeq k x‖ ^ p.toReal := by
      rw [Real.norm_eq_abs, abs_of_nonneg hN_pos]
      exact Real.one_le_rpow h1_le_N hp_pos.le
    have hC0 : 0 ≤ max C 0 := le_max_right C 0
    have h1p : 0 ≤ 1 + frobeniusNorm (GSeq k x) ^ p.toReal :=
      add_nonneg zero_le_one (Real.rpow_nonneg (frobeniusNorm_nonneg _) _)
    have hval_le : FSeq k x ≤ C' * ‖NSeq k x‖ ^ p.toReal := by
      calc
        FSeq k x ≤ C * (1 + frobeniusNorm (GSeq k x) ^ p.toReal) := hup (GSeq k x)
        _ ≤ max C 0 * (1 + frobeniusNorm (GSeq k x) ^ p.toReal) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) h1p
        _ ≤ max C 0 * (‖NSeq k x‖ ^ p.toReal + ‖NSeq k x‖ ^ p.toReal) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_le_pow hpow_le) hC0
        _ = C' * ‖NSeq k x‖ ^ p.toReal := by dsimp [C']; ring
    rw [Real.enorm_of_nonneg (hnn (GSeq k x)),
      Real.enorm_of_nonneg (mul_nonneg (by dsimp [C']; positivity) (by positivity))]
    exact ENNReal.ofReal_le_ofReal hval_le
  -- Subsequence extraction via `tendsto_of_subseq_tendsto`
  have hLp1_lim : Tendsto (fun k => eLpNorm (FSeq k - F) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    -- Sum of entrywise differences converges to 0 in `L^p(μ)`
    let diffSum : ℕ → Vec n → ℝ := fun k x =>
      ∑ ai ∈ (Finset.univ : Finset (Fin m × Fin n)), |GSeq (ns k) x ai.1 ai.2 - G x ai.1 ai.2|
    have hdiff_lp : Tendsto (fun k => eLpNorm (diffSum k) p μ) atTop (𝓝 0) := by
      suffices ∀ S : Finset (Fin m × Fin n),
          Tendsto (fun k => eLpNorm (fun x => ∑ ai ∈ S, |GSeq (ns k) x ai.1 ai.2 - G x ai.1 ai.2|) p μ)
            atTop (𝓝 0) from this Finset.univ
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert ai S hai ih =>
        have hai_lim : Tendsto (fun k => eLpNorm (fun x => |GSeq (ns k) x ai.1 ai.2 - G x ai.1 ai.2|) p μ)
            atTop (𝓝 0) := by
          have h := (hconv ai.1 ai.2).comp hns
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
            (fun _ => bot_le) (fun k => ?_)
          exact (eLpNorm_norm _ (((hGSeq (ns k) ai.1 ai.2).sub (hG ai.1 ai.2)).aestronglyMeasurable)).le
        have hadd := hai_lim.add ih
        rw [add_zero] at hadd
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
          (fun _ => bot_le) (fun k => ?_)
        have hsum_eq : (fun x => ∑ b ∈ insert ai S, |GSeq (ns k) x b.1 b.2 - G x b.1 b.2|) =
            (fun x => |GSeq (ns k) x ai.1 ai.2 - G x ai.1 ai.2|) +
              (fun x => ∑ b ∈ S, |GSeq (ns k) x b.1 b.2 - G x b.1 b.2|) := by
          funext x; simp [Finset.sum_insert hai]
        rw [hsum_eq]
        exact eLpNorm_add_le hp1
    have hdiff_lp' : Tendsto (fun k => eLpNorm (diffSum k - 0) p μ) atTop (𝓝 0) := by
      simpa only [sub_zero] using hdiff_lp
    have hdiff_meas : TendstoInMeasure μ diffSum atTop 0 :=
      tendstoInMeasure_of_tendsto_eLpNorm hp0 hdiff_lp'
    obtain ⟨ms, hms_mono, hms_ae⟩ := hdiff_meas.exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    apply tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun r => hFSeq_meas (ns (ms r))) hF_lp1 ((hFSeq_ui.comp ns).comp ms)
    filter_upwards [hs_μ.ae f.continuous_matrix, hms_ae] with x hcont hx_zero
    have hG_tendsto : Tendsto (fun r (a : Fin m) (i : Fin n) => GSeq (ns (ms r)) x a i)
        atTop (𝓝 (fun (a : Fin m) (i : Fin n) => G x a i)) := by
      rw [tendsto_pi_nhds]
      intro a
      rw [tendsto_pi_nhds]
      intro i
      rw [← tendsto_sub_nhds_zero_iff]
      have habs : Tendsto (fun r => |GSeq (ns (ms r)) x a i - G x a i|) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => abs_nonneg _) (fun r => ?_) hx_zero
        exact Finset.single_le_sum
          (f := fun b : Fin m × Fin n => |GSeq (ns (ms r)) x b.1 b.2 - G x b.1 b.2|)
          (fun b _ => abs_nonneg _) (Finset.mem_univ (a, i))
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
    have hcont' : Continuous (fun M : Fin m → Fin n → ℝ => f.toFun (s x) (Matrix.of M)) := hcont
    exact (hcont'.tendsto (fun a i => G x a i)).comp hG_tendsto
  -- `L¹(μ)` convergence implies convergence of the integrals
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have htoReal : Tendsto (fun k => (eLpNorm (FSeq k - F) 1 μ).toReal) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp1_lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) htoReal
  have hFSeq_int : Integrable (FSeq k) μ :=
    f.integrableOn_comp_of_memLp hp1 hp_top hC hs hU (hGSeq k)
  rw [← integral_sub hFSeq_int hF_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ a, ‖(FSeq k - F) a‖ ∂μ) ≤ (eLpNorm (FSeq k - F) 1 μ).toReal
  have heq_int := integral_norm_eq_lintegral_enorm (hFSeq_int.sub hF_int).aestronglyMeasurable
  rw [heq_int, ← eLpNorm_one_eq_lintegral_enorm]
  exact (hFSeq_int.sub hF_int).aestronglyMeasurable

/-- Closed ball of radius $r \le 1/2$ around $x \in (0, L)^n$ ($L \ge 1$) lies in `periodicBoxN n L 3`. -/
lemma closedBall_subset_periodicBoxN {n L : ℕ} (hL : 1 ≤ L)
    {x : Vec n} (hx : x ∈ cube n L) {r : ℝ} (hr : r ≤ 1 / 2)
    {z : Vec n} (hz : z ∈ closedBall x r) :
    z ∈ periodicBoxN n L 3 := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  intro i _
  have hxi : 0 < x i ∧ x i < (L : ℝ) := hx i
  have hdist : |z i - x i| ≤ 1 / 2 := by
    have h1 : ‖z i - x i‖ ≤ ‖z - x‖ := norm_le_pi_norm (z - x) i
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖z - x‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hz
    exact (h1.trans h2).trans hr
  rw [abs_le] at hdist
  change -(3 : ℕ) * (L : ℝ) ≤ z i ∧ z i < ((3 : ℕ) + 1) * (L : ℝ)
  push_cast
  exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
/-- **Smooth $1$-Periodic Approximation of Unit-Cell Correctors**:
Every $1$-periodic corrector $\Psi \in W^{1, p}_{\mathrm{per}}(Q; \mathbb{R}^m)$ ($1 \le p < \infty$)
can be approximated by a sequence of $C^\infty(\mathbb{R}^n; \mathbb{R}^m)$ $1$-periodic correctors
$\Psi_j \in W^{1, p}_{\mathrm{per}}(Q; \mathbb{R}^m)$ whose values and classical gradients converge
to $\Psi$ and $\nabla \Psi$ in $L^p(Q)$. -/
theorem PeriodicCorrector.exists_smooth_unit_seq {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (Ψ : PeriodicCorrector m n p 1) :
    ∃ ΨSeq : ℕ → PeriodicCorrector m n p 1,
      (∀ j a, ContDiff ℝ (⊤ : ℕ∞) (fun x => (ΨSeq j).value x a)) ∧
      (∀ j a i x, (ΨSeq j).gradient x a i =
        (fderiv ℝ (fun y => (ΨSeq j).value y a) x) (basisVec i)) ∧
      (∀ a, Tendsto (fun j => eLpNorm (fun x => (ΨSeq j).value x a - Ψ.value x a) p
        (volume.restrict (cube n 1))) atTop (𝓝 0)) ∧
      (∀ a i, Tendsto (fun j => eLpNorm (fun x => (ΨSeq j).gradient x a i - Ψ.gradient x a i) p
        (volume.restrict (cube n 1))) atTop (𝓝 0)) := by
  have hp1 : 1 ≤ p := Fact.out
  let K : Set (Vec n) := periodicBoxN n 1 3
  have hKm : MeasurableSet K := measurableSet_periodicBoxN n 1 3
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  let ρ : ℕ → ContDiffBump (0 : Vec n) := fun j => EllipticPdes.mollifier hδ j
  let ua : Fin m → Vec n → ℝ := fun a x => Ψ.value x a
  let da : Fin m → Fin n → Vec n → ℝ := fun a i x => Ψ.gradient x a i
  have hua_loc : ∀ a, LocallyIntegrable (ua a) volume :=
    fun a => Ψ.value_locallyIntegrable (le_refl 1) a
  have hda_loc : ∀ a i, LocallyIntegrable (da a i) volume :=
    fun a i => Ψ.gradient_locallyIntegrable (le_refl 1) a i
  have hua_K : ∀ a, MemLp (ua a) p (volume.restrict K) :=
    fun a => memLp_periodicBoxN_of_isPeriodicOnSupercellN (le_refl 1) 3
      (Ψ.value_memLp_cube a) (fun x l => congrFun (Ψ.periodic_value x l) a)
  have hda_K : ∀ a i, MemLp (da a i) p (volume.restrict K) :=
    fun a i => memLp_periodicBoxN_of_isPeriodicOnSupercellN (le_refl 1) 3
      (Ψ.gradient_memLp_cube a i) (fun x l => congrFun (congrFun (Ψ.periodic_gradient x l) a) i)
  have hua_ind : ∀ a, MemLp (K.indicator (ua a)) p volume :=
    fun a => (memLp_indicator_iff_restrict hKm).mpr (hua_K a)
  have hda_ind : ∀ a i, MemLp (K.indicator (da a i)) p volume :=
    fun a i => (memLp_indicator_iff_restrict hKm).mpr (hda_K a i)
  -- Convolve directly with the globally `1`-periodic locally integrable functions `ua a` and `da a i`
  let w : ℕ → Fin m → Vec n → ℝ :=
    fun j a => (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ua a)
  let D : ℕ → Fin m → Fin n → Vec n → ℝ :=
    fun j a i => (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (da a i)
  let wK : ℕ → Fin m → Vec n → ℝ :=
    fun j a => (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (ua a)
  let DK : ℕ → Fin m → Fin n → Vec n → ℝ :=
    fun j a i => (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (da a i)
  have hw_smooth : ∀ j a, ContDiff ℝ (⊤ : ℕ∞) (w j a) :=
    fun j a => HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ j).hasCompactSupport_normed (ρ j).contDiff_normed (hua_loc a)
  have hw_per : ∀ j a x (l : Fin n), w j a (x + Pi.single l ((1 : ℕ) : ℝ)) = w j a x := by
    intro j a x l
    dsimp [w]
    rw [convolution_def, convolution_def]
    congr 1 with t
    have hshift : x + Pi.single l ((1 : ℕ) : ℝ) - t = (x - t) + Pi.single l ((1 : ℕ) : ℝ) := by abel
    have hper := congrFun (Ψ.periodic_value (x - t) l) a
    dsimp [ua]
    rw [hshift, hper]
  -- Classical derivative of `w j a` equals `D j a i` everywhere on `ℝⁿ`
  have hw_fderiv : ∀ j a i x, (fderiv ℝ (w j a) x) (basisVec i) = D j a i x := by
    intro j a i x
    have hρd : ∀ k : ℕ∞, ContDiff ℝ k ((ρ j).normed volume) := fun _ => (ρ j).contDiff_normed
    have hρ_supp : HasCompactSupport ((ρ j).normed volume) := (ρ j).hasCompactSupport_normed
    let L₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    have hderiv : HasFDerivAt (w j a)
        (convolution (fderiv ℝ ((ρ j).normed volume)) (ua a) (L₀.precompL (Vec n)) volume x) x :=
      hρ_supp.hasFDerivAt_convolution_left L₀ (hρd 1) (hua_loc a) x
    rw [hderiv.fderiv]
    have hdρ_supp : HasCompactSupport (fderiv ℝ ((ρ j).normed volume)) := hρ_supp.fderiv ℝ
    have hdρ_cont : Continuous (fderiv ℝ ((ρ j).normed volume)) :=
      (hρd 1).continuous_fderiv one_ne_zero
    have hconv_ex : ConvolutionExistsAt (fderiv ℝ ((ρ j).normed volume)) (ua a) x
        (L₀.precompL (Vec n)) volume :=
      hdρ_supp.convolutionExists_left (L₀.precompL (Vec n)) hdρ_cont (hua_loc a) x
    rw [convolution_def, ContinuousLinearMap.integral_apply hconv_ex.integrable]
    simp only [ContinuousLinearMap.precompL_apply, L₀, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hself := integral_sub_left_eq_self
      (fun t => (fderiv ℝ ((ρ j).normed volume) t) (basisVec i) * ua a (x - t)) volume x
    simp only [sub_sub_cancel] at hself
    rw [← hself]
    let ψ : Vec n → ℝ := fun t => (ρ j).normed volume (x - t)
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := (hρd ⊤).comp (contDiff_const.sub contDiff_id)
    have hψ_supp : HasCompactSupport ψ :=
      (isCompact_closedBall x (ρ j).rOut).of_isClosed_subset (isClosed_tsupport ψ)
        (EllipticPdes.tsupport_normed_sub_subset (ρ j) x)
    have hψ_d : ∀ t, (fderiv ℝ ψ t) (basisVec i) =
        -(fderiv ℝ ((ρ j).normed volume) (x - t)) (basisVec i) := by
      intro t
      have h : HasFDerivAt ψ
          ((fderiv ℝ ((ρ j).normed volume) (x - t)).comp (-ContinuousLinearMap.id ℝ (Vec n))) t :=
        ((hρd 1).differentiable one_ne_zero (x - t)).hasFDerivAt.comp t
          ((hasFDerivAt_id t).const_sub x)
      rw [h.fderiv]
      simp
    have hR : (∫ t, (fderiv ℝ ((ρ j).normed volume) (x - t)) (basisVec i) * ua a t) =
        -∫ t, ua a t * (fderiv ℝ ψ t) (basisVec i) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [hψ_d t]
      ring
    have hL_eq : D j a i x = ∫ t, da a i t * ψ t := by
      dsimp [D]
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hselfD := integral_sub_left_eq_self
        (fun t => (ρ j).normed volume t * da a i (x - t)) volume x
      simp only [sub_sub_cancel] at hselfD
      rw [← hselfD]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [ψ]
      ring
    have hwk := Ψ.hasWeakGradient a i ψ hψ_smooth hψ_supp (Set.subset_univ _)
    rw [setIntegral_univ, setIntegral_univ] at hwk
    rw [hR, hL_eq, hwk, neg_neg]
  have hD_per : ∀ j a i x (l : Fin n), D j a i (x + Pi.single l ((1 : ℕ) : ℝ)) = D j a i x := by
    intro j a i x l
    dsimp [D]
    rw [convolution_def, convolution_def]
    congr 1 with t
    have hshift : x + Pi.single l ((1 : ℕ) : ℝ) - t = (x - t) + Pi.single l ((1 : ℕ) : ℝ) := by abel
    have hper := congrFun (congrFun (Ψ.periodic_gradient (x - t) l) a) i
    dsimp [da]
    rw [hshift, hper]
  -- On `cube n 1`, `w j a = wK j a` and `D j a i = DK j a i`
  have hw_eq_wK : ∀ j a x, x ∈ cube n 1 → w j a x = wK j a x := by
    intro j a x hx
    have hx' : x ∈ cube n (1 : ℕ) := by simpa using hx
    have hx_sub : closedBall x (ρ j).rOut ⊆ K :=
      fun z hz => closedBall_subset_periodicBoxN (le_refl 1) hx'
        (EllipticPdes.rOut_mollifier_le hδ j) hz
    dsimp [w, wK]
    rw [convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : (ρ j).normed volume t = 0
    · simp [ht]
    · have hxt_K : x - t ∈ K := by
        apply hx_sub
        rw [mem_closedBall, dist_eq_norm, show x - t - x = -t by abel, norm_neg]
        have ht_supp : t ∈ Function.support ((ρ j).normed volume) := Function.mem_support.mpr ht
        rw [(ρ j).support_normed_eq] at ht_supp
        exact le_of_lt (mem_ball_zero_iff.mp ht_supp)
      simp [Set.indicator_of_mem hxt_K]
  have hD_eq_DK : ∀ j a i x, x ∈ cube n 1 → D j a i x = DK j a i x := by
    intro j a i x hx
    have hx' : x ∈ cube n (1 : ℕ) := by simpa using hx
    have hx_sub : closedBall x (ρ j).rOut ⊆ K :=
      fun z hz => closedBall_subset_periodicBoxN (le_refl 1) hx'
        (EllipticPdes.rOut_mollifier_le hδ j) hz
    dsimp [D, DK]
    rw [convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : (ρ j).normed volume t = 0
    · simp [ht]
    · have hxt_K : x - t ∈ K := by
        apply hx_sub
        rw [mem_closedBall, dist_eq_norm, show x - t - x = -t by abel, norm_neg]
        have ht_supp : t ∈ Function.support ((ρ j).normed volume) := Function.mem_support.mpr ht
        rw [(ρ j).support_normed_eq] at ht_supp
        exact le_of_lt (mem_ball_zero_iff.mp ht_supp)
      simp [Set.indicator_of_mem hxt_K]
  -- Construct `ΨSeq j : PeriodicCorrector m n p 1`
  let ΨSeq : ℕ → PeriodicCorrector m n p 1 := fun j =>
    PeriodicCorrector.ofCellMemLp (le_refl 1)
      (fun x a => w j a x)
      (fun x a i => D j a i x)
      (fun x l => by ext a; exact hw_per j a x l)
      (fun x l => by ext a i; exact hD_per j a i x l)
      (fun a => by
        have hK_cell : IsCompact (Set.Icc (0 : Vec n) (fun _ => ((1 : ℕ) : ℝ))) := isCompact_Icc
        have hcell_sub : cube n (1 : ℕ) ⊆ Set.Icc (0 : Vec n) (fun _ => ((1 : ℕ) : ℝ)) :=
          fun y hy => ⟨fun i => (hy i).1.le, fun i => (hy i).2.le⟩
        obtain ⟨C, hC⟩ := (hK_cell.image (hw_smooth j a).continuous).isBounded.exists_norm_le
        let : IsFiniteMeasure (volume.restrict (cube n (1 : ℕ))) :=
          isFiniteMeasure_restrict.mpr (finite_volume_cube n 1)
        exact MemLp.of_bound (hw_smooth j a).continuous.aestronglyMeasurable.restrict C
          ((ae_restrict_iff' (measurableSet_supercellOpen n (1 : ℕ))).mpr
            (Filter.Eventually.of_forall fun y hy => hC (w j a y) ⟨y, hcell_sub hy, rfl⟩)))
      (fun a i => by
        have hd_cont : Continuous (D j a i) := by
          have heq : D j a i = fun x => (fderiv ℝ (w j a) x) (basisVec i) :=
            funext fun x => (hw_fderiv j a i x).symm
          rw [heq]
          exact ((hw_smooth j a).continuous_fderiv (by simp)).clm_apply continuous_const
        have hK_cell : IsCompact (Set.Icc (0 : Vec n) (fun _ => ((1 : ℕ) : ℝ))) := isCompact_Icc
        have hcell_sub : cube n (1 : ℕ) ⊆ Set.Icc (0 : Vec n) (fun _ => ((1 : ℕ) : ℝ)) :=
          fun y hy => ⟨fun l => (hy l).1.le, fun l => (hy l).2.le⟩
        obtain ⟨C, hC⟩ := (hK_cell.image hd_cont).isBounded.exists_norm_le
        let : IsFiniteMeasure (volume.restrict (cube n (1 : ℕ))) :=
          isFiniteMeasure_restrict.mpr (finite_volume_cube n 1)
        exact MemLp.of_bound hd_cont.aestronglyMeasurable.restrict C
          ((ae_restrict_iff' (measurableSet_supercellOpen n (1 : ℕ))).mpr
            (Filter.Eventually.of_forall fun y hy => hC (D j a i y) ⟨y, hcell_sub hy, rfl⟩)))
      (fun a => by
        have hwg_smooth := HasWeakGradientOn.of_contDiff (U := Set.univ) ((hw_smooth j a).of_le (by simp))
        intro i
        have heq : (fun x => D j a i x) = fun x => (fderiv ℝ (w j a) x) (basisVec i) :=
          funext fun x => (hw_fderiv j a i x).symm
        rw [heq]
        exact hwg_smooth i)
  refine ⟨ΨSeq, fun j a => hw_smooth j a, fun j a i x => (hw_fderiv j a i x).symm, ?_, ?_⟩
  · intro a
    have hconv := EllipticPdes.Embedding.tendsto_eLpNorm_normed_convolution_sub
      (μ := volume) hp1 hp_top (hua_ind a)
      (φ := ρ) (l := atTop) (EllipticPdes.tendsto_rOut_mollifier hδ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ => bot_le) (fun j => ?_)
    have hae : (fun x => (ΨSeq j).value x a - Ψ.value x a) =ᵐ[volume.restrict (cube n 1)]
        (wK j a - K.indicator (ua a)) := by
      filter_upwards [(ae_restrict_iff' (measurableSet_supercellOpen n 1)).mpr
        (Filter.Eventually.of_forall fun x hx => hx)] with x hx
      have hx' : x ∈ cube n (1 : ℕ) := by simpa using hx
      have hxK : x ∈ K :=
        closedBall_subset_periodicBoxN (le_refl 1) hx' (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (mem_closedBall_self le_rfl)
      change w j a x - ua a x = wK j a x - K.indicator (ua a) x
      rw [hw_eq_wK j a x hx, Set.indicator_of_mem hxK]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  · intro a i
    have hconvD := EllipticPdes.Embedding.tendsto_eLpNorm_normed_convolution_sub
      (μ := volume) hp1 hp_top (hda_ind a i)
      (φ := ρ) (l := atTop) (EllipticPdes.tendsto_rOut_mollifier hδ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconvD
      (fun _ => bot_le) (fun j => ?_)
    have hae : (fun x => (ΨSeq j).gradient x a i - Ψ.gradient x a i) =ᵐ[volume.restrict (cube n 1)]
        (DK j a i - K.indicator (da a i)) := by
      filter_upwards [(ae_restrict_iff' (measurableSet_supercellOpen n 1)).mpr
        (Filter.Eventually.of_forall fun x hx => hx)] with x hx
      have hx' : x ∈ cube n (1 : ℕ) := by simpa using hx
      have hxK : x ∈ K :=
        closedBall_subset_periodicBoxN (le_refl 1) hx' (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (mem_closedBall_self le_rfl)
      change D j a i x - da a i x = DK j a i x - K.indicator (da a i) x
      rw [hD_eq_DK j a i x hx, Set.indicator_of_mem hxK]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Smooth $1$-Periodic Replacement Preserving Rescaled Energy**:
For any $1$-periodic corrector $\Psi \in W^{1, p}_{\mathrm{per}}(Q; \mathbb{R}^m)$ ($1 \le p < \infty$),
any density `f : PeriodicDensity m n` satisfying `HasUpperPGrowth f p C`, any period $L \ge 1$,
any slope $\xi$, and any $\delta > 0$, there exists a smooth $1$-periodic corrector
$\tilde\Psi \in W^{1, p}_{\mathrm{per}}(Q; \mathbb{R}^m)$ such that
$$\int_{y \in Q} f(L \cdot y, \xi + \nabla\tilde\Psi(y))\,dy
  \le \int_{y \in Q} f(L \cdot y, \xi + \nabla\Psi(y))\,dy + \delta.$$ -/
theorem PeriodicCorrector.exists_smooth_unit_approx {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (f : PeriodicDensity m n) {C : ℝ} (hC : HasUpperPGrowth f p C)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) (Ψ : PeriodicCorrector m n p 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ψ_smooth : PeriodicCorrector m n p 1,
      (∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun x => Ψ_smooth.value x a)) ∧
      (∀ a i x, Ψ_smooth.gradient x a i =
        (fderiv ℝ (fun y => Ψ_smooth.value y a) x) (basisVec i)) ∧
      (∫ y in cube n 1, f.toFun ((L : ℝ) • y) (ξ + Ψ_smooth.gradient y)) ≤
        (∫ y in cube n 1, f.toFun ((L : ℝ) • y) (ξ + Ψ.gradient y)) + δ := by
  have hp1 : 1 ≤ p := Fact.out
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  obtain ⟨ΨSeq, hsmooth, hfderiv, _, hgrad_conv⟩ := Ψ.exists_smooth_unit_seq hp_top
  have hcube1 : cube n (1 : ℕ) = cube n 1 := by simp [cube]
  let : IsFiniteMeasure (volume.restrict (cube n 1)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
  have hlim := f.tendsto_integral_of_tendsto_eLpNorm hp1 hp_top hC
    (quasiMeasurePreserving_smul_of_pos n hLpos) (finite_volume_unitCube n)
    (GSeq := fun j y => ξ + (ΨSeq j).gradient y)
    (G := fun y => ξ + Ψ.gradient y)
    (fun j a i => (memLp_const (ξ a i)).add (hcube1 ▸ (ΨSeq j).gradient_memLp_cube a i))
    (fun a i => (memLp_const (ξ a i)).add (hcube1 ▸ Ψ.gradient_memLp_cube a i))
    (fun a i => by
      have heq : (fun j => eLpNorm (fun x => (ξ + (ΨSeq j).gradient x) a i - (ξ + Ψ.gradient x) a i) p
          (volume.restrict (cube n 1))) =
          fun j => eLpNorm (fun x => (ΨSeq j).gradient x a i - Ψ.gradient x a i) p
            (volume.restrict (cube n 1)) := by
        funext j; congr 1; funext x; simp
      rw [heq]
      exact hgrad_conv a i)
  have hev := (tendsto_order.mp hlim).2 _ (lt_add_of_pos_right _ hδ)
  obtain ⟨j, hj⟩ := hev.exists
  exact ⟨ΨSeq j, hsmooth j, hfderiv j, hj.le⟩

end GClosure.Homogenization.Variational
