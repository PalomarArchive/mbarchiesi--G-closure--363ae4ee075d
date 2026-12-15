module

public import GClosure.Foundations.PeriodicCutoff
public import GClosure.Homogenization.VariationalModel
public import GClosure.Analysis.Compactness.WeakGradientBridge
public import GClosure.Analysis.Compactness.WeakCompactnessL2
public import GClosure.Analysis.Compactness.EllipticPdes.Sobolev.WeakDerivClassical
public import GClosure.Analysis.Compactness.EllipticPdes.Embedding.Convolution
public import GClosure.Analysis.Compactness.EllipticPdes.Analysis.PoincareInequality

@[expose] public section

/-!
# Periodic functions on the plane: tiling, weak limits and a Poincaré inequality

1. **Tiling.** Integer-shift invariance of `IsPeriodicOnSupercell L F`, the
   periodization `periodizeSupercell L f` from $(0, L)^2$ to $\mathbb{R}^2$,
   tiling of `periodicBox2D L N = [-N L, (N+1) L)^2` by shifted copies of
   $[0, L)^2$, local integrability of periodic functions, and the folding
   formula $\int_{\mathbb{R}^2} F \eta = \int_{(0, L)^2} F \sum_m \eta(\cdot + m L)$.
2. **Weak limits.** Weak $L^2((0, L)^2)$ limits of periodic functions with
   periodic weak gradients keep a global weak gradient.
3. **Poincaré.** A smooth $L^4((0, L)^2)$ Poincaré inequality on the supercell.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Matrix Convolution

namespace GClosure.Foundations

/-! ## 1. Integer Shifts, Canonical Periodization, and Box Tiling -/

/-- Integer lattice shift vector $m L = (m_1 L, m_2 L) \in \mathbb{R}^2$ for $m \in \mathbb{Z} \times \mathbb{Z}$. -/
noncomputable def intShiftVec (L : ℕ) (m : ℤ × ℤ) : Vec 2 :=
  ![(m.1 : ℝ) * (L : ℝ), (m.2 : ℝ) * (L : ℝ)]

@[simp] lemma intShiftVec_apply_zero (L : ℕ) (m : ℤ × ℤ) :
    intShiftVec L m 0 = (m.1 : ℝ) * (L : ℝ) := rfl

@[simp] lemma intShiftVec_apply_one (L : ℕ) (m : ℤ × ℤ) :
    intShiftVec L m 1 = (m.2 : ℝ) * (L : ℝ) := rfl

/-- An $L$-periodic function on $\mathbb{R}^n$ is invariant under arbitrary integer multiples
of $L$ along any coordinate axis. -/
theorem IsPeriodicOnSupercell.add_int_mul {n : ℕ} {α : Type*} {L : ℕ} {F : Vec n → α}
    (hF : IsPeriodicOnSupercell L F) (x : Vec n) (i : Fin n) (k : ℤ) :
    F (x + Pi.single i ((k : ℝ) * (L : ℝ))) = F x := by
  induction k using Int.induction_on with
  | zero =>
    simp
  | succ m ih =>
    have hstep :
        x + Pi.single i (((m + 1 : ℤ) : ℝ) * (L : ℝ)) =
          (x + Pi.single i (((m : ℤ) : ℝ) * (L : ℝ))) + Pi.single i (L : ℝ) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one]
        ring
      · simp [hj]
    rw [hstep, hF, ih]
  | pred m ih =>
    have hstep :
        (x + Pi.single i (((- (m : ℤ) - 1 : ℤ) : ℝ) * (L : ℝ))) + Pi.single i (L : ℝ) =
          x + Pi.single i (((-(m : ℤ) : ℤ) : ℝ) * (L : ℝ)) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_sub, Int.cast_one]
        ring
      · simp [hj]
    rw [← ih, ← hstep, hF]

/-- An $L$-periodic function on $\mathbb{R}^2$ is invariant under all integer lattice shifts
`intShiftVec L m`. -/
theorem IsPeriodicOnSupercell.add_intShiftVec {α : Type*} {L : ℕ} {F : Vec 2 → α}
    (hF : IsPeriodicOnSupercell L F) (x : Vec 2) (m : ℤ × ℤ) :
    F (x + intShiftVec L m) = F x := by
  have hdecomp :
      x + intShiftVec L m =
        (x + Pi.single 0 ((m.1 : ℝ) * (L : ℝ))) + Pi.single 1 ((m.2 : ℝ) * (L : ℝ)) := by
    ext i
    fin_cases i <;> simp [intShiftVec]
  rw [hdecomp, hF.add_int_mul _ 1 m.2, hF.add_int_mul _ 0 m.1]

/-- 1D canonical reduction modulo $L$: $t \mapsto t - L \lfloor t / L \rfloor \in [0, L)$. -/
noncomputable def modPeriod1D (L : ℕ) (t : ℝ) : ℝ :=
  t - (L : ℝ) * (Int.floor (t / (L : ℝ)) : ℝ)

/-- 2D coordinatewise reduction modulo $L$ into $[0, L)^2$. -/
noncomputable def modSupercell (L : ℕ) (x : Vec 2) : Vec 2 :=
  fun i => modPeriod1D L (x i)

/-- Canonical $L$-periodic extension of $f : \mathrm{Vec}\,2 \to \alpha$ from $[0, L)^2$ to $\mathbb{R}^2$. -/
noncomputable def periodizeSupercell (L : ℕ) {α : Type*} (f : Vec 2 → α) (x : Vec 2) : α :=
  f (modSupercell L x)

lemma modPeriod1D_mem_Ico {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    modPeriod1D L t ∈ Set.Ico (0 : ℝ) (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  unfold modPeriod1D
  have hlo := Int.floor_le (t / (L : ℝ))
  have hhi := Int.lt_floor_add_one (t / (L : ℝ))
  have h1 : (L : ℝ) * (Int.floor (t / (L : ℝ)) : ℝ) ≤ t := by
    have := mul_le_mul_of_nonneg_left hlo hLpos.le
    rwa [mul_div_cancel₀ t hLpos.ne'] at this
  have h2 : t < (L : ℝ) * ((Int.floor (t / (L : ℝ)) : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left hhi hLpos
    rwa [mul_div_cancel₀ t hLpos.ne'] at this
  exact ⟨by linarith, by linarith⟩

lemma modPeriod1D_add_nat {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    modPeriod1D L (t + (L : ℝ)) = modPeriod1D L t := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  unfold modPeriod1D
  have hdiv : (t + (L : ℝ)) / (L : ℝ) = t / (L : ℝ) + (1 : ℤ) := by
    rw [add_div, div_self hLpos.ne']
    simp
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

lemma modPeriod1D_eq_self {L : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (L : ℝ)) :
    modPeriod1D L t = t := by
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_le_of_lt ht.1 ht.2
  unfold modPeriod1D
  have hfl : Int.floor (t / (L : ℝ)) = 0 := by
    rw [Int.floor_eq_iff]
    refine ⟨by simpa using div_nonneg ht.1 hLpos.le, ?_⟩
    simp only [Int.cast_zero, zero_add]
    exact (div_lt_one hLpos).mpr ht.2
  rw [hfl]
  simp

theorem isPeriodicOnSupercell_periodizeSupercell {L : ℕ} (hL : 1 ≤ L)
    {α : Type*} (f : Vec 2 → α) :
    IsPeriodicOnSupercell L (periodizeSupercell L f) := by
  intro x i
  unfold periodizeSupercell modSupercell
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simp [modPeriod1D_add_nat hL]
  · simp [hj]

theorem periodizeSupercell_eq_on_supercellHalfOpen (L : ℕ) {α : Type*} (f : Vec 2 → α)
    {x : Vec 2} (hx : x ∈ Set.pi Set.univ (fun _ : Fin 2 => Set.Ico (0 : ℝ) (L : ℝ))) :
    periodizeSupercell L f x = f x := by
  unfold periodizeSupercell modSupercell
  congr 1
  ext i
  exact modPeriod1D_eq_self (hx i (Set.mem_univ i))

theorem periodizeSupercell_eq_on_supercellOpen (L : ℕ) {α : Type*} (f : Vec 2 → α)
    {x : Vec 2} (hx : x ∈ supercellOpen 2 L) :
    periodizeSupercell L f x = f x := by
  apply periodizeSupercell_eq_on_supercellHalfOpen L f
  intro i _
  exact ⟨(hx i).1.le, (hx i).2⟩

/-- If $F$ is $L$-periodic on $\mathbb{R}^2$, then `periodizeSupercell L F = F` everywhere. -/
theorem periodizeSupercell_eq_self {L : ℕ} {α : Type*} {F : Vec 2 → α}
    (hF : IsPeriodicOnSupercell L F) (x : Vec 2) :
    periodizeSupercell L F x = F x := by
  unfold periodizeSupercell
  let m : ℤ × ℤ := (Int.floor (x 0 / (L : ℝ)), Int.floor (x 1 / (L : ℝ)))
  have hx : modSupercell L x + intShiftVec L m = x := by
    ext i
    fin_cases i
    · change modPeriod1D L (x 0) + intShiftVec L m 0 = x 0
      simp only [modPeriod1D, intShiftVec_apply_zero, m]
      ring
    · change modPeriod1D L (x 1) + intShiftVec L m 1 = x 1
      simp only [modPeriod1D, intShiftVec_apply_one, m]
      ring
  have hper := hF.add_intShiftVec (modSupercell L x) m
  rw [hx] at hper
  exact hper.symm

/-- 1D tiling identity: the translates of $\mathbf{1}_{[0, L)}$ by $k L$ for $k \in [-N, N]$
partition $[-N L, (N+1) L)$. -/
theorem sum_cellIndicator1D_eq_indicator_Ico {L : ℕ} (hL : 1 ≤ L) (N : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), cellIndicator1D L (t - (k : ℝ) * (L : ℝ))) =
      (Set.Ico (-(N : ℝ) * (L : ℝ)) (((N : ℝ) + 1) * (L : ℝ))).indicator (fun _ => 1) t := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  by_cases ht : t ∈ Set.Ico (-(N : ℝ) * (L : ℝ)) (((N : ℝ) + 1) * (L : ℝ))
  · rw [Set.indicator_of_mem ht]
    let k₀ : ℤ := Int.floor (t / (L : ℝ))
    have hk₀_mem : k₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.le_floor]
        push_cast
        exact (le_div_iff₀ hLpos).mpr (by linarith [ht.1])
      · rw [← Int.lt_add_one_iff, Int.floor_lt]
        push_cast
        exact (div_lt_iff₀ hLpos).mpr (by linarith [ht.2])
    rw [Finset.sum_eq_single k₀]
    · unfold cellIndicator1D
      have hmem : t - (k₀ : ℝ) * (L : ℝ) ∈ Set.Ico (0 : ℝ) (L : ℝ) := by
        simpa [modPeriod1D, k₀, mul_comm] using modPeriod1D_mem_Ico hL t
      exact Set.indicator_of_mem hmem _
    · intro k _ hk_ne
      unfold cellIndicator1D
      apply Set.indicator_of_notMem
      intro hmem
      apply hk_ne
      have hk_fl : Int.floor (t / (L : ℝ)) = k := by
        rw [Int.floor_eq_iff]
        refine ⟨(le_div_iff₀ hLpos).mpr (by linarith [hmem.1]), ?_⟩
        exact (div_lt_iff₀ hLpos).mpr (by linarith [hmem.2])
      exact hk_fl.symm
    · intro hnot
      exact (hnot hk₀_mem).elim
  · rw [Set.indicator_of_notMem ht]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Icc] at hk
    unfold cellIndicator1D
    apply Set.indicator_of_notMem
    intro hmem
    apply ht
    have hk1 : (-(N : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk2 : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
    exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩

/-- The half-open multi-cell box $[-N L, (N+1) L)^2 \subset \mathbb{R}^2$. -/
def periodicBox2D (L N : ℕ) : Set (Vec 2) :=
  Set.pi Set.univ (fun _ : Fin 2 => Set.Ico (-(N : ℝ) * (L : ℝ)) (((N : ℝ) + 1) * (L : ℝ)))

/-- The half-open single cell $[0, L)^2 \subset \mathbb{R}^2$. -/
def supercellHalfOpen2D (L : ℕ) : Set (Vec 2) :=
  Set.pi Set.univ (fun _ : Fin 2 => Set.Ico (0 : ℝ) (L : ℝ))

lemma measurableSet_periodicBox2D (L N : ℕ) : MeasurableSet (periodicBox2D L N) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

lemma measurableSet_supercellHalfOpen2D (L : ℕ) : MeasurableSet (supercellHalfOpen2D L) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

/-- The finite index set $\{-N, \dots, N\} \times \{-N, \dots, N\}$ of integer cell shifts. -/
def cellIndexFinset (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Pointwise 2D tiling identity: for any $H : \mathrm{Vec}\,2 \to \mathbb{R}$,
$\mathbf{1}_{[-N L, (N+1) L)^2} H$ is the sum over $m \in [-N, N]^2$ of the shifted single-cell
pieces $\mathbf{1}_{[0, L)^2}(x - m L) H(x)$. -/
theorem indicator_periodicBox2D_eq_sum {L : ℕ} (hL : 1 ≤ L) (N : ℕ) (H : Vec 2 → ℝ) (x : Vec 2) :
    (periodicBox2D L N).indicator H x =
      ∑ m ∈ cellIndexFinset N,
        (supercellHalfOpen2D L).indicator (fun y => H (y + intShiftVec L m))
          (x - intShiftVec L m) := by
  let I : Set ℝ := Set.Ico (-(N : ℝ) * (L : ℝ)) (((N : ℝ) + 1) * (L : ℝ))
  have h1D_0 : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), cellIndicator1D L (x 0 - (k : ℝ) * (L : ℝ))) =
      I.indicator (fun _ => 1) (x 0) :=
    sum_cellIndicator1D_eq_indicator_Ico hL N (x 0)
  have h1D_1 : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), cellIndicator1D L (x 1 - (k : ℝ) * (L : ℝ))) =
      I.indicator (fun _ => 1) (x 1) :=
    sum_cellIndicator1D_eq_indicator_Ico hL N (x 1)
  have hbox_ind :
      (periodicBox2D L N).indicator H x =
        H x * (I.indicator (fun _ => 1) (x 0) * I.indicator (fun _ => 1) (x 1)) := by
    have hmem : x ∈ periodicBox2D L N ↔ x 0 ∈ I ∧ x 1 ∈ I := by
      simp [periodicBox2D, I, Fin.forall_fin_two]
    by_cases hx : x ∈ periodicBox2D L N
    · obtain ⟨hx0, hx1⟩ := hmem.mp hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx0, Set.indicator_of_mem hx1]
      ring
    · rw [Set.indicator_of_notMem hx]
      by_cases hx0 : x 0 ∈ I
      · have hx1 : x 1 ∉ I := fun h1 => hx (hmem.mpr ⟨hx0, h1⟩)
        rw [Set.indicator_of_notMem hx1]
        ring
      · rw [Set.indicator_of_notMem hx0]
        ring
  rw [hbox_ind, ← h1D_0, ← h1D_1, Finset.sum_mul, Finset.mul_sum]
  unfold cellIndexFinset
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun m₀ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  let m : ℤ × ℤ := (m₀, m₁)
  unfold cellIndicator1D supercellHalfOpen2D
  let I₀ : Set ℝ := Set.Ico (0 : ℝ) (L : ℝ)
  have hcell_mem : x - intShiftVec L m ∈ Set.pi Set.univ (fun _ : Fin 2 => I₀) ↔
      x 0 - (m₀ : ℝ) * (L : ℝ) ∈ I₀ ∧ x 1 - (m₁ : ℝ) * (L : ℝ) ∈ I₀ := by
    rw [Set.mem_univ_pi, Fin.forall_fin_two]
    rfl
  by_cases hc : x - intShiftVec L m ∈ Set.pi Set.univ (fun _ : Fin 2 => I₀)
  · obtain ⟨hc0, hc1⟩ := hcell_mem.mp hc
    rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc0, Set.indicator_of_mem hc1,
      sub_add_cancel]
    ring
  · rw [Set.indicator_of_notMem hc]
    by_cases hc0 : x 0 - (m₀ : ℝ) * (L : ℝ) ∈ I₀
    · have hc1 : x 1 - (m₁ : ℝ) * (L : ℝ) ∉ I₀ := fun h1 => hc (hcell_mem.mpr ⟨hc0, h1⟩)
      rw [Set.indicator_of_notMem hc1]
      ring
    · rw [Set.indicator_of_notMem hc0]
      ring

/-- If $F$ is $L$-periodic and integrable on $(0, L)^2$, and $\eta$ is bounded and measurable,
then $F \cdot \eta$ is integrable on `periodicBox2D L N` and its integral folds onto $(0, L)^2$. -/
theorem integrableOn_and_setIntegral_periodicBox2D_mul {L : ℕ} (hL : 1 ≤ L) (N : ℕ)
    {F η : Vec 2 → ℝ}
    (hF_int : IntegrableOn F (supercellOpen 2 L) volume)
    (hF_per : IsPeriodicOnSupercell L F)
    (hη_meas : Measurable η) {C : ℝ} (hη_bdd : ∀ x, ‖η x‖ ≤ C) :
    IntegrableOn (fun x => F x * η x) (periodicBox2D L N) volume ∧
      (∫ x in periodicBox2D L N, F x * η x) =
        ∫ y in supercellOpen 2 L,
          F y * (∑ m ∈ cellIndexFinset N, η (y + intShiftVec L m)) := by
  have hF_half : IntegrableOn F (supercellHalfOpen2D L) volume :=
    (integrableOn_congr_set_ae (supercellHalfOpen_ae_eq_supercellOpen L)).mpr hF_int
  have hterm_cell : ∀ m : ℤ × ℤ,
      IntegrableOn (fun y => F y * η (y + intShiftVec L m)) (supercellHalfOpen2D L) volume := by
    intro m
    have hη_shift : Measurable (fun y => η (y + intShiftVec L m)) :=
      hη_meas.comp (measurable_id.add measurable_const)
    simpa [IntegrableOn, mul_comm] using
      hF_half.bdd_mul hη_shift.aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun y => hη_bdd (y + intShiftVec L m))
  have hterm_open : ∀ m : ℤ × ℤ,
      IntegrableOn (fun y => F y * η (y + intShiftVec L m)) (supercellOpen 2 L) volume := by
    intro m
    exact (integrableOn_congr_set_ae (supercellHalfOpen_ae_eq_supercellOpen L)).mp (hterm_cell m)
  let g : (ℤ × ℤ) → Vec 2 → ℝ := fun m x =>
    (supercellHalfOpen2D L).indicator (fun y => F y * η (y + intShiftVec L m))
      (x - intShiftVec L m)
  have hg_int : ∀ m : ℤ × ℤ, Integrable (g m) volume := by
    intro m
    exact ((hterm_cell m).integrable_indicator
      (measurableSet_supercellHalfOpen2D L)).comp_sub_right (intShiftVec L m)
  have hbox_eq :
      (periodicBox2D L N).indicator (fun x => F x * η x) =
        fun x => ∑ m ∈ cellIndexFinset N, g m x := by
    funext x
    rw [indicator_periodicBox2D_eq_sum hL N (fun x => F x * η x) x]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [g]
    congr 1
    funext y
    rw [hF_per.add_intShiftVec y m]
  have hbox_int : IntegrableOn (fun x => F x * η x) (periodicBox2D L N) volume := by
    rw [← integrable_indicator_iff (measurableSet_periodicBox2D L N), hbox_eq]
    exact integrable_finsetSum (cellIndexFinset N) (fun m _ => hg_int m)
  refine ⟨hbox_int, ?_⟩
  rw [← integral_indicator (measurableSet_periodicBox2D L N), hbox_eq,
    integral_finsetSum (cellIndexFinset N) (fun m _ => hg_int m)]
  have hterm_int_eq : ∀ m ∈ cellIndexFinset N,
      (∫ x, g m x) = ∫ y in supercellOpen 2 L, F y * η (y + intShiftVec L m) := by
    intro m _
    dsimp [g]
    rw [integral_sub_right_eq_self
      ((supercellHalfOpen2D L).indicator (fun y => F y * η (y + intShiftVec L m)))
      (intShiftVec L m),
      integral_indicator (measurableSet_supercellHalfOpen2D L)]
    exact setIntegral_congr_set (supercellHalfOpen_ae_eq_supercellOpen L)
  rw [Finset.sum_congr rfl hterm_int_eq,
    ← integral_finsetSum (cellIndexFinset N) (fun m _ => hterm_open m)]
  refine setIntegral_congr_fun (measurableSet_supercellOpen 2 L) fun y _ => ?_
  rw [Finset.mul_sum]

/-- Specializing `integrableOn_and_setIntegral_periodicBox2D_mul` to $\eta = 1$:
an $L$-periodic function integrable on $(0, L)^2$ is integrable on `periodicBox2D L N`
with integral equal to $(2 N + 1)^2$ times its integral on $(0, L)^2$. -/
theorem integrableOn_and_setIntegral_periodicBox2D {L : ℕ} (hL : 1 ≤ L) (N : ℕ)
    {F : Vec 2 → ℝ}
    (hF_int : IntegrableOn F (supercellOpen 2 L) volume)
    (hF_per : IsPeriodicOnSupercell L F) :
    IntegrableOn F (periodicBox2D L N) volume ∧
      (∫ x in periodicBox2D L N, F x) =
        ((cellIndexFinset N).card : ℝ) * ∫ y in supercellOpen 2 L, F y := by
  have h := integrableOn_and_setIntegral_periodicBox2D_mul hL N (η := fun _ => (1 : ℝ))
    hF_int hF_per measurable_const (C := 1) (fun _ => by simp)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, integral_mul_const, mul_comm]

/-- Every compact set $K \subset \mathbb{R}^2$ is contained in `periodicBox2D L N` for some $N$. -/
lemma exists_subset_periodicBox2D_of_isCompact {L : ℕ} (hL : 1 ≤ L)
    {K : Set (Vec 2)} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ periodicBox2D L N := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine ⟨N, ?_⟩
  intro x hx i _
  have hxi : |x i| ≤ R := (norm_le_pi_norm x i).trans (hR x hx)
  rw [abs_le] at hxi
  have hNL : (N : ℝ) ≤ (N : ℝ) * (L : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg N) hL1
  have hN1L : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) * (L : ℝ) :=
    le_mul_of_one_le_right (by positivity) hL1
  exact ⟨by linarith, by linarith⟩

/-- An $L$-periodic function that is integrable on $(0, L)^2$ is locally integrable on $\mathbb{R}^2$. -/
theorem locallyIntegrable_of_isPeriodicOnSupercell {L : ℕ} (hL : 1 ≤ L)
    {F : Vec 2 → ℝ}
    (hF_int : IntegrableOn F (supercellOpen 2 L) volume)
    (hF_per : IsPeriodicOnSupercell L F) :
    LocallyIntegrable F volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨N, hKN⟩ := exists_subset_periodicBox2D_of_isCompact hL hK
  exact (integrableOn_and_setIntegral_periodicBox2D hL N hF_int hF_per).1.mono_set hKN

/-- Global test-function folding identity: for any $L$-periodic function $F$ integrable on
$(0, L)^2$ and any continuous compactly supported $\eta$ with $\mathrm{tsupport}\,\eta \subseteq
\mathrm{periodicBox2D}\,L\,N$,
$\int_{\mathbb{R}^2} F(x) \eta(x)\,dx = \int_{(0, L)^2} F(y) \sum_{m \in [-N, N]^2} \eta(y + m L)\,dy$. -/
theorem integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBox2D
    {L : ℕ} (hL : 1 ≤ L) (N : ℕ) {F η : Vec 2 → ℝ}
    (hF_int : IntegrableOn F (supercellOpen 2 L) volume)
    (hF_per : IsPeriodicOnSupercell L F)
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ periodicBox2D L N) :
    (∫ x, F x * η x) =
      ∫ y in supercellOpen 2 L,
        F y * (∑ m ∈ cellIndexFinset N, η (y + intShiftVec L m)) := by
  obtain ⟨C, hC⟩ := (hη_supp.isCompact.image hη_cont).isBounded.exists_norm_le
  have hη_bdd : ∀ x, ‖η x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ tsupport η
    · exact (hC (η x) ⟨x, hx, rfl⟩).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right C 0
  have h := integrableOn_and_setIntegral_periodicBox2D_mul hL N hF_int hF_per
    hη_cont.measurable hη_bdd
  rw [← h.2, ← integral_indicator (measurableSet_periodicBox2D L N)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ periodicBox2D L N
  · simp [hx]
  · have hx_not : x ∉ tsupport η := fun hmem => hx (hη_sub hmem)
    simp [hx, image_eq_zero_of_notMem_tsupport hx_not]

/-- An $L$-periodic function in $L^p((0, L)^2)$ belongs to $L^p$ on every `periodicBox2D L N`. -/
theorem memLp_periodicBox2D_of_isPeriodicOnSupercell {L : ℕ} (hL : 1 ≤ L) (N : ℕ)
    {p : ℝ≥0∞} {F : Vec 2 → ℝ}
    (hF_lp : MemLp F p (volume.restrict (supercellOpen 2 L)))
    (hF_per : IsPeriodicOnSupercell L F) :
    MemLp F p (volume.restrict (periodicBox2D L N)) := by
  have hF_half : MemLp F p (volume.restrict (supercellHalfOpen2D L)) := by
    unfold supercellHalfOpen2D
    rwa [Measure.restrict_congr_set (supercellHalfOpen_ae_eq_supercellOpen L)]
  have hF_ind : MemLp ((supercellHalfOpen2D L).indicator F) p volume :=
    (memLp_indicator_iff_restrict (measurableSet_supercellHalfOpen2D L)).mpr hF_half
  let g : (ℤ × ℤ) → Vec 2 → ℝ := fun m x =>
    (supercellHalfOpen2D L).indicator F (x - intShiftVec L m)
  have hg_lp : ∀ m : ℤ × ℤ, MemLp (g m) p volume := by
    intro m
    exact hF_ind.comp_measurePreserving (measurePreserving_sub_right volume (intShiftVec L m))
  have hbox_eq : (periodicBox2D L N).indicator F = fun x => ∑ m ∈ cellIndexFinset N, g m x := by
    funext x
    rw [indicator_periodicBox2D_eq_sum hL N F x]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [g]
    congr 1
    funext y
    exact hF_per.add_intShiftVec y m
  have hsum_lp : MemLp ((periodicBox2D L N).indicator F) p volume := by
    rw [hbox_eq]
    exact memLp_finsetSum (cellIndexFinset N) (fun m _ => hg_lp m)
  exact (memLp_indicator_iff_restrict (measurableSet_periodicBox2D L N)).mp hsum_lp

/-! ## 2. Weak limits keep the global weak gradient -/

/-- If a sequence of $L$-periodic functions $(u_k, D_k)$ has global weak gradient
`HasWeakGradientOn Set.univ (u k) (D k)` and converges weakly in $L^2((0, L)^2)$ to
$L$-periodic functions $(u_\infty, D_\infty)$, then $(u_\infty, D_\infty)$ also satisfies
`HasWeakGradientOn Set.univ u_inf D_inf`. -/
theorem hasWeakGradientOn_univ_of_tendstoWeaklyL2On {L : ℕ} (hL : 1 ≤ L)
    {u : ℕ → Vec 2 → ℝ} {D : ℕ → Vec 2 → Vec 2}
    {u_inf : Vec 2 → ℝ} {D_inf : Vec 2 → Vec 2}
    (hu_lp : ∀ k, MemLp (u k) 2 (volume.restrict (supercellOpen 2 L)))
    (hD_lp : ∀ k b, MemLp (fun x => D k x b) 2 (volume.restrict (supercellOpen 2 L)))
    (hu_per : ∀ k, IsPeriodicOnSupercell L (u k))
    (hD_per : ∀ k b, IsPeriodicOnSupercell L (fun x => D k x b))
    (hwg : ∀ k, HasWeakGradientOn Set.univ (u k) (D k))
    (hu_inf_lp : MemLp u_inf 2 (volume.restrict (supercellOpen 2 L)))
    (hD_inf_lp : ∀ b, MemLp (fun x => D_inf x b) 2 (volume.restrict (supercellOpen 2 L)))
    (hu_inf_per : IsPeriodicOnSupercell L u_inf)
    (hD_inf_per : ∀ b, IsPeriodicOnSupercell L (fun x => D_inf x b))
    (hu_weak : GClosure.Compactness.TendstoWeaklyL2On
      (volume.restrict (supercellOpen 2 L)) u u_inf)
    (hD_weak : ∀ b, GClosure.Compactness.TendstoWeaklyL2On
      (volume.restrict (supercellOpen 2 L))
      (fun k x => D k x b) (fun x => D_inf x b)) :
    HasWeakGradientOn Set.univ u_inf D_inf := by
  let : IsFiniteMeasure (volume.restrict (supercellOpen 2 L)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_supercell L)
  intro b φ hφ hφc _
  rw [setIntegral_univ, setIntegral_univ]
  obtain ⟨N, hN⟩ := exists_subset_periodicBox2D_of_isCompact hL hφc.isCompact
  have hdφ_cont : Continuous (fun x => (fderiv ℝ φ x) (basisVec b)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) (basisVec b)) :=
    hφc.fderiv_apply (𝕜 := ℝ) (basisVec b)
  have hdφ_sub : tsupport (fun x => (fderiv ℝ φ x) (basisVec b)) ⊆ periodicBox2D L N :=
    (tsupport_fderiv_apply_subset ℝ (basisVec b)).trans hN
  let Ψ : Vec 2 → ℝ := fun y => ∑ m ∈ cellIndexFinset N, φ (y + intShiftVec L m)
  let Ψb : Vec 2 → ℝ := fun y =>
    ∑ m ∈ cellIndexFinset N, (fderiv ℝ φ (y + intShiftVec L m)) (basisVec b)
  have hΨ_cont : Continuous Ψ :=
    continuous_finsetSum _ fun m _ => hφ.continuous.comp (continuous_id.add continuous_const)
  have hΨb_cont : Continuous Ψb :=
    continuous_finsetSum _ fun m _ => hdφ_cont.comp (continuous_id.add continuous_const)
  have hK_cell : IsCompact (Set.Icc (0 : Vec 2) (fun _ => (L : ℝ))) := isCompact_Icc
  have hcell_sub : supercellOpen 2 L ⊆ Set.Icc (0 : Vec 2) (fun _ => (L : ℝ)) := by
    intro y hy
    exact ⟨fun i => (hy i).1.le, fun i => (hy i).2.le⟩
  have hΨ_lp : MemLp Ψ 2 (volume.restrict (supercellOpen 2 L)) := by
    obtain ⟨C, hC⟩ := (hK_cell.image hΨ_cont).isBounded.exists_norm_le
    exact MemLp.of_bound hΨ_cont.aestronglyMeasurable.restrict C
      ((ae_restrict_iff' (measurableSet_supercellOpen 2 L)).mpr
        (Filter.Eventually.of_forall fun y hy => hC (Ψ y) ⟨y, hcell_sub hy, rfl⟩))
  have hΨb_lp : MemLp Ψb 2 (volume.restrict (supercellOpen 2 L)) := by
    obtain ⟨C, hC⟩ := (hK_cell.image hΨb_cont).isBounded.exists_norm_le
    exact MemLp.of_bound hΨb_cont.aestronglyMeasurable.restrict C
      ((ae_restrict_iff' (measurableSet_supercellOpen 2 L)).mpr
        (Filter.Eventually.of_forall fun y hy => hC (Ψb y) ⟨y, hcell_sub hy, rfl⟩))
  have hk_id : ∀ k : ℕ,
      (∫ y in supercellOpen 2 L, u k y * Ψb y) =
        -(∫ y in supercellOpen 2 L, D k y b * Ψ y) := by
    intro k
    have hlhs := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBox2D hL N
      ((hu_lp k).integrable one_le_two) (hu_per k) hdφ_cont hdφ_supp hdφ_sub
    have hrhs := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBox2D hL N
      ((hD_lp k b).integrable one_le_two) (hD_per k b) hφ.continuous hφc hN
    have hwk := hwg k b φ hφ hφc (Set.subset_univ _)
    rw [setIntegral_univ, setIntegral_univ] at hwk
    rw [← hlhs, ← hrhs]
    exact hwk
  have hlhs_lim : Tendsto (fun k => ∫ y in supercellOpen 2 L, u k y * Ψb y)
      atTop (𝓝 (∫ y in supercellOpen 2 L, u_inf y * Ψb y)) :=
    hu_weak Ψb hΨb_lp
  have hrhs_lim' : Tendsto (fun k => -(∫ y in supercellOpen 2 L, D k y b * Ψ y))
      atTop (𝓝 (-(∫ y in supercellOpen 2 L, D_inf y b * Ψ y))) :=
    (hD_weak b Ψ hΨ_lp).neg
  have hcell_eq :
      (∫ y in supercellOpen 2 L, u_inf y * Ψb y) =
        -(∫ y in supercellOpen 2 L, D_inf y b * Ψ y) :=
    tendsto_nhds_unique (by simpa only [hk_id] using hlhs_lim) hrhs_lim'
  have hlhs_inf := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBox2D hL N
    (hu_inf_lp.integrable one_le_two) hu_inf_per hdφ_cont hdφ_supp hdφ_sub
  have hrhs_inf := integral_mul_eq_setIntegral_sum_of_tsupport_subset_periodicBox2D hL N
    ((hD_inf_lp b).integrable one_le_two) (hD_inf_per b) hφ.continuous hφc hN
  rw [hlhs_inf, hrhs_inf]
  exact hcell_eq

/-! ## 3. Auxiliary box inclusion -/

lemma closedBall_cthickening_subset_periodicBox2D {L : ℕ} (hL : 1 ≤ L)
    {x : Vec 2} (hx : x ∈ supercellOpen 2 L) {r : ℝ} (hr : r ≤ 1 / 2)
    {z : Vec 2} (hz : z ∈ closedBall x r) :
    z ∈ periodicBox2D L 3 := by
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

/-! ## 4. Smooth $L^4((0, L)^2)$ Poincaré inequality -/

/-- 1D FTC + Cauchy-Schwarz quartic oscillation estimate on $(0, L)$:
for any $C^1$ function $g : \mathbb{R} \to \mathbb{R}$ and any $s, t \in (0, L)$,
$(g(t) - g(s))^4 \le L^3 \int_{r \in (0, L)} (g'(r))^4\,dr$. -/
theorem pow_four_sub_le_setIntegral_deriv_pow_four {L : ℝ} (hL : 0 ≤ L)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {s t : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) L) (ht : t ∈ Set.Ioo (0 : ℝ) L) :
    (g t - g s) ^ 4 ≤ L ^ 3 * ∫ r in Set.Ioo (0 : ℝ) L, (deriv g r) ^ 4 := by
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hderiv_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have h1d : ∀ a b : ℝ, a ≤ b → a ∈ Set.Ioo (0 : ℝ) L → b ∈ Set.Ioo (0 : ℝ) L →
      (g b - g a) ^ 2 ≤ L * ∫ r in Set.Ioo (0 : ℝ) L, (deriv g r) ^ 2 := by
    intro a b hab ha hb
    have hftc : g b - g a = ∫ r in a..b, deriv g r := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hg_diff.differentiableAt.hasDerivAt)
        (hderiv_cont.intervalIntegrable a b)]
    have hcs := EllipticPdes.Analysis.sq_intervalIntegral_le hab hderiv_cont.continuousOn
    rw [← hftc, intervalIntegral.integral_of_le hab] at hcs
    have hsub : Set.Ioc a b ⊆ Set.Ioo (0 : ℝ) L :=
      fun r hr => ⟨lt_trans ha.1 hr.1, lt_of_le_of_lt hr.2 hb.2⟩
    have hint2 : IntegrableOn (fun r => (deriv g r) ^ 2) (Set.Ioo (0 : ℝ) L) volume :=
      (hderiv_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hmono : (∫ r in Set.Ioc a b, (deriv g r) ^ 2) ≤ ∫ r in Set.Ioo (0 : ℝ) L, (deriv g r) ^ 2 :=
      setIntegral_mono_set hint2 (Filter.Eventually.of_forall fun r => sq_nonneg _)
        hsub.eventuallyLE
    calc
      (g b - g a) ^ 2 ≤ (b - a) * ∫ r in Set.Ioc a b, (deriv g r) ^ 2 := hcs
      _ ≤ L * ∫ r in Set.Ioo (0 : ℝ) L, (deriv g r) ^ 2 :=
        mul_le_mul (by linarith [ha.1, hb.2]) hmono
          (setIntegral_nonneg measurableSet_Ioc fun r _ => sq_nonneg _) hL
  have hsq : (g t - g s) ^ 2 ≤ L * ∫ r in Set.Ioo (0 : ℝ) L, (deriv g r) ^ 2 := by
    rcases le_total s t with hst | hts
    · exact h1d s t hst hs ht
    · rw [show (g t - g s) ^ 2 = (g s - g t) ^ 2 by ring]
      exact h1d t s hts ht hs
  have hint4 : MemLp (fun r => (deriv g r) ^ 2) 2 (volume.restrict (Set.Ioo (0 : ℝ) L)) := by
    have hIcc : IntegrableOn (fun r => ((deriv g r) ^ 2) ^ 2) (Set.Ioo (0 : ℝ) L) volume :=
      ((hderiv_cont.pow 2).pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    exact (memLp_two_iff_integrable_sq (hderiv_cont.pow 2).aestronglyMeasurable.restrict).mpr hIcc
  have hvol_ne : volume (Set.Ioo (0 : ℝ) L) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hcs2 := EllipticPdes.Analysis.sq_setIntegral_le_measureReal_mul hvol_ne hint4
  have hmeas_real : volume.real (Set.Ioo (0 : ℝ) L) = L := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL]
  rw [hmeas_real] at hcs2
  have hpow4_eq : (∫ r in Set.Ioo (0 : ℝ) L, ((deriv g r) ^ 2) ^ 2) =
      ∫ r in Set.Ioo (0 : ℝ) L, (deriv g r) ^ 4 :=
    setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
  rw [hpow4_eq] at hcs2
  calc
    (g t - g s) ^ 4 = ((g t - g s) ^ 2) ^ 2 := by ring
    _ ≤ (L * ∫ r in Set.Ioo (0 : ℝ) L, (deriv g r) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = L ^ 2 * (∫ r in Set.Ioo (0 : ℝ) L, (deriv g r) ^ 2) ^ 2 := by ring
    _ ≤ L ^ 2 * (L * ∫ r in Set.Ioo (0 : ℝ) L, (deriv g r) ^ 4) :=
      mul_le_mul_of_nonneg_left hcs2 (sq_nonneg L)
    _ = L ^ 3 * ∫ r in Set.Ioo (0 : ℝ) L, (deriv g r) ^ 4 := by ring

lemma add_pow_four_le_eight (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have h2 : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  calc
    (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ ≤ 4 * (a ^ 2 + b ^ 2) ^ 2 := by linarith
    _ ≤ 8 * (a ^ 4 + b ^ 4) := by linarith

/-- Parametric slice integrability on `supercellOpen (n + 1) L`: if `f` is integrable on
`supercellOpen (n + 1) L`, then `z ↦ ∫ t in Ioo 0 L, f (i.insertNth t z)` is integrable on
`supercellOpen n L`. -/
theorem integrableOn_supercellOpen_slice {n : ℕ} (i : Fin (n + 1)) (L : ℝ)
    {f : Vec (n + 1) → ℝ} (hf : IntegrableOn f (supercellOpen (n + 1) L)) :
    IntegrableOn (fun z : Vec n => ∫ t in Set.Ioo (0 : ℝ) L, f (i.insertNth t z))
      (supercellOpen n L) := by
  let g : Vec (n + 1) → ℝ := (supercellOpen (n + 1) L).indicator f
  have hg : Integrable g (volume : Measure (Vec (n + 1))) :=
    hf.integrable_indicator (measurableSet_supercellOpen (n + 1) L)
  let μ : ∀ _ : Fin (n + 1), Measure ℝ := fun _ => volume
  have hmp := measurePreserving_piFinSuccAbove μ i
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hvol : (volume : Measure (Vec (n + 1))) = Measure.pi μ := volume_pi
  have hf' : Integrable (fun p => g (e.symm p))
      ((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) := by
    have hpi : Integrable g (Measure.pi μ) := by rwa [← hvol]
    exact hmp.symm.integrable_comp_of_integrable hpi
  have hslice_int : Integrable (fun z : Vec n => ∫ t : ℝ, g (i.insertNth t z))
      (volume : Measure (Vec n)) := by
    have h1 := hf'.integral_prod_right
    rwa [← (volume_pi : (volume : Measure (Vec n)) = Measure.pi fun j => μ (i.succAbove j))] at h1
  refine (hslice_int.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [(ae_restrict_iff' (measurableSet_supercellOpen n L)).mpr
    (Filter.Eventually.of_forall fun z hz => hz)] with z hz
  have hpt : (fun t : ℝ => g (i.insertNth t z)) =
      (Set.Ioo (0 : ℝ) L).indicator (fun t => f (i.insertNth t z)) := by
    ext t
    dsimp [g]
    have hmem : i.insertNth t z ∈ supercellOpen (n + 1) L ↔ t ∈ Set.Ioo (0 : ℝ) L := by
      simp [mem_supercellOpen_insertNth_iff, hz]
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) L
    · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]
  rw [hpt, integral_indicator measurableSet_Ioo]

set_option maxHeartbeats 400000 in
/-- 2D quartic Poincaré inequality on $(0, L)^2$ for smooth functions $w : \mathrm{Vec}\,2 \to \mathbb{R}$. -/
theorem smooth_poincare_pow_four_supercellOpen {L : ℕ} (hL : 1 ≤ L)
    {w : Vec 2 → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    let avg : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∫ y in supercellOpen 2 L, w y
    (∫ x in supercellOpen 2 L, (w x - avg) ^ 4) ≤
      8 * (L : ℝ) ^ 4 * ∫ x in supercellOpen 2 L,
        (((fderiv ℝ w x) (basisVec 0)) ^ 4 + ((fderiv ℝ w x) (basisVec 1)) ^ 4) := by
  intro avg
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  have hLnn : (0 : ℝ) ≤ (L : ℝ) := hLpos.le
  let Q := supercellOpen 2 (L : ℝ)
  have hQ_meas : MeasurableSet Q := measurableSet_supercellOpen 2 (L : ℝ)
  have hQ_compact : IsCompact (Set.Icc (0 : Vec 2) (fun _ => (L : ℝ))) := isCompact_Icc
  have hQ_sub : Q ⊆ Set.Icc (0 : Vec 2) (fun _ => (L : ℝ)) :=
    fun x hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
  have hw_cont : Continuous w := hw.continuous
  let d₀ : Vec 2 → ℝ := fun x => (fderiv ℝ w x) (basisVec 0)
  let d₁ : Vec 2 → ℝ := fun x => (fderiv ℝ w x) (basisVec 1)
  have hd₀_cont : Continuous d₀ := (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₁_cont : Continuous d₁ := (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₀4_int : IntegrableOn (fun x => (d₀ x) ^ 4) Q volume :=
    (hd₀_cont.pow 4).continuousOn.integrableOn_compact hQ_compact |>.mono_set hQ_sub
  have hd₁4_int : IntegrableOn (fun x => (d₁ x) ^ 4) Q volume :=
    (hd₁_cont.pow 4).continuousOn.integrableOn_compact hQ_compact |>.mono_set hQ_sub
  -- Slice integrals along coordinate 0 and coordinate 1
  let g₂ : ℝ → ℝ := fun t => ∫ s in Set.Ioo (0 : ℝ) (L : ℝ), (d₀ ((0 : Fin 2).insertNth s ![t])) ^ 4
  let g₁ : ℝ → ℝ := fun s => ∫ t in Set.Ioo (0 : ℝ) (L : ℝ), (d₁ ((1 : Fin 2).insertNth t ![s])) ^ 4
  have hg₂_int : IntegrableOn g₂ (Set.Ioo (0 : ℝ) (L : ℝ)) volume := by
    have hslice := integrableOn_supercellOpen_slice (0 : Fin 2) (L : ℝ) hd₀4_int
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have h_pre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Ioo (0 : ℝ) (L : ℝ)) =
        supercellOpen 1 (L : ℝ) := by
      ext z; simp [supercellOpen, Unique.forall_iff]
    rw [← h_pre] at hslice
    have hslice' : IntegrableOn (g₂ ∘ MeasurableEquiv.funUnique (Fin 1) ℝ)
        ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Ioo (0 : ℝ) (L : ℝ))) volume := by
      refine hslice.congr_fun (fun z _ => ?_) (h_pre.symm ▸ measurableSet_supercellOpen 1 (L : ℝ))
      dsimp [g₂, Function.comp_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      have heq : z = ![(MeasurableEquiv.funUnique (Fin 1) ℝ) z] := by
        ext j; fin_cases j; rfl
      rw [← heq]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).mp hslice'
  have hg₁_int : IntegrableOn g₁ (Set.Ioo (0 : ℝ) (L : ℝ)) volume := by
    have hslice := integrableOn_supercellOpen_slice (1 : Fin 2) (L : ℝ) hd₁4_int
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have h_pre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Ioo (0 : ℝ) (L : ℝ)) =
        supercellOpen 1 (L : ℝ) := by
      ext z; simp [supercellOpen, Unique.forall_iff]
    rw [← h_pre] at hslice
    have hslice' : IntegrableOn (g₁ ∘ MeasurableEquiv.funUnique (Fin 1) ℝ)
        ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Ioo (0 : ℝ) (L : ℝ))) volume := by
      refine hslice.congr_fun (fun z _ => ?_) (h_pre.symm ▸ measurableSet_supercellOpen 1 (L : ℝ))
      dsimp [g₁, Function.comp_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      have heq : z = ![(MeasurableEquiv.funUnique (Fin 1) ℝ) z] := by
        ext j; fin_cases j; rfl
      rw [← heq]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).mp hslice'
  -- Pointwise 2D oscillation bound for `x, y ∈ Q`
  have hosc : ∀ x ∈ Q, ∀ y ∈ Q,
      (w x - w y) ^ 4 ≤ 8 * (L : ℝ) ^ 3 * g₂ (x 1) + 8 * (L : ℝ) ^ 3 * g₁ (y 0) := by
    intro x hx y hy
    let z : Vec 2 := ![y 0, x 1]
    have hsplit : w x - w y = (w x - w z) + (w z - w y) := by ring
    -- First step: vary coordinate 0 with coordinate 1 fixed at `x 1`
    let z₀ : Vec 1 := ![x 1]
    let c₀ : ℝ → Vec 2 := fun s => (0 : Fin 2).insertNth s z₀
    have hc₀_eq : c₀ = fun s => c₀ 0 + s • basisVec (0 : Fin 2) := by
      ext s j; fin_cases j <;> simp [c₀, z₀, basisVec]
    have hc₀_smooth : ContDiff ℝ 1 c₀ := by
      rw [hc₀_eq]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hc₀_deriv : ∀ s : ℝ, HasDerivAt c₀ (basisVec (0 : Fin 2)) s := by
      intro s
      rw [hc₀_eq]
      simpa using ((hasDerivAt_id s).smul_const (basisVec (0 : Fin 2))).const_add (c₀ 0)
    let h₀ : ℝ → ℝ := w ∘ c₀
    have hh₀_smooth : ContDiff ℝ 1 h₀ := (hw.of_le (by simp)).comp hc₀_smooth
    have hh₀_deriv : ∀ s : ℝ, deriv h₀ s = d₀ (c₀ s) := by
      intro s
      have hc := ((hw.differentiable (by simp)).differentiableAt (x := c₀ s)).hasFDerivAt.comp_hasDerivAt
        s (hc₀_deriv s)
      exact hc.deriv
    have hx_eq : c₀ (x 0) = x := by ext i; fin_cases i <;> rfl
    have hz_eq0 : c₀ (y 0) = z := by ext i; fin_cases i <;> rfl
    have hstep0 : (w x - w z) ^ 4 ≤ (L : ℝ) ^ 3 * g₂ (x 1) := by
      have h := pow_four_sub_le_setIntegral_deriv_pow_four hLnn hh₀_smooth (hy 0) (hx 0)
      simpa only [h₀, Function.comp_apply, hx_eq, hz_eq0, hh₀_deriv, c₀, g₂, z₀] using h
    -- Second step: vary coordinate 1 with coordinate 0 fixed at `y 0`
    let z₁ : Vec 1 := ![y 0]
    let c₁ : ℝ → Vec 2 := fun t => (1 : Fin 2).insertNth t z₁
    have hc₁_eq : c₁ = fun t => c₁ 0 + t • basisVec (1 : Fin 2) := by
      ext t j
      fin_cases j
      · change y 0 = y 0 + t * 0
        ring
      · change t = 0 + t * 1
        ring
    have hc₁_smooth : ContDiff ℝ 1 c₁ := by
      rw [hc₁_eq]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hc₁_deriv : ∀ t : ℝ, HasDerivAt c₁ (basisVec (1 : Fin 2)) t := by
      intro t
      rw [hc₁_eq]
      simpa using ((hasDerivAt_id t).smul_const (basisVec (1 : Fin 2))).const_add (c₁ 0)
    let h₁ : ℝ → ℝ := w ∘ c₁
    have hh₁_smooth : ContDiff ℝ 1 h₁ := (hw.of_le (by simp)).comp hc₁_smooth
    have hh₁_deriv : ∀ t : ℝ, deriv h₁ t = d₁ (c₁ t) := by
      intro t
      have hc := ((hw.differentiable (by simp)).differentiableAt (x := c₁ t)).hasFDerivAt.comp_hasDerivAt
        t (hc₁_deriv t)
      exact hc.deriv
    have hz_eq1 : c₁ (x 1) = z := by ext i; fin_cases i <;> rfl
    have hy_eq : c₁ (y 1) = y := by ext i; fin_cases i <;> rfl
    have hstep1 : (w z - w y) ^ 4 ≤ (L : ℝ) ^ 3 * g₁ (y 0) := by
      have h := pow_four_sub_le_setIntegral_deriv_pow_four hLnn hh₁_smooth (hy 1) (hx 1)
      simpa only [h₁, Function.comp_apply, hz_eq1, hy_eq, hh₁_deriv, c₁, g₁, z₁] using h
    calc
      (w x - w y) ^ 4 = ((w x - w z) + (w z - w y)) ^ 4 := by rw [hsplit]
      _ ≤ 8 * ((w x - w z) ^ 4 + (w z - w y) ^ 4) := add_pow_four_le_eight _ _
      _ ≤ 8 * ((L : ℝ) ^ 3 * g₂ (x 1) + (L : ℝ) ^ 3 * g₁ (y 0)) := by linarith
      _ = 8 * (L : ℝ) ^ 3 * g₂ (x 1) + 8 * (L : ℝ) ^ 3 * g₁ (y 0) := by ring
  -- Evaluate `∫ y in Q, g₁ (y 0)` and `∫ x in Q, g₂ (x 1)`
  have h1_int_Ioo : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) (L : ℝ)) volume :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h1_val_Ioo : (∫ _ in Set.Ioo (0 : ℝ) (L : ℝ), (1 : ℝ)) = (L : ℝ) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hLnn,
      smul_eq_mul, mul_one]
  have hg₁_Q_int : IntegrableOn (fun y : Vec 2 => g₁ (y 0)) Q volume := by
    simpa using integrableOn_supercellOpen_two_mul (L : ℝ) hg₁_int h1_int_Ioo
  have hg₂_Q_int : IntegrableOn (fun x : Vec 2 => g₂ (x 1)) Q volume := by
    simpa using integrableOn_supercellOpen_two_mul (L : ℝ) h1_int_Ioo hg₂_int
  have hg₁_Q_eq : (∫ y in Q, g₁ (y 0)) = (L : ℝ) * ∫ x in Q, (d₁ x) ^ 4 := by
    have hmul := integral_supercellOpen_two_mul (L : ℝ) hg₁_int h1_int_Ioo
    simp only [mul_one, h1_val_Ioo] at hmul
    rw [hmul, mul_comm, integral_supercellOpen_peel_coord (1 : Fin 2) (L : ℝ) hd₁4_int]
    congr 1
    have hslice := integrableOn_supercellOpen_slice (1 : Fin 2) (L : ℝ) hd₁4_int
    rw [integral_supercellOpen_one (L : ℝ) hslice]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    have heq : (![s] : Vec 1) = (0 : Fin 1).insertNth s default := by ext j; fin_cases j; rfl
    rw [heq]
  have hg₂_Q_eq : (∫ x in Q, g₂ (x 1)) = (L : ℝ) * ∫ x in Q, (d₀ x) ^ 4 := by
    have hmul := integral_supercellOpen_two_mul (L : ℝ) h1_int_Ioo hg₂_int
    simp only [one_mul, h1_val_Ioo] at hmul
    rw [hmul, integral_supercellOpen_peel_coord (0 : Fin 2) (L : ℝ) hd₀4_int]
    congr 1
    have hslice := integrableOn_supercellOpen_slice (0 : Fin 2) (L : ℝ) hd₀4_int
    rw [integral_supercellOpen_one (L : ℝ) hslice]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    have heq : (![t] : Vec 1) = (0 : Fin 1).insertNth t default := by ext j; fin_cases j; rfl
    rw [heq]
  -- Pointwise bound on `(w x - avg) ^ 4` via Cauchy-Schwarz on `Q`
  have hvolQ_ne : volume Q ≠ ⊤ := finite_volume_supercell L
  have hvolQ_real : volume.real Q = (L : ℝ) ^ 2 := by
    rw [Measure.real, volume_toReal_supercellOpen 2 hLnn]
  have hw_int : IntegrableOn w Q volume :=
    hw_cont.continuousOn.integrableOn_compact hQ_compact |>.mono_set hQ_sub
  have hpt_avg : ∀ x ∈ Q,
      (w x - avg) ^ 4 ≤
        8 * (L : ℝ) ^ 3 * g₂ (x 1) +
          ((L : ℝ) ^ 2)⁻¹ * (8 * (L : ℝ) ^ 3 * ∫ y in Q, g₁ (y 0)) := by
    intro x hx
    have hwx_int : IntegrableOn (fun _ : Vec 2 => w x) Q volume := integrableOn_const hvolQ_ne
    have hdiff_id : w x - avg = ((L : ℝ) ^ 2)⁻¹ * ∫ y in Q, (w x - w y) := by
      change w x - ((L : ℝ) ^ 2)⁻¹ * (∫ y in Q, w y) = ((L : ℝ) ^ 2)⁻¹ * ∫ y in Q, (w x - w y)
      rw [integral_sub hwx_int hw_int, setIntegral_const,
        hvolQ_real, smul_eq_mul]
      have hL2_ne : (L : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hL2_ne]
    have hdiff_lp2 : MemLp (fun y => w x - w y) 2 (volume.restrict Q) := by
      have h_int2 : IntegrableOn (fun y => (w x - w y) ^ 2) Q volume :=
        ((continuous_const.sub hw_cont).pow 2).continuousOn.integrableOn_compact hQ_compact
          |>.mono_set hQ_sub
      exact (memLp_two_iff_integrable_sq
        (continuous_const.sub hw_cont).aestronglyMeasurable.restrict).mpr h_int2
    have hdiff_sq_lp2 : MemLp (fun y => (w x - w y) ^ 2) 2 (volume.restrict Q) := by
      have h_int4 : IntegrableOn (fun y => ((w x - w y) ^ 2) ^ 2) Q volume :=
        (((continuous_const.sub hw_cont).pow 2).pow 2).continuousOn.integrableOn_compact hQ_compact
          |>.mono_set hQ_sub
      exact (memLp_two_iff_integrable_sq
        ((continuous_const.sub hw_cont).pow 2).aestronglyMeasurable.restrict).mpr h_int4
    have hcs1 := EllipticPdes.Analysis.sq_setIntegral_le_measureReal_mul hvolQ_ne hdiff_lp2
    have hcs2 := EllipticPdes.Analysis.sq_setIntegral_le_measureReal_mul hvolQ_ne hdiff_sq_lp2
    rw [hvolQ_real] at hcs1 hcs2
    have hpow4_eq : (∫ y in Q, ((w x - w y) ^ 2) ^ 2) = ∫ y in Q, (w x - w y) ^ 4 :=
      setIntegral_congr_fun hQ_meas fun y _ => by ring
    rw [hpow4_eq] at hcs2
    have havg4 : (w x - avg) ^ 4 ≤ ((L : ℝ) ^ 2)⁻¹ * ∫ y in Q, (w x - w y) ^ 4 := by
      have h1 : (∫ y in Q, (w x - w y)) ^ 4 ≤
          ((L : ℝ) ^ 2) ^ 3 * ∫ y in Q, (w x - w y) ^ 4 := by
        calc
          (∫ y in Q, (w x - w y)) ^ 4 = ((∫ y in Q, (w x - w y)) ^ 2) ^ 2 := by ring
          _ ≤ ((L : ℝ) ^ 2 * ∫ y in Q, (w x - w y) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs1 2
          _ = ((L : ℝ) ^ 2) ^ 2 * (∫ y in Q, (w x - w y) ^ 2) ^ 2 := by ring
          _ ≤ ((L : ℝ) ^ 2) ^ 2 * ((L : ℝ) ^ 2 * ∫ y in Q, (w x - w y) ^ 4) :=
            mul_le_mul_of_nonneg_left hcs2 (by positivity)
          _ = ((L : ℝ) ^ 2) ^ 3 * ∫ y in Q, (w x - w y) ^ 4 := by ring
      rw [hdiff_id, mul_pow]
      have hinv4 : (((L : ℝ) ^ 2)⁻¹) ^ 4 * ((L : ℝ) ^ 2) ^ 3 = ((L : ℝ) ^ 2)⁻¹ := by
        have hL2_ne : (L : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hL2_ne]
      calc
        (((L : ℝ) ^ 2)⁻¹) ^ 4 * (∫ y in Q, (w x - w y)) ^ 4
          ≤ (((L : ℝ) ^ 2)⁻¹) ^ 4 * (((L : ℝ) ^ 2) ^ 3 * ∫ y in Q, (w x - w y) ^ 4) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((((L : ℝ) ^ 2)⁻¹) ^ 4 * ((L : ℝ) ^ 2) ^ 3) * ∫ y in Q, (w x - w y) ^ 4 := by ring
        _ = ((L : ℝ) ^ 2)⁻¹ * ∫ y in Q, (w x - w y) ^ 4 := by rw [hinv4]
    have hdiff4_int : IntegrableOn (fun y => (w x - w y) ^ 4) Q volume :=
      ((continuous_const.sub hw_cont).pow 4).continuousOn.integrableOn_compact hQ_compact
        |>.mono_set hQ_sub
    have hconst_y_int : IntegrableOn (fun _ : Vec 2 => 8 * (L : ℝ) ^ 3 * g₂ (x 1)) Q volume :=
      integrableOn_const hvolQ_ne
    have hrhs_y_int : IntegrableOn
        (fun y : Vec 2 => 8 * (L : ℝ) ^ 3 * g₂ (x 1) + 8 * (L : ℝ) ^ 3 * g₁ (y 0)) Q volume :=
      hconst_y_int.add (hg₁_Q_int.const_mul _)
    have hint_y_le : (∫ y in Q, (w x - w y) ^ 4) ≤
        (L : ℝ) ^ 2 * (8 * (L : ℝ) ^ 3 * g₂ (x 1)) + 8 * (L : ℝ) ^ 3 * ∫ y in Q, g₁ (y 0) := by
      calc
        (∫ y in Q, (w x - w y) ^ 4)
          ≤ ∫ y in Q, (8 * (L : ℝ) ^ 3 * g₂ (x 1) + 8 * (L : ℝ) ^ 3 * g₁ (y 0)) :=
            setIntegral_mono_on hdiff4_int hrhs_y_int hQ_meas (fun y hy => hosc x hx y hy)
        _ = (∫ _ in Q, 8 * (L : ℝ) ^ 3 * g₂ (x 1)) +
              ∫ y in Q, 8 * (L : ℝ) ^ 3 * g₁ (y 0) :=
            integral_add hconst_y_int (hg₁_Q_int.const_mul _)
        _ = (L : ℝ) ^ 2 * (8 * (L : ℝ) ^ 3 * g₂ (x 1)) +
              8 * (L : ℝ) ^ 3 * ∫ y in Q, g₁ (y 0) := by
            rw [setIntegral_const, hvolQ_real, smul_eq_mul, integral_const_mul]
    have hL2_ne : (L : ℝ) ^ 2 ≠ 0 := by positivity
    calc
      (w x - avg) ^ 4 ≤ ((L : ℝ) ^ 2)⁻¹ * ∫ y in Q, (w x - w y) ^ 4 := havg4
      _ ≤ ((L : ℝ) ^ 2)⁻¹ *
            ((L : ℝ) ^ 2 * (8 * (L : ℝ) ^ 3 * g₂ (x 1)) +
              8 * (L : ℝ) ^ 3 * ∫ y in Q, g₁ (y 0)) :=
          mul_le_mul_of_nonneg_left hint_y_le (by positivity)
      _ = 8 * (L : ℝ) ^ 3 * g₂ (x 1) +
            ((L : ℝ) ^ 2)⁻¹ * (8 * (L : ℝ) ^ 3 * ∫ y in Q, g₁ (y 0)) := by
          rw [mul_add, inv_mul_cancel_left₀ hL2_ne]
  -- Integrate `hpt_avg` over `x ∈ Q`
  have hw_avg4_int : IntegrableOn (fun x => (w x - avg) ^ 4) Q volume :=
    ((hw_cont.sub continuous_const).pow 4).continuousOn.integrableOn_compact hQ_compact
      |>.mono_set hQ_sub
  have hconst_x_int : IntegrableOn
      (fun _ : Vec 2 => ((L : ℝ) ^ 2)⁻¹ * (8 * (L : ℝ) ^ 3 * ∫ y in Q, g₁ (y 0))) Q volume :=
    integrableOn_const hvolQ_ne
  have hrhs_x_int : IntegrableOn
      (fun x : Vec 2 =>
        8 * (L : ℝ) ^ 3 * g₂ (x 1) +
          ((L : ℝ) ^ 2)⁻¹ * (8 * (L : ℝ) ^ 3 * ∫ y in Q, g₁ (y 0))) Q volume :=
    (hg₂_Q_int.const_mul _).add hconst_x_int
  have hmain := setIntegral_mono_on hw_avg4_int hrhs_x_int hQ_meas hpt_avg
  rw [integral_add (hg₂_Q_int.const_mul _) hconst_x_int,
    integral_const_mul, setIntegral_const, hvolQ_real, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity : (L : ℝ) ^ 2 ≠ 0),
    hg₂_Q_eq, hg₁_Q_eq] at hmain
  change (∫ x in Q, (w x - avg) ^ 4) ≤ 8 * (L : ℝ) ^ 4 * ∫ x in Q, ((d₀ x) ^ 4 + (d₁ x) ^ 4)
  rw [integral_add hd₀4_int hd₁4_int]
  linarith

/-- If `eLpNorm f 4 μ ≤ 1` and `MemLp f 4 μ`, then `∫ x, (f x) ^ 4 ∂μ ≤ 1`. -/
lemma integral_pow_four_le_one_of_eLpNorm_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 4 μ) (hle : eLpNorm f 4 μ ≤ 1) :
    (∫ x, (f x) ^ 4 ∂μ) ≤ 1 := by
  have hf4_int : Integrable (fun x => (f x) ^ 4) μ := by
    have h := hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h
  have heq_lintegral :
      ENNReal.ofReal (∫ x, (f x) ^ 4 ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hf4_int
      (Filter.Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    have h1 : (f x) ^ 4 = |f x| ^ (4 : ℕ) := (Even.pow_abs (by decide : Even 4) (f x)).symm
    rw [h1, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ← ofReal_norm]
    norm_cast
  have heLp : eLpNorm f 4 μ = (∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) := by
    simpa using eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hf.aestronglyMeasurable
  have hlint_le : ∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ∂μ ≤ 1 := by
    calc
      ∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ∂μ
        = ((∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ))) ^ (4 : ℝ) := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      _ = (eLpNorm f 4 μ) ^ (4 : ℝ) := by rw [← heLp]
      _ ≤ 1 ^ (4 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
      _ = 1 := ENNReal.one_rpow _
  rw [← heq_lintegral] at hlint_le
  exact ENNReal.ofReal_le_one.mp hlint_le

end GClosure.Foundations
