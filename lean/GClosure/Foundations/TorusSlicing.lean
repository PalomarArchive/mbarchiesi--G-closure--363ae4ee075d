module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Torus Coordinate Slicing and Weak Derivatives

Ported and adapted from Scott Armstrong's [`CoarseGraining`](https://github.com/scottnarmstrong/CoarseGraining)
(`Homogenization/Sobolev/WeakDerivatives.lean`) and
[`AVAnomalousDiffusion`](https://github.com/scottnarmstrong/AVAnomalousDiffusion)
(`AVenhance/Infra/Torus/Slicing.lean` and `Basic.lean`).

## Main Contents
1. **Ambient Space & Open Supercells**:
   - `Vec d := Fin d → ℝ` and `supercellOpen d L := Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) L)`.
2. **Distributional Weak Partial Derivatives (`HasWeakPartialDerivOn`)**:
   - Definition via integration by parts against $C^\infty_c(U)$ test functions.
   - `HasWeakPartialDerivOn.ae_eq`: Uniqueness almost everywhere on open sets $U \subset \mathbb{R}^d$,
     proved using Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
3. **Coordinate Fubini Peeling on $\mathbb{R}^d$ and Open Supercells (`integral_peel_coord`)**:
   - Peeling the $i$-th coordinate of `Vec (n + 1)` via `measurePreserving_piFinSuccAbove`.
   - Iterated integral reduction on $(0, L)^{n+1}$ (`integral_supercellOpen_peel_coord`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Foundations

/-! ## 1. Ambient Euclidean Coordinates and Open Supercells -/

/-- Ambient Euclidean coordinate space $\mathbb{R}^d = \mathrm{Fin}\,d \to \mathbb{R}$. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- The $i$-th standard basis vector $e_i \in \mathbb{R}^d$. -/
noncomputable def basisVec {d : ℕ} (i : Fin d) : Vec d :=
  Pi.single i (1 : ℝ)

@[simp] theorem basisVec_apply {d : ℕ} (i j : Fin d) :
    basisVec i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h
    simp [basisVec]
  · simp [basisVec, h]

/-- The open cube $(0, L)^d \subset \mathbb{R}^d$ of side length $L \in \mathbb{R}$. -/
def supercellOpen (d : ℕ) (L : ℝ) : Set (Vec d) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) L}

theorem measurableSet_supercellOpen (d : ℕ) (L : ℝ) :
    MeasurableSet (supercellOpen d L) := by
  have h_eq : supercellOpen d L = Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) L) := by
    ext x
    simp [supercellOpen]
  rw [h_eq]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

theorem isOpen_supercellOpen (d : ℕ) (L : ℝ) :
    IsOpen (supercellOpen d L) := by
  have h_eq : supercellOpen d L = Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) L) := by
    ext x
    simp [supercellOpen]
  rw [h_eq]
  exact isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

/-! ## 2. Distributional Weak Partial Derivatives and Uniqueness a.e.
(Ported from `CoarseGraining/Homogenization/Sobolev/WeakDerivatives.lean`) -/

/-- `gi` is the weak $i$-th partial derivative of `u` on an open set $U \subset \mathbb{R}^d$. -/
def HasWeakPartialDerivOn {d : ℕ} (U : Set (Vec d)) (i : Fin d)
    (u gi : Vec d → ℝ) : Prop :=
  ∀ φ : Vec d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ U →
    ∫ x in U, u x * (fderiv ℝ φ x) (basisVec i) ∂MeasureTheory.volume =
      -∫ x in U, gi x * φ x ∂MeasureTheory.volume

/-- `Du` is the weak gradient of `u` on $U \subset \mathbb{R}^d$. -/
def HasWeakGradientOn {d : ℕ} (U : Set (Vec d)) (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, HasWeakPartialDerivOn U i u (fun x => Du x i)

namespace HasWeakPartialDerivOn

/-- Weak partial derivatives are unique almost everywhere on open sets $U \subset \mathbb{R}^d$. -/
theorem ae_eq {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    {i : Fin d} {u gi hi : Vec d → ℝ}
    (hgiLoc : MeasureTheory.LocallyIntegrableOn gi U MeasureTheory.volume)
    (hhiLoc : MeasureTheory.LocallyIntegrableOn hi U MeasureTheory.volume)
    (hgi : HasWeakPartialDerivOn U i u gi)
    (hhi : HasWeakPartialDerivOn U i u hi) :
    gi =ᵐ[MeasureTheory.volume.restrict U] hi := by
  have hdiff_zero :
      ∀ᵐ x ∂MeasureTheory.volume, x ∈ U → gi x - hi x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => gi x - hi x) (hgiLoc.sub hhiLoc) ?_
    intro φ hφ_smooth hφ_compact hφ_sub
    have hφ_cont : Continuous φ := hφ_smooth.continuous
    have hgi_K :
        MeasureTheory.IntegrableOn gi (tsupport φ) MeasureTheory.volume :=
      hgiLoc.integrableOn_compact_subset hφ_sub hφ_compact.isCompact
    have hhi_K :
        MeasureTheory.IntegrableOn hi (tsupport φ) MeasureTheory.volume :=
      hhiLoc.integrableOn_compact_subset hφ_sub hφ_compact.isCompact
    have hgiφ_K :
        MeasureTheory.IntegrableOn (fun x => gi x * φ x) (tsupport φ)
          MeasureTheory.volume := by
      simpa [smul_eq_mul] using
        hgi_K.smul_continuousOn hφ_cont.continuousOn hφ_compact.isCompact
    have hhiφ_K :
        MeasureTheory.IntegrableOn (fun x => hi x * φ x) (tsupport φ)
          MeasureTheory.volume := by
      simpa [smul_eq_mul] using
        hhi_K.smul_continuousOn hφ_cont.continuousOn hφ_compact.isCompact
    have hgiφ_zero :
        ∀ x ∈ U \ tsupport φ, gi x * φ x = 0 := by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport hx.2]
    have hhiφ_zero :
        ∀ x ∈ U \ tsupport φ, hi x * φ x = 0 := by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport hx.2]
    have hgi_int :
        MeasureTheory.Integrable (fun x => gi x * φ x)
          (MeasureTheory.volume.restrict U) := by
      simpa [MeasureTheory.IntegrableOn] using
        hgiφ_K.of_forall_sdiff_eq_zero hU.measurableSet hgiφ_zero
    have hhi_int :
        MeasureTheory.Integrable (fun x => hi x * φ x)
          (MeasureTheory.volume.restrict U) := by
      simpa [MeasureTheory.IntegrableOn] using
        hhiφ_K.of_forall_sdiff_eq_zero hU.measurableSet hhiφ_zero
    have hset_eq :
        ∫ x in U, gi x * φ x ∂MeasureTheory.volume =
          ∫ x in U, hi x * φ x ∂MeasureTheory.volume := by
      have hgi' := hgi φ hφ_smooth hφ_compact hφ_sub
      have hhi' := hhi φ hφ_smooth hφ_compact hφ_sub
      apply neg_injective
      rw [← hgi', ← hhi']
    have hset_zero :
        ∫ x in U, φ x * (gi x - hi x) ∂MeasureTheory.volume = 0 := by
      calc
        ∫ x in U, φ x * (gi x - hi x) ∂MeasureTheory.volume
            = ∫ x in U, (gi x * φ x - hi x * φ x) ∂MeasureTheory.volume := by
                apply MeasureTheory.setIntegral_congr_fun hU.measurableSet
                intro x _hx
                ring
        _ = ∫ x in U, gi x * φ x ∂MeasureTheory.volume -
              ∫ x in U, hi x * φ x ∂MeasureTheory.volume := by
                rw [MeasureTheory.integral_sub hgi_int hhi_int]
        _ = 0 := by rw [hset_eq, sub_self]
    have hzero_out :
        ∀ x, x ∉ U → φ x * (gi x - hi x) = 0 := by
      intro x hx
      have hx_notin : x ∉ tsupport φ := fun hx' => hx (hφ_sub hx')
      simp [image_eq_zero_of_notMem_tsupport hx_notin]
    calc
      ∫ x, φ x • (gi x - hi x) ∂MeasureTheory.volume
          = ∫ x, φ x * (gi x - hi x) ∂MeasureTheory.volume := by
              simp [smul_eq_mul]
      _ = ∫ x in U, φ x * (gi x - hi x) ∂MeasureTheory.volume := by
            rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      _ = 0 := hset_zero
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' hU.measurableSet]
  filter_upwards [hdiff_zero] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

end HasWeakPartialDerivOn

/-! ## 3. Coordinate Fubini Peeling on $\mathbb{R}^{n+1}$ and $(0, L)^{n+1}$
(Ported from `AVAnomalousDiffusion/AVenhance/Infra/Torus/Slicing.lean`) -/

/-- Fubini theorem along a selected coordinate $i \in \mathrm{Fin}\,(n+1)$, for any complete
normed space $E$. -/
theorem integral_peel_coord {n : ℕ} (i : Fin (n + 1)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Vec (n + 1) → E}
    (hf : Integrable f (volume : Measure (Vec (n + 1)))) :
    (∫ x, f x ∂(volume : Measure (Vec (n + 1)))) =
      ∫ z : Vec n, ∫ t : ℝ, f (i.insertNth t z)
        ∂(volume : Measure ℝ) ∂(volume : Measure (Vec n)) := by
  classical
  let μ : ∀ _ : Fin (n + 1), Measure ℝ := fun _ => volume
  have hmp := measurePreserving_piFinSuccAbove μ i
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hvol : (volume : Measure (Vec (n + 1))) = Measure.pi μ := volume_pi
  have hf' : Integrable (fun p => f (e.symm p))
      ((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) := by
    have hpi : Integrable f (Measure.pi μ) := by rw [← hvol]; exact hf
    exact hmp.symm.integrable_comp_of_integrable hpi
  rw [hvol, ← hmp.symm.integral_comp' f, integral_prod_symm _ hf']
  rfl

/-- Inserting a coordinate $t$ into $z \in \mathrm{Vec}\,n$ lies in $(0, L)^{n+1}$ iff
$t \in (0, L)$ and $z \in (0, L)^n$. -/
theorem mem_supercellOpen_insertNth_iff {n : ℕ} (i : Fin (n + 1)) (L t : ℝ)
    (z : Vec n) :
    i.insertNth t z ∈ supercellOpen (n + 1) L ↔
      t ∈ Set.Ioo (0 : ℝ) L ∧ z ∈ supercellOpen n L := by
  simp only [supercellOpen, Set.mem_ofPred_eq, i.forall_iff_succAbove,
    i.insertNth_apply_same, i.insertNth_apply_succAbove]

/-- Moving an outer-variable indicator outside an inner integral:
$\int t, S.\mathrm{indicator}\,(F\,\cdot\,t)\,z = S.\mathrm{indicator}\,(\lambda z \Rightarrow \int t, F\,z\,t)\,z$. -/
lemma integral_inner_indicator {α β E : Type*} [MeasurableSpace β] {μ : Measure β}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set α) (F : α → β → E) (z : α) :
    (∫ t, S.indicator (fun z' => F z' t) z ∂μ) =
      S.indicator (fun z' => ∫ t, F z' t ∂μ) z := by
  by_cases hz : z ∈ S
  · simp [hz]
  · simp [hz]

/-- Restricted-cell Fubini on $(0, L)^{n+1}$, peeling coordinate $i \in \mathrm{Fin}\,(n+1)$. -/
theorem integral_supercellOpen_peel_coord {n : ℕ} (i : Fin (n + 1)) (L : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Vec (n + 1) → E}
    (hf : IntegrableOn f (supercellOpen (n + 1) L)) :
    (∫ x in supercellOpen (n + 1) L, f x) =
      ∫ z in supercellOpen n L, ∫ t in Set.Ioo (0 : ℝ) L, f (i.insertNth t z) := by
  let g : Vec (n + 1) → E := (supercellOpen (n + 1) L).indicator f
  have hg : Integrable g (volume : Measure (Vec (n + 1))) :=
    hf.integrable_indicator (measurableSet_supercellOpen (n + 1) L)
  calc
    ∫ x in supercellOpen (n + 1) L, f x = ∫ x, g x := by
      symm
      exact integral_indicator (measurableSet_supercellOpen (n + 1) L)
    _ = ∫ z : Vec n, ∫ t : ℝ, g (i.insertNth t z) :=
      integral_peel_coord i hg
    _ = ∫ z in supercellOpen n L, ∫ t in Set.Ioo (0 : ℝ) L, f (i.insertNth t z) := by
      have hpoint (z : Vec n) (t : ℝ) :
          g (i.insertNth t z) =
          (supercellOpen n L).indicator
              (fun z => (Set.Ioo (0 : ℝ) L).indicator
                (fun t => f (i.insertNth t z)) t) z := by
        classical
        simp only [g, Set.indicator_apply, mem_supercellOpen_insertNth_iff]
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) L <;>
          by_cases hz : z ∈ supercellOpen n L <;> simp [ht, hz]
      calc
        ∫ z : Vec n, ∫ t : ℝ, g (i.insertNth t z) =
            ∫ z, (supercellOpen n L).indicator
              (fun z' => ∫ t, (Set.Ioo (0 : ℝ) L).indicator
                (fun t' => f (i.insertNth t' z')) t) z := by
          apply integral_congr_ae
          filter_upwards with z
          rw [← integral_inner_indicator]
          apply integral_congr_ae
          filter_upwards with t
          exact hpoint z t
        _ = ∫ z in supercellOpen n L, ∫ t,
              (Set.Ioo (0 : ℝ) L).indicator
                (fun t' => f (i.insertNth t' z)) t := by
          rw [integral_indicator (measurableSet_supercellOpen n L)]
        _ = ∫ z in supercellOpen n L, ∫ t in Set.Ioo (0 : ℝ) L,
              f (i.insertNth t z) := by
          apply setIntegral_congr_ae (measurableSet_supercellOpen n L)
          filter_upwards with z
          intro _hz
          exact integral_indicator measurableSet_Ioo

/-- In dimension $0$, `supercellOpen 0 L = Set.univ`. -/
@[simp] theorem supercellOpen_zero (L : ℝ) :
    supercellOpen 0 L = Set.univ := by
  ext z
  simp [supercellOpen]

/-- Peeling the single coordinate of `supercellOpen 1 L`. -/
theorem integral_supercellOpen_one (L : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Vec 1 → E} (hf : IntegrableOn f (supercellOpen 1 L)) :
    (∫ z in supercellOpen 1 L, f z) =
      ∫ t in Set.Ioo (0 : ℝ) L, f ((0 : Fin 1).insertNth t default) := by
  rw [integral_supercellOpen_peel_coord (0 : Fin 1) L hf, supercellOpen_zero, setIntegral_univ,
    integral_unique]
  have hvol : (volume (Set.univ : Set (Vec 0))) = 1 := by
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
    simp
  rw [Measure.real, hvol, ENNReal.toReal_one, one_smul]
  congr 1 with t
  congr 1
  ext i
  fin_cases i
  rfl

/-- Two-dimensional Fubini identity on `supercellOpen 2 L = (0, L)²`:
$$
  \int_{x \in (0, L)^2} f(x)\,dx
  = \int_{x_2 \in (0, L)} \int_{x_1 \in (0, L)} f(![x_1, x_2])\,dx_1\,dx_2.
$$ -/
theorem integral_supercellOpen_two (L : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Vec 2 → E} (hf : IntegrableOn f (supercellOpen 2 L))
    (h_inner : IntegrableOn (fun z : Vec 1 => ∫ t₁ in Set.Ioo (0 : ℝ) L, f ((0 : Fin 2).insertNth t₁ z))
      (supercellOpen 1 L)) :
    (∫ x in supercellOpen 2 L, f x) =
      ∫ t₂ in Set.Ioo (0 : ℝ) L, ∫ t₁ in Set.Ioo (0 : ℝ) L, f ![t₁, t₂] := by
  rw [integral_supercellOpen_peel_coord (0 : Fin 2) L hf, integral_supercellOpen_one L h_inner]
  congr 1 with t₂
  congr 1 with t₁
  congr 1
  ext i
  fin_cases i <;> rfl

/-- If $g_1$ and $g_2$ are integrable on $(0, L)$, then their separable product
$x \mapsto g_1(x_0)\,g_2(x_1)$ is integrable on `supercellOpen 2 L = (0, L)²`. -/
theorem integrableOn_supercellOpen_two_mul (L : ℝ)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ (Set.Ioo (0 : ℝ) L))
    (hg₂ : IntegrableOn g₂ (Set.Ioo (0 : ℝ) L)) :
    IntegrableOn (fun x : Vec 2 => g₁ (x 0) * g₂ (x 1)) (supercellOpen 2 L) := by
  have hg₂_vec1 : IntegrableOn (fun z : Vec 1 => g₂ (z 0)) (supercellOpen 1 L) := by
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have h_pre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Ioo (0 : ℝ) L) = supercellOpen 1 L := by
      ext z
      simp [supercellOpen, Unique.forall_iff]
    rw [← h_pre]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).mpr hg₂
  have hg₁_ind : Integrable ((Set.Ioo (0 : ℝ) L).indicator g₁) volume :=
    hg₁.integrable_indicator measurableSet_Ioo
  have hg₂_ind : Integrable ((supercellOpen 1 L).indicator (fun z : Vec 1 => g₂ (z 0))) volume :=
    hg₂_vec1.integrable_indicator (measurableSet_supercellOpen 1 L)
  have h_prod : Integrable
      (fun p : ℝ × Vec 1 =>
        (Set.Ioo (0 : ℝ) L).indicator g₁ p.1 *
          (supercellOpen 1 L).indicator (fun z : Vec 1 => g₂ (z 0)) p.2)
      (volume.prod volume) :=
    hg₁_ind.mul_prod hg₂_ind
  let μ : ∀ _ : Fin 2, Measure ℝ := fun _ => volume
  have hmp := measurePreserving_piFinSuccAbove μ (0 : Fin 2)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) (0 : Fin 2)
  have h_eq :
      ((supercellOpen 2 L).indicator (fun x : Vec 2 => g₁ (x 0) * g₂ (x 1))) =
        (fun p : ℝ × Vec 1 =>
          (Set.Ioo (0 : ℝ) L).indicator g₁ p.1 *
            (supercellOpen 1 L).indicator (fun z : Vec 1 => g₂ (z 0)) p.2) ∘ e := by
    ext x
    have h_mem : x ∈ supercellOpen 2 L ↔
        x 0 ∈ Set.Ioo (0 : ℝ) L ∧ (fun j : Fin 1 => x j.succ) ∈ supercellOpen 1 L := by
      have h_ins := mem_supercellOpen_insertNth_iff (0 : Fin 2) L (x 0) (fun j : Fin 1 => x j.succ)
      have h_id : (0 : Fin 2).insertNth (x 0) (fun j : Fin 1 => x j.succ) = x := by
        ext i; fin_cases i <;> rfl
      rwa [h_id] at h_ins
    change (supercellOpen 2 L).indicator (fun x : Vec 2 => g₁ (x 0) * g₂ (x 1)) x =
      (Set.Ioo (0 : ℝ) L).indicator g₁ (x 0) *
        (supercellOpen 1 L).indicator (fun z : Vec 1 => g₂ (z 0)) (fun j : Fin 1 => x j.succ)
    by_cases hx : x ∈ supercellOpen 2 L
    · have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) L := (h_mem.mp hx).1
      have hx1 : (fun j : Fin 1 => x j.succ) ∈ supercellOpen 1 L := (h_mem.mp hx).2
      simp [hx, hx0, hx1]
    · by_cases hx0 : x 0 ∈ Set.Ioo (0 : ℝ) L
      · have hx1 : (fun j : Fin 1 => x j.succ) ∉ supercellOpen 1 L :=
          fun h1 => hx (h_mem.mpr ⟨hx0, h1⟩)
        simp [hx, hx0, hx1]
      · simp [hx, hx0]
  rw [← integrable_indicator_iff (measurableSet_supercellOpen 2 L), h_eq,
    (volume_pi : (volume : Measure (Vec 2)) = Measure.pi μ)]
  exact hmp.integrable_comp_of_integrable h_prod

/-- Factorization of a separable product $f(x) = g_1(x_0)\,g_2(x_1)$ on $(0, L)^2$:
$$
  \int_{x \in (0, L)^2} g_1(x_0)\,g_2(x_1)\,dx
  = \left(\int_{t_1 \in (0, L)} g_1(t_1)\,dt_1\right)
    \left(\int_{t_2 \in (0, L)} g_2(t_2)\,dt_2\right).
$$ -/
theorem integral_supercellOpen_two_mul (L : ℝ)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ (Set.Ioo (0 : ℝ) L))
    (hg₂ : IntegrableOn g₂ (Set.Ioo (0 : ℝ) L)) :
    (∫ x in supercellOpen 2 L, g₁ (x 0) * g₂ (x 1)) =
      (∫ t₁ in Set.Ioo (0 : ℝ) L, g₁ t₁) * (∫ t₂ in Set.Ioo (0 : ℝ) L, g₂ t₂) := by
  have hf := integrableOn_supercellOpen_two_mul L hg₁ hg₂
  have h_peel1 := integral_supercellOpen_peel_coord (0 : Fin 2) L hf
  have h_inner_eq : ∀ z : Vec 1,
      (∫ t₁ in Set.Ioo (0 : ℝ) L,
        g₁ (((0 : Fin 2).insertNth (α := fun _ => ℝ) t₁ z) 0) *
          g₂ (((0 : Fin 2).insertNth (α := fun _ => ℝ) t₁ z) 1)) =
        (∫ t₁ in Set.Ioo (0 : ℝ) L, g₁ t₁) * g₂ (z 0) := by
    intro z
    have h_pt : (fun t₁ : ℝ =>
        g₁ (((0 : Fin 2).insertNth (α := fun _ => ℝ) t₁ z) 0) *
          g₂ (((0 : Fin 2).insertNth (α := fun _ => ℝ) t₁ z) 1)) =
        (fun t₁ : ℝ => g₁ t₁ * g₂ (z 0)) := by
      ext t₁
      rfl
    rw [h_pt, integral_mul_const]
  simp_rw [h_inner_eq] at h_peel1
  rw [h_peel1, integral_const_mul]
  congr 1
  have hg₂_vec1 : IntegrableOn (fun z : Vec 1 => g₂ (z 0)) (supercellOpen 1 L) := by
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have h_pre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Ioo (0 : ℝ) L) = supercellOpen 1 L := by
      ext z
      simp [supercellOpen, Unique.forall_iff]
    rw [← h_pre]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).mpr hg₂
  rw [integral_supercellOpen_one L hg₂_vec1]
  rfl

end GClosure.Foundations
