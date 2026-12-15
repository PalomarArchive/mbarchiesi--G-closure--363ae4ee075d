module

public import GClosure.Homogenization.TorusLipschitzTruncation

@[expose] public section

/-!
# Multi-tile gluing of periodic correctors

A supercell `(0,L)^n` is cut into the `L^n` unit tiles `z + (0,1)^n`. On every tile the
affine-periodic competitor `x ↦ ξ x + Φ(x)` is replaced by a Sobolev map agreeing with it
near the tile boundary. The result is again a genuine `L`-periodic corrector, whose
supercell energy is the average of the tile energies, for every periodic density.

This is the assembly step used in Propositions 5.1 and 5.3 of the paper.
-/

open MeasureTheory Set Filter Topology GClosure.Foundations GClosure.Homogenization
open scoped ENNReal NNReal

noncomputable section

namespace GClosure.Homogenization.Variational

/-! ## 1. Integer lattice helpers -/

/-- The real vector of an integer lattice point. -/
def latVec {n : ℕ} (a : Fin n → ℤ) : Vec n := fun i => (a i : ℝ)

/-- Componentwise integer part. -/
def floorVec {n : ℕ} (x : Vec n) : Fin n → ℤ := fun i => ⌊x i⌋

@[simp] lemma latVec_apply {n : ℕ} (a : Fin n → ℤ) (i : Fin n) : latVec a i = (a i : ℝ) := rfl

lemma intShiftVecN_one_eq_latVec {n : ℕ} (a : Fin n → ℤ) : intShiftVecN 1 a = latVec a := by
  ext i; simp [intShiftVecN, latVec]

lemma floorVec_add_latVec {n : ℕ} {y : Vec n} (hy : y ∈ cube n 1) (a : Fin n → ℤ) :
    floorVec (y + latVec a) = a := by
  ext i
  simp only [floorVec, Pi.add_apply, latVec_apply]
  rw [Int.floor_eq_iff]
  have := hy i
  constructor <;> linarith [this.1, this.2]

open Classical in
/-- Assembly of a family of tile functions into a function on `ℝⁿ`:
on the open tile `a + (0,1)ⁿ` it is `D a (· - a)`, and it vanishes on tile faces. -/
def latticeAssemble {n : ℕ} {β : Type*} [Zero β] (D : (Fin n → ℤ) → Vec n → β)
    (x : Vec n) : β :=
  if x - latVec (floorVec x) ∈ cube n 1 then D (floorVec x) (x - latVec (floorVec x)) else 0

lemma latticeAssemble_add_latVec {n : ℕ} {β : Type*} [Zero β] (D : (Fin n → ℤ) → Vec n → β)
    {y : Vec n} (hy : y ∈ cube n 1) (a : Fin n → ℤ) :
    latticeAssemble D (y + latVec a) = D a y := by
  unfold latticeAssemble
  rw [floorVec_add_latVec hy, add_sub_cancel_right]
  simp [hy]

lemma latticeAssemble_apply_pi {n : ℕ} (D : (Fin n → ℤ) → Vec n → Vec n) (x : Vec n)
    (i : Fin n) :
    latticeAssemble D x i = latticeAssemble (fun a y => D a y i) x := by
  unfold latticeAssemble
  split_ifs <;> rfl

lemma floorVec_add_single {n : ℕ} (x : Vec n) (i : Fin n) (k : ℤ) :
    floorVec (x + Pi.single i (k : ℝ)) = floorVec x + Pi.single i k := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [floorVec]
  · simp [floorVec, hj]

lemma latVec_add {n : ℕ} (a b : Fin n → ℤ) : latVec (a + b) = latVec a + latVec b := by
  ext i; simp

lemma latVec_single {n : ℕ} (i : Fin n) (k : ℤ) :
    latVec (Pi.single i k) = Pi.single i (k : ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Lattice periodicity of the assembled function. -/
lemma latticeAssemble_periodic {n : ℕ} {β : Type*} [Zero β] {L : ℕ}
    (D : (Fin n → ℤ) → Vec n → β)
    (hD : ∀ a (i : Fin n), D (a + Pi.single i (L : ℤ)) = D a) (x : Vec n) (i : Fin n) :
    latticeAssemble D (x + Pi.single i (L : ℝ)) = latticeAssemble D x := by
  have hx : x + Pi.single i (L : ℝ) = x + Pi.single i (((L : ℤ) : ℝ)) := by simp
  unfold latticeAssemble
  rw [hx, floorVec_add_single, latVec_add, latVec_single, hD]
  have : x + Pi.single i (((L : ℤ) : ℝ)) - (latVec (floorVec x) + Pi.single i (((L : ℤ) : ℝ)))
      = x - latVec (floorVec x) := by abel
  rw [this]

/-! ## 2. Integrals over finitely many unit tiles -/

/-- If `F` vanishes outside `[-N, N+1)ⁿ`, its integral is the sum of the unit-tile integrals. -/
theorem integral_eq_sum_unitTiles {n N : ℕ} {F : Vec n → ℝ}
    (hF0 : ∀ x ∉ periodicBoxN n 1 N, F x = 0)
    (hF_int : ∀ m : Fin n → ℤ, IntegrableOn (fun y => F (y + latVec m)) (cube n 1) volume) :
    ∫ x, F x = ∑ m ∈ cellIndexFinsetN n N, ∫ y in cube n 1, F (y + latVec m) := by
  have hae : supercellHalfOpenN n 1 =ᵐ[volume] cube n 1 := by
    simpa using supercellHalfOpenN_ae_eq_cube n 1
  have hind : F = (periodicBoxN n 1 N).indicator F := by
    funext x
    by_cases hx : x ∈ periodicBoxN n 1 N
    · simp [hx]
    · simp [hx, hF0 x hx]
  let g : (Fin n → ℤ) → Vec n → ℝ := fun m x =>
    (supercellHalfOpenN n 1).indicator (fun y => F (y + latVec m)) (x - latVec m)
  have hg_int : ∀ m, Integrable (g m) volume := by
    intro m
    have h1 : IntegrableOn (fun y => F (y + latVec m)) (supercellHalfOpenN n 1) volume :=
      (integrableOn_congr_set_ae hae).mpr (hF_int m)
    exact (h1.integrable_indicator (measurableSet_supercellHalfOpenN n 1)).comp_sub_right
      (latVec m)
  have hsum : F = fun x => ∑ m ∈ cellIndexFinsetN n N, g m x := by
    conv_lhs => rw [hind]
    funext x
    rw [indicator_periodicBoxN_eq_sum le_rfl N F x]
    simp only [intShiftVecN_one_eq_latVec, g]
  conv_lhs => rw [hsum]
  rw [integral_finsetSum (cellIndexFinsetN n N) (fun m _ => hg_int m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [g]
  rw [integral_sub_right_eq_self
    ((supercellHalfOpenN n 1).indicator (fun y => F (y + latVec m))) (latVec m),
    integral_indicator (measurableSet_supercellHalfOpenN n 1)]
  exact setIntegral_congr_set (f := fun y => F (y + latVec m)) hae

/-- If every unit-tile translate of `F` is in `Lᵖ((0,1)ⁿ)`, then `F ∈ Lᵖ([-N,N+1)ⁿ)`. -/
theorem memLp_periodicBoxN_of_unitTiles {n N : ℕ} {p : ℝ≥0∞} {F : Vec n → ℝ}
    (hF : ∀ m : Fin n → ℤ, MemLp (fun y => F (y + latVec m)) p (volume.restrict (cube n 1))) :
    MemLp F p (volume.restrict (periodicBoxN n 1 N)) := by
  have hae : supercellHalfOpenN n 1 =ᵐ[volume] cube n 1 := by
    simpa using supercellHalfOpenN_ae_eq_cube n 1
  let g : (Fin n → ℤ) → Vec n → ℝ := fun m x =>
    (supercellHalfOpenN n 1).indicator (fun y => F (y + latVec m)) (x - latVec m)
  have hg : ∀ m, MemLp (g m) p volume := by
    intro m
    have h1 : MemLp (fun y => F (y + latVec m)) p (volume.restrict (supercellHalfOpenN n 1)) := by
      rw [Measure.restrict_congr_set hae]; exact hF m
    have h2 := (memLp_indicator_iff_restrict (measurableSet_supercellHalfOpenN n 1)).mpr h1
    exact h2.comp_measurePreserving (measurePreserving_sub_right volume (latVec m))
  have hsum : (periodicBoxN n 1 N).indicator F = fun x => ∑ m ∈ cellIndexFinsetN n N, g m x := by
    funext x
    rw [indicator_periodicBoxN_eq_sum le_rfl N F x]
    simp only [intShiftVecN_one_eq_latVec, g]
  have hs : MemLp ((periodicBoxN n 1 N).indicator F) p volume := by
    rw [hsum]; exact memLp_finsetSum (cellIndexFinsetN n N) (fun m _ => hg m)
  exact (memLp_indicator_iff_restrict (measurableSet_periodicBoxN n 1 N)).mp hs

/-- Local integrability from `L¹` bounds on all boxes. -/
theorem locallyIntegrable_of_unitTiles {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {F : Vec n → ℝ}
    (hF : ∀ m : Fin n → ℤ, MemLp (fun y => F (y + latVec m)) p (volume.restrict (cube n 1))) :
    LocallyIntegrable F volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨N, hN⟩ := exists_subset_periodicBoxN_of_isCompact (L := 1) le_rfl hK
  let : IsFiniteMeasure (volume.restrict (periodicBoxN n 1 N)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_periodicBoxN n 1 N)
  exact IntegrableOn.mono_set ((memLp_periodicBoxN_of_unitTiles hF).integrable hp) hN

/-! ## 3. Zero extension across the collar and global weak gradients -/

/-- Integration by parts on the unit cube against a shifted test function, for a Sobolev
function which (together with its gradient) vanishes outside `[δ/2, 1-δ/2]ⁿ`. The test function
need not be supported in the cube. -/
theorem W1pFunction.integral_mul_fderiv_shift_of_collar {n : ℕ} {p : ℝ≥0∞} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (u : W1pFunction (cube n 1) p)
    (hu : ∀ y ∈ cube n 1, y ∉ innerClosedCube n (δ / 2) → u.toFun y = 0 ∧ u.grad y = 0)
    (i : Fin n) {φ : Vec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : Vec n) :
    ∫ y in cube n 1, u.toFun y * (fderiv ℝ φ (y + v)) (basisVec i) =
      -∫ y in cube n 1, u.grad y i * φ (y + v) := by
  set ϑ := unitCubeCollarCutoff n (δ / 2) with hϑ_def
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hϑ1 : ∀ y ∈ innerClosedCube n (δ / 2), ϑ y = 1 := fun y hy =>
    unitCubeCollarCutoff_eq_one_on_inner n hδ2 hy
  have hϑd : ∀ y ∈ innerClosedCube n (δ / 2), fderiv ℝ ϑ y = 0 := by
    intro y hy
    apply IsLocalMax.fderiv_eq_zero
    exact Filter.Eventually.of_forall fun z => by
      rw [hϑ1 y hy]; exact (unitCubeCollarCutoff_mem_Icc n _ z).2
  have hϑc : ContDiff ℝ (⊤ : ℕ∞) ϑ := unitCubeCollarCutoff_contDiff n _
  have hφv : ContDiff ℝ (⊤ : ℕ∞) (fun y => φ (y + v)) := hφ.comp (contDiff_id.add contDiff_const)
  let ψ : Vec n → ℝ := fun y => ϑ y * φ (y + v)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hϑc.mul hφv
  have hψc : HasCompactSupport ψ := (unitCubeCollarCutoff_hasCompactSupport n hδ2).mul_right
  have hψs : tsupport ψ ⊆ cube n 1 :=
    (tsupport_mul_subset_left).trans
      (unitCubeCollarCutoff_tsupport_subset_unitCube n hδ2 (by linarith))
  have key := u.hasWeakGradient i ψ hψ hψc hψs
  have hderiv : ∀ y, fderiv ℝ ψ y = ϑ y • fderiv ℝ φ (y + v) + φ (y + v) • fderiv ℝ ϑ y := by
    intro y
    have h1 : DifferentiableAt ℝ ϑ y := (hϑc.differentiable (by simp)) y
    have h2 : DifferentiableAt ℝ (fun y => φ (y + v)) y := (hφv.differentiable (by simp)) y
    rw [show ψ = fun y => ϑ y * φ (y + v) from rfl, fderiv_fun_mul h1 h2,
      fderiv_comp_add_right]
  convert key using 1
  · refine setIntegral_congr_fun (measurableSet_supercellOpen n 1) fun y hy => ?_
    by_cases hin : y ∈ innerClosedCube n (δ / 2)
    · simp [hderiv, hϑ1 y hin, hϑd y hin]
    · simp [(hu y hy hin).1]
  · congr 1
    refine setIntegral_congr_fun (measurableSet_supercellOpen n 1) fun y hy => ?_
    by_cases hin : y ∈ innerClosedCube n (δ / 2)
    · simp [ψ, hϑ1 y hin]
    · simp [(hu y hy hin).2]

/-- **Lattice assembly has a global weak gradient.** If each tile function `u a` is a
`W^{1,p}((0,1)ⁿ)` function vanishing together with its gradient on the collar
`(0,1)ⁿ ∖ [δ/2, 1-δ/2]ⁿ`, then the assembled function on `ℝⁿ` (equal to `u a (· - a)` on
`a + (0,1)ⁿ`, zero on tile faces) has the assembled gradient as weak gradient on `ℝⁿ`. -/
theorem hasWeakGradientOn_univ_latticeAssemble {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (u : (Fin n → ℤ) → W1pFunction (cube n 1) p)
    (hu : ∀ a, ∀ y ∈ cube n 1, y ∉ innerClosedCube n (δ / 2) →
      (u a).toFun y = 0 ∧ (u a).grad y = 0) :
    HasWeakGradientOn univ (latticeAssemble fun a => (u a).toFun)
      (latticeAssemble fun a => (u a).grad) := by
  intro i φ hφ hφc _
  rw [setIntegral_univ, setIntegral_univ]
  obtain ⟨N, hN⟩ := exists_subset_periodicBoxN_of_isCompact (L := 1) le_rfl hφc.isCompact
  let : IsFiniteMeasure (volume.restrict (cube n 1)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
  let dφ : Vec n → ℝ := fun x => (fderiv ℝ φ x) (basisVec i)
  have hdφ_cont : Continuous dφ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport dφ := hφc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  obtain ⟨C1, hC1⟩ := hdφ_cont.bounded_above_of_compact_support hdφ_supp
  obtain ⟨C2, hC2⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hdφ_sub : tsupport dφ ⊆ periodicBoxN n 1 N :=
    (tsupport_fderiv_apply_subset ℝ (basisVec i)).trans hN
  set A := latticeAssemble fun a => (u a).toFun with hA
  set G := latticeAssemble fun a => (u a).grad with hG
  have hAm : ∀ m : Fin n → ℤ, ∀ y ∈ cube n 1, A (y + latVec m) = (u m).toFun y :=
    fun m y hy => latticeAssemble_add_latVec _ hy m
  have hGm : ∀ m : Fin n → ℤ, ∀ y ∈ cube n 1, G (y + latVec m) i = (u m).grad y i :=
    fun m y hy => by rw [hG, latticeAssemble_add_latVec _ hy m]
  have hL := integral_eq_sum_unitTiles (N := N) (F := fun x => A x * dφ x)
    (fun x hx => by
      have : x ∉ tsupport dφ := fun h => hx (hdφ_sub h)
      simp [image_eq_zero_of_notMem_tsupport this])
    (fun m => by
      have h1 : IntegrableOn (fun y => (u m).toFun y * dφ (y + latVec m)) (cube n 1) volume :=
        ((u m).memLp.integrable hp).mul_bdd
          (hdφ_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => hC1 _)
      refine h1.congr_fun (fun y hy => ?_) (measurableSet_supercellOpen n 1)
      simp only [hAm m y hy])
  have hR := integral_eq_sum_unitTiles (N := N) (F := fun x => G x i * φ x)
    (fun x hx => by
      have : x ∉ tsupport φ := fun h => hx (hN h)
      simp [image_eq_zero_of_notMem_tsupport this])
    (fun m => by
      have h1 : IntegrableOn (fun y => (u m).grad y i * φ (y + latVec m)) (cube n 1) volume :=
        (((u m).gradMemLp i).integrable hp).mul_bdd
          (hφ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => hC2 _)
      refine h1.congr_fun (fun y hy => ?_) (measurableSet_supercellOpen n 1)
      simp only [hGm m y hy])
  change ∫ x, A x * dφ x = -∫ x, G x i * φ x
  rw [hL, hR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [setIntegral_congr_fun (measurableSet_supercellOpen n 1)
      (fun y hy => by simp only [hAm m y hy] : EqOn (fun y => A (y + latVec m) * dφ (y + latVec m))
        (fun y => (u m).toFun y * dφ (y + latVec m)) (cube n 1)),
    setIntegral_congr_fun (measurableSet_supercellOpen n 1)
      (fun y hy => by simp only [hGm m y hy] : EqOn (fun y => G (y + latVec m) i * φ (y + latVec m))
        (fun y => (u m).grad y i * φ (y + latVec m)) (cube n 1))]
  exact W1pFunction.integral_mul_fderiv_shift_of_collar hδ hδ' (u m) (hu m) i hφ (latVec m)

/-! ## 4. Tile indices, affine pieces, and sums of correctors -/

/-- Reduction of a lattice point modulo `L` into the tile index set `{0,…,L-1}ⁿ`. -/
def tileIndex {n L : ℕ} (hL : 1 ≤ L) (a : Fin n → ℤ) : Fin n → Fin L :=
  fun i => ⟨(a i % (L : ℤ)).toNat, by
    have h0 : 0 ≤ a i % (L : ℤ) := Int.emod_nonneg _ (by omega)
    have h1 : a i % (L : ℤ) < L := Int.emod_lt_of_pos _ (by omega)
    omega⟩

/-- The integer lattice point of a tile index. -/
def natVec {n L : ℕ} (z : Fin n → Fin L) : Fin n → ℤ := fun i => ((z i : ℕ) : ℤ)

lemma latVec_natVec {n L : ℕ} (z : Fin n → Fin L) :
    latVec (natVec z) = fun i => ((z i : ℕ) : ℝ) := by
  ext i; simp [natVec]

lemma tileIndex_natVec {n L : ℕ} (hL : 1 ≤ L) (z : Fin n → Fin L) :
    tileIndex hL (natVec z) = z := by
  funext i
  apply Fin.ext
  simp only [tileIndex, natVec]
  have : ((z i : ℕ) : ℤ) % (L : ℤ) = ((z i : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast (z i).isLt)
  rw [this]
  simp

lemma tileIndex_add_single {n L : ℕ} (hL : 1 ≤ L) (a : Fin n → ℤ) (i : Fin n) :
    tileIndex hL (a + Pi.single i (L : ℤ)) = tileIndex hL a := by
  funext j
  apply Fin.ext
  by_cases hj : j = i
  · subst hj; simp [tileIndex]
  · simp [tileIndex, hj]

/-- The affine function `y ↦ ∑ᵢ cᵢ (yᵢ + sᵢ)` as a Sobolev function on the unit cube. -/
def affineW1p {n : ℕ} (p : ℝ≥0∞) (c s : Vec n) : W1pFunction (cube n 1) p where
  toFun y := ∑ i, c i * (y i + s i)
  grad _ := c
  memLp := by
    have : IsFiniteMeasure (volume.restrict (cube n 1)) :=
      isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
    have hcont : Continuous (fun y : Vec n => ∑ i, c i * (y i + s i)) := by fun_prop
    refine MemLp.of_bound hcont.aestronglyMeasurable (∑ i, |c i| * (1 + |s i|)) ?_
    refine (ae_restrict_iff' (measurableSet_supercellOpen n 1)).mpr
      (Filter.Eventually.of_forall fun y hy => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hyi := hy i
    have : |y i| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hyi.1, hyi.2]
    linarith [abs_add_le (y i) (s i)]
  gradMemLp i := by
    have : IsFiniteMeasure (volume.restrict (cube n 1)) :=
      isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
    exact memLp_const (c i)
  hasWeakGradient := by
    have hf : ContDiff ℝ 1 (fun y : Vec n => ∑ i, c i * (y i + s i)) := by fun_prop
    have h := HasWeakGradientOn.of_contDiff (U := cube n 1) hf
    have hd : ∀ y, HasFDerivAt (fun y : Vec n => ∑ i, c i * (y i + s i))
        (∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) y := by
      intro y
      refine HasFDerivAt.fun_sum fun i _ => ?_
      exact ((hasFDerivAt_apply i y).add_const (s i)).const_mul (c i)
    have heq : (fun (x : Vec n) (j : Fin n) =>
        (fderiv ℝ (fun y : Vec n => ∑ i, c i * (y i + s i)) x) (basisVec j)) = fun _ => c := by
      funext x j
      rw [(hd x).fderiv]
      simp [basisVec, Pi.single_apply]
    rw [heq] at h
    exact h

@[simp] lemma affineW1p_toFun {n : ℕ} (p : ℝ≥0∞) (c s y : Vec n) :
    (affineW1p p c s).toFun y = ∑ i, c i * (y i + s i) := rfl

@[simp] lemma affineW1p_grad {n : ℕ} (p : ℝ≥0∞) (c s y : Vec n) :
    (affineW1p p c s).grad y = c := rfl

/-- Weak gradients on `ℝⁿ` add, for locally integrable data. -/
theorem hasWeakGradientOn_univ_add {n : ℕ} {u v : Vec n → ℝ} {Du Dv : Vec n → Vec n}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (hDu : ∀ i, LocallyIntegrable (fun x => Du x i) volume)
    (hDv : ∀ i, LocallyIntegrable (fun x => Dv x i) volume)
    (h1 : HasWeakGradientOn univ u Du) (h2 : HasWeakGradientOn univ v Dv) :
    HasWeakGradientOn univ (fun x => u x + v x) (fun x => Du x + Dv x) := by
  intro i φ hφ hφc hs
  have e1 := h1 i φ hφ hφc hs
  have e2 := h2 i φ hφ hφc hs
  rw [setIntegral_univ, setIntegral_univ] at e1 e2 ⊢
  let dφ : Vec n → ℝ := fun x => (fderiv ℝ φ x) (basisVec i)
  have hdφ_cont : Continuous dφ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport dφ := hφc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have i1 : Integrable (fun x => u x * dφ x) volume := by
    simpa [smul_eq_mul] using hu.integrable_smul_right_of_hasCompactSupport hdφ_cont hdφ_supp
  have i2 : Integrable (fun x => v x * dφ x) volume := by
    simpa [smul_eq_mul] using hv.integrable_smul_right_of_hasCompactSupport hdφ_cont hdφ_supp
  have i3 : Integrable (fun x => Du x i * φ x) volume := by
    simpa [smul_eq_mul] using
      (hDu i).integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have i4 : Integrable (fun x => Dv x i * φ x) volume := by
    simpa [smul_eq_mul] using
      (hDv i).integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  change ∫ x, (u x + v x) * dφ x = -∫ x, (Du x + Dv x) i * φ x
  simp only [Pi.add_apply, add_mul]
  rw [integral_add i1 i2, integral_add i3 i4, neg_add]
  exact congrArg₂ (· + ·) e1 e2

/-- Add a periodic, cellwise `Lᵖ` correction with a global weak gradient to a periodic
corrector. -/
def PeriodicCorrector.addCorrection {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
    (hL : 1 ≤ L) (Φ : PeriodicCorrector m n p L)
    (c : Fin m → Vec n → ℝ) (g : Fin m → Vec n → Vec n)
    (hc_per : ∀ a x (i : Fin n), c a (x + Pi.single i (L : ℝ)) = c a x)
    (hg_per : ∀ a x (i : Fin n), g a (x + Pi.single i (L : ℝ)) = g a x)
    (hc_lp : ∀ a, MemLpOn (cube n L) p (c a))
    (hg_lp : ∀ a i, MemLpOn (cube n L) p (fun x => g a x i))
    (hwg : ∀ a, HasWeakGradientOn univ (c a) (g a)) : PeriodicCorrector m n p L :=
  PeriodicCorrector.ofCellMemLp hL (fun x a => Φ.value x a + c a x)
    (fun x a i => Φ.gradient x a i + g a x i)
    (fun x i => by funext a; simp only [Φ.periodic_value, hc_per])
    (fun x i => by funext a j; simp only [Φ.periodic_gradient, hg_per])
    (fun a => (Φ.value_memLp_cube a).add (hc_lp a))
    (fun a i => (Φ.gradient_memLp_cube a i).add (hg_lp a i))
    (fun a => by
      have hfin : IsFiniteMeasure (volume.restrict (cube n L)) :=
        isFiniteMeasure_restrict.mpr (finite_volume_cube n L)
      have := hasWeakGradientOn_univ_add (Φ.value_locallyIntegrable hL a)
        (locallyIntegrable_of_isPeriodicOnSupercellN hL ((hc_lp a).integrable Fact.out)
          (fun x i => hc_per a x i))
        (fun i => Φ.gradient_locallyIntegrable hL a i)
        (fun i => locallyIntegrable_of_isPeriodicOnSupercellN hL
          ((hg_lp a i).integrable Fact.out) (fun x j => by simp only [hg_per]))
        (Φ.hasWeakGradient a) (hwg a)
      exact this)

@[simp] lemma PeriodicCorrector.addCorrection_value {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ} (hL : 1 ≤ L) (Φ : PeriodicCorrector m n p L) (c g hc_per hg_per hc_lp hg_lp hwg)
    (x : Vec n) (a : Fin m) :
    (Φ.addCorrection hL c g hc_per hg_per hc_lp hg_lp hwg).value x a = Φ.value x a + c a x :=
  rfl

@[simp] lemma PeriodicCorrector.addCorrection_gradient {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ} (hL : 1 ≤ L) (Φ : PeriodicCorrector m n p L) (c g hc_per hg_per hc_lp hg_lp hwg)
    (x : Vec n) (a : Fin m) (i : Fin n) :
    (Φ.addCorrection hL c g hc_per hg_per hc_lp hg_lp hwg).gradient x a i =
      Φ.gradient x a i + g a x i :=
  rfl

/-! ## 5. Tiling of the supercell lintegral -/

/-- **Tiling of the supercell lintegral.** For an arbitrary (not necessarily measurable)
`F : ℝⁿ → [0,∞]`, the lintegral over `(0,L)ⁿ` is the sum over the `Lⁿ` unit tiles. -/
theorem lintegral_cube_eq_sum_tiles {n L : ℕ} (F : Vec n → ℝ≥0∞) :
    ∫⁻ x in cube n L, F x = ∑ z : Fin n → Fin L, ∫⁻ y in cube n 1, F (y + latVec (natVec z)) := by
  let T : (Fin n → Fin L) → Set (Vec n) := fun z => translateSet (latVec (natVec z)) (cube n 1)
  have hT_eq : ∀ z, T z = (fun x => x + -latVec (natVec z)) ⁻¹' cube n 1 := fun z =>
    (preimage_addNeg_eq_translateSet _ _).symm
  have hT_meas : ∀ z, MeasurableSet (T z) := fun z => by
    rw [hT_eq]; exact (measurableSet_supercellOpen n 1).preimage (measurable_add_const _)
  have hmem : ∀ z x, x ∈ T z ↔ ∀ i, x i - ((z i : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    intro z x
    simp only [T, mem_translateSet_iff_sub_mem, latVec_natVec]
    rfl
  have hT_sub : ∀ z, T z ⊆ cube n L := by
    intro z x hx i
    have h := (hmem z x).mp hx i
    have hz : ((z i : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast (z i).isLt
    have hz0 : (0 : ℝ) ≤ ((z i : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hT_disj : Pairwise (Function.onFun Disjoint T) := by
    intro z z' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    apply hne
    funext i
    apply Fin.ext
    have h := (hmem z x).mp hx i
    have h' := (hmem z' x).mp hx' i
    have e1 : ((z i : ℕ) : ℝ) < ((z' i : ℕ) : ℝ) + 1 := by linarith [h.1, h'.2]
    have e2 : ((z' i : ℕ) : ℝ) < ((z i : ℕ) : ℝ) + 1 := by linarith [h.2, h'.1]
    have e1' : (z i : ℕ) < (z' i : ℕ) + 1 := by exact_mod_cast e1
    have e2' : (z' i : ℕ) < (z i : ℕ) + 1 := by exact_mod_cast e2
    omega
  have hT_vol : ∀ z, volume (T z) = 1 := by
    intro z
    rw [hT_eq, measure_preimage_add_right, volume_supercellOpen n zero_le_one]
    simp
  have hU_vol : volume (⋃ z, T z) = volume (cube n L) := by
    rw [measure_iUnion hT_disj hT_meas, tsum_fintype, volume_supercellOpen n (Nat.cast_nonneg L)]
    simp [hT_vol, Finset.card_univ]
  have hae : (⋃ z, T z) =ᵐ[volume] cube n L :=
    ae_eq_of_subset_of_measure_ge (iUnion_subset hT_sub) hU_vol.ge
      (MeasurableSet.iUnion hT_meas).nullMeasurableSet (finite_volume_cube n L)
  rw [← setLIntegral_congr hae, lintegral_iUnion hT_meas hT_disj, tsum_fintype]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact ((measurePreserving_addRight_restrict_translateSet (latVec (natVec z)) (cube n 1)).lintegral_comp_emb
    (Homeomorph.addRight (latVec (natVec z))).measurableEmbedding F).symm

/-- Integer shifts leave a periodic density unchanged. -/
lemma PeriodicDensity.apply_add_latVec {m n : ℕ} (f : PeriodicDensity m n) (x : Vec n)
    (a : Fin n → ℤ) (A : Mat m n) : f.toFun (x + latVec a) A = f.toFun x A := by
  have hper : IsPeriodicOnSupercell 1 (fun x => f.toFun x A) := fun x i => by
    simpa using f.periodic A x i
  rw [← intShiftVecN_one_eq_latVec]
  exact hper.add_intShiftVecN x a

/-! ## 6. The multi-tile assembly -/

/-- The shifted periodic corrector `y ↦ Φ(y + s)` as a Sobolev function on the unit cube,
for a tile shift `s = z ∈ {0,…,L-1}ⁿ`. -/
def PeriodicCorrector.tileW1p {m n : ℕ} {p : ℝ≥0∞} {L : ℕ} (Φ : PeriodicCorrector m n p L)
    (z : Fin n → Fin L) (a : Fin m) : W1pFunction (cube n 1) p :=
  ((Φ.toSobolevMap a).translate (-latVec (natVec z))).restrict (isOpen_supercellOpen n 1)
    (by
      intro y hy
      rw [mem_translateSet_iff_sub_mem]
      intro i
      have hyi := hy i
      have hz : ((z i : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast (z i).isLt
      have hz0 : (0 : ℝ) ≤ ((z i : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [Pi.sub_apply, Pi.neg_apply, latVec_natVec, sub_neg_eq_add]
      exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩)

lemma sub_neg_latVec_natVec {n L : ℕ} (y : Vec n) (z : Fin n → Fin L) :
    y - -latVec (natVec z) = fun i => y i + ((z i : ℕ) : ℝ) := by
  ext i; simp [natVec]

lemma add_latVec_natVec {n L : ℕ} (y : Vec n) (z : Fin n → Fin L) :
    y + latVec (natVec z) = fun i => y i + ((z i : ℕ) : ℝ) := by
  ext i; simp [natVec]

@[simp] lemma PeriodicCorrector.tileW1p_toFun {m n : ℕ} {p : ℝ≥0∞} {L : ℕ}
    (Φ : PeriodicCorrector m n p L) (z : Fin n → Fin L) (a : Fin m) (y : Vec n) :
    (Φ.tileW1p z a).toFun y = Φ.value (fun i => y i + ((z i : ℕ) : ℝ)) a := by
  simp only [tileW1p, W1pFunction.restrict, W1pFunction.translate_toFun]
  rw [sub_neg_latVec_natVec]; rfl

@[simp] lemma PeriodicCorrector.tileW1p_grad {m n : ℕ} {p : ℝ≥0∞} {L : ℕ}
    (Φ : PeriodicCorrector m n p L) (z : Fin n → Fin L) (a : Fin m) (y : Vec n) (i : Fin n) :
    (Φ.tileW1p z a).grad y i = Φ.gradient (fun i => y i + ((z i : ℕ) : ℝ)) a i := by
  simp only [tileW1p, W1pFunction.restrict, W1pFunction.translate_grad]
  rw [sub_neg_latVec_natVec]; rfl

lemma cube_subset_periodicBoxN_one {n L : ℕ} : cube n L ⊆ periodicBoxN n 1 L := by
  intro x hx i _
  have := hx i
  simp only [Nat.cast_one, mul_one]
  exact ⟨by linarith [this.1, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)], by linarith [this.2]⟩

/-- **Multi-tile assembly of periodic correctors** (tilewise step of Propositions 5.1 and 5.3).

The supercell `(0,L)ⁿ` is cut into the unit tiles `z + (0,1)ⁿ`, `z ∈ {0,…,L-1}ⁿ`. On each tile
the affine-periodic competitor `x ↦ ξ x + Φ(x)` is replaced by a Sobolev map `w z` agreeing
with it (value and gradient) outside `[δ/2, 1-δ/2]ⁿ`. Then there is a genuine `L`-periodic
corrector `Φ'` whose affine-corrected value and gradient on each open tile are those of `w z`,
and whose supercell energy is the average of the tile energies, for every periodic density
(also when energies are infinite). No measurability of the integrands is required. -/
theorem exists_periodicCorrector_of_tile_maps {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (_hp_top : p ≠ ⊤)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) (Φ : PeriodicCorrector m n p L)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (w : (Fin n → Fin L) → SobolevMap m n (cube n 1) p)
    (hw_val : ∀ z a, ∀ x ∈ cube n 1, x ∉ innerClosedCube n (δ / 2) →
      (w z a).toFun x = (∑ i, ξ a i * (x i + (z i : ℕ))) +
        Φ.value (fun i => x i + ((z i : ℕ) : ℝ)) a)
    (hw_grad : ∀ z a i, ∀ x ∈ cube n 1, x ∉ innerClosedCube n (δ / 2) →
      (w z a).grad x i = ξ a i + Φ.gradient (fun i => x i + ((z i : ℕ) : ℝ)) a i) :
    ∃ Φ' : PeriodicCorrector m n p L,
      (∀ f : PeriodicDensity m n,
        supercellEnergy f L ξ Φ' =
          (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ *
            ∑ z : Fin n → Fin L, integralEnergy f (cube n 1) (w z).gradient) ∧
      (∀ z : Fin n → Fin L, ∀ a, ∀ x ∈ cube n 1,
        Φ'.value (fun i => x i + ((z i : ℕ) : ℝ)) a =
          (w z a).toFun x - ∑ i, ξ a i * (x i + (z i : ℕ))) ∧
      (∀ z : Fin n → Fin L, ∀ a i, ∀ x ∈ cube n 1,
        Φ'.gradient (fun i => x i + ((z i : ℕ) : ℝ)) a i = (w z a).grad x i - ξ a i) := by
  have hp : 1 ≤ p := Fact.out
  -- the tile defects `d z a = w z a - (affine + Φ(· + z))`
  let d : (Fin n → Fin L) → Fin m → W1pFunction (cube n 1) p := fun z a =>
    (w z a).sub hp ((affineW1p p (fun i => ξ a i) (latVec (natVec z))).add hp (Φ.tileW1p z a))
  have hd_val : ∀ z a y, (d z a).toFun y = (w z a).toFun y -
      ((∑ i, ξ a i * (y i + ((z i : ℕ) : ℝ))) + Φ.value (fun i => y i + ((z i : ℕ) : ℝ)) a) := by
    intro z a y
    simp [d, latVec_natVec]
  have hd_grad : ∀ z a y i, (d z a).grad y i = (w z a).grad y i -
      (ξ a i + Φ.gradient (fun i => y i + ((z i : ℕ) : ℝ)) a i) := by
    intro z a y i
    simp [d]
  have hd0 : ∀ z a, ∀ y ∈ cube n 1, y ∉ innerClosedCube n (δ / 2) →
      (d z a).toFun y = 0 ∧ (d z a).grad y = 0 := by
    intro z a y hy hin
    refine ⟨?_, ?_⟩
    · rw [hd_val, hw_val z a y hy hin]; ring
    · funext i; rw [hd_grad, hw_grad z a i y hy hin]; simp
  let D : Fin m → (Fin n → ℤ) → W1pFunction (cube n 1) p := fun a b => d (tileIndex hL b) a
  let c : Fin m → Vec n → ℝ := fun a => latticeAssemble fun b => (D a b).toFun
  let g : Fin m → Vec n → Vec n := fun a => latticeAssemble fun b => (D a b).grad
  have hc_tile : ∀ a b, ∀ y ∈ cube n 1, c a (y + latVec b) = (D a b).toFun y :=
    fun a b y hy => latticeAssemble_add_latVec _ hy b
  have hg_tile : ∀ a b, ∀ y ∈ cube n 1, g a (y + latVec b) = (D a b).grad y :=
    fun a b y hy => latticeAssemble_add_latVec _ hy b
  have hDper : ∀ a b (i : Fin n), D a (b + Pi.single i (L : ℤ)) = D a b := by
    intro a b i; simp only [D, tileIndex_add_single]
  have hc_per : ∀ a x (i : Fin n), c a (x + Pi.single i (L : ℝ)) = c a x := fun a x i =>
    latticeAssemble_periodic (fun b => (D a b).toFun) (fun b i => by rw [hDper]) x i
  have hg_per : ∀ a x (i : Fin n), g a (x + Pi.single i (L : ℝ)) = g a x := fun a x i =>
    latticeAssemble_periodic (fun b => (D a b).grad) (fun b i => by rw [hDper]) x i
  have hc_lp : ∀ a, MemLpOn (cube n L) p (c a) := by
    intro a
    refine memLpOn_mono cube_subset_periodicBoxN_one (memLp_periodicBoxN_of_unitTiles fun b => ?_)
    refine (D a b).memLp.ae_eq ((ae_restrict_iff' (measurableSet_supercellOpen n 1)).mpr
      (Filter.Eventually.of_forall fun y hy => (hc_tile a b y hy).symm))
  have hg_lp : ∀ a i, MemLpOn (cube n L) p (fun x => g a x i) := by
    intro a i
    refine memLpOn_mono cube_subset_periodicBoxN_one (memLp_periodicBoxN_of_unitTiles fun b => ?_)
    refine ((D a b).gradMemLp i).ae_eq ((ae_restrict_iff' (measurableSet_supercellOpen n 1)).mpr
      (Filter.Eventually.of_forall fun y hy => by simp only [hg_tile a b y hy]))
  have hwg : ∀ a, HasWeakGradientOn univ (c a) (g a) := fun a =>
    hasWeakGradientOn_univ_latticeAssemble hp hδ (by linarith) (D a) (fun b => hd0 _ a)
  let Φ' := Φ.addCorrection hL c g hc_per hg_per hc_lp hg_lp hwg
  have hval : ∀ z : Fin n → Fin L, ∀ a, ∀ x ∈ cube n 1,
      Φ'.value (fun i => x i + ((z i : ℕ) : ℝ)) a =
        (w z a).toFun x - ∑ i, ξ a i * (x i + (z i : ℕ)) := by
    intro z a x hx
    simp only [Φ', PeriodicCorrector.addCorrection_value]
    rw [← add_latVec_natVec, hc_tile a _ x hx]
    simp only [D, tileIndex_natVec, add_latVec_natVec]
    rw [hd_val]; ring
  have hgrad : ∀ z : Fin n → Fin L, ∀ a i, ∀ x ∈ cube n 1,
      Φ'.gradient (fun i => x i + ((z i : ℕ) : ℝ)) a i = (w z a).grad x i - ξ a i := by
    intro z a i x hx
    simp only [Φ', PeriodicCorrector.addCorrection_gradient]
    rw [← add_latVec_natVec, hg_tile a _ x hx]
    simp only [D, tileIndex_natVec, add_latVec_natVec]
    rw [hd_grad]; ring
  refine ⟨Φ', fun f => ?_, hval, hgrad⟩
  unfold supercellEnergy integralEnergy
  congr 1
  rw [lintegral_cube_eq_sum_tiles]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine setLIntegral_congr_fun (measurableSet_supercellOpen n 1) fun y hy => ?_
  rw [PeriodicDensity.apply_add_latVec]
  congr 2
  ext a i
  show ξ a i + Φ'.gradient (y + latVec (natVec z)) a i = (w z a).grad y i
  rw [add_latVec_natVec, hgrad z a i y hy]
  ring

end GClosure.Homogenization.Variational
