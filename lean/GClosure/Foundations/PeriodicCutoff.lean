module

public import GClosure.Foundations.Quasiconvexity
public import GClosure.Homogenization.SobolevGluing
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-!
# Periodic telescoping cut-off on the planar supercell

A smooth compactly supported cut-off whose integer translates telescope, used
to pass from integrals over the plane against periodic integrands to integrals
over one supercell.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Foundations


lemma finite_volume_supercell (L : ℕ) : volume (supercellOpen 2 L) ≠ ∞ := by
  rw [volume_supercellOpen 2 (Nat.cast_nonneg L)]
  finiteness

/-! ## Periodic Telescoping Cutoff and Zero-Mean Gradient of Periodic Correctors -/

/-- Shifted smooth transition $\tau(t) = \mathrm{smoothTransition}(t + 1)$, which vanishes on
$(-\infty, -1]$ and equals $1$ on $[0, \infty)$. -/
noncomputable def periodicStep1D (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1)

/-- 1D telescoping smooth cutoff $\theta_L(t) = \tau(t) - \tau(t - L)$, supported in $[-1, L]$. -/
noncomputable def periodicCutoff1D (L : ℕ) (t : ℝ) : ℝ :=
  periodicStep1D t - periodicStep1D (t - (L : ℝ))

/-- 2D product telescoping smooth cutoff $\Phi_L(x) = \theta_L(x_0)\,\theta_L(x_1)$. -/
noncomputable def periodicCellCutoff (L : ℕ) (x : Vec 2) : ℝ :=
  periodicCutoff1D L (x 0) * periodicCutoff1D L (x 1)

lemma contDiff_periodicStep1D : ContDiff ℝ (⊤ : ℕ∞) periodicStep1D :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

lemma contDiff_periodicCutoff1D (L : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (periodicCutoff1D L) :=
  contDiff_periodicStep1D.sub (contDiff_periodicStep1D.comp (contDiff_id.sub contDiff_const))

lemma contDiff_periodicCellCutoff (L : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (periodicCellCutoff L) :=
  (contDiff_periodicCutoff1D L).comp (contDiff_apply ℝ ℝ 0) |>.mul
    ((contDiff_periodicCutoff1D L).comp (contDiff_apply ℝ ℝ 1))

lemma periodicStep1D_eq_zero_of_le {t : ℝ} (ht : t ≤ -1) : periodicStep1D t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma periodicStep1D_eq_one_of_nonneg {t : ℝ} (ht : 0 ≤ t) : periodicStep1D t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma periodicCutoff1D_eq_zero_of_notMem (L : ℕ) {t : ℝ}
    (ht : t ∉ Set.Icc (-1 : ℝ) (L : ℝ)) : periodicCutoff1D L t = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  rcases ht with ht | ht
  · unfold periodicCutoff1D
    rw [periodicStep1D_eq_zero_of_le ht.le, periodicStep1D_eq_zero_of_le (by linarith), sub_self]
  · unfold periodicCutoff1D
    rw [periodicStep1D_eq_one_of_nonneg (by linarith),
      periodicStep1D_eq_one_of_nonneg (by linarith), sub_self]

lemma hasCompactSupport_periodicCutoff1D (L : ℕ) :
    HasCompactSupport (periodicCutoff1D L) := by
  rw [HasCompactSupport]
  have hsub : Function.support (periodicCutoff1D L) ⊆ Set.Icc (-1 : ℝ) (L : ℝ) := by
    intro t ht
    by_contra hnot
    exact ht (periodicCutoff1D_eq_zero_of_notMem L hnot)
  exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    (closure_minimal hsub isClosed_Icc)

lemma hasCompactSupport_deriv_periodicStep1D :
    HasCompactSupport (deriv periodicStep1D) := by
  rw [HasCompactSupport]
  have hsub : Function.support (deriv periodicStep1D) ⊆ Set.Icc (-1 : ℝ) 0 := by
    intro t ht
    rw [Set.mem_Icc]
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    apply ht
    rcases hnot with hlt | hgt
    · have hev : periodicStep1D =ᶠ[𝓝 t] 0 := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        exact periodicStep1D_eq_zero_of_le hs.le
      simpa using hev.deriv_eq
    · have hev : periodicStep1D =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        exact periodicStep1D_eq_one_of_nonneg hs.le
      simpa using hev.deriv_eq
  exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    (closure_minimal hsub isClosed_Icc)

/-- A 2D product of compactly supported continuous 1D profiles has compact support on `Vec 2`. -/
private lemma hasCompactSupport_prod_two {f g : ℝ → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun x : Vec 2 => f (x 0) * g (x 1)) := by
  rw [HasCompactSupport]
  obtain ⟨Rf, _, hRf⟩ := hf.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨Rg, _, hRg⟩ := hg.isCompact.isBounded.exists_pos_norm_le
  let R := max Rf Rg
  let K : Set (Vec 2) := Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)
  have hsub : Function.support (fun x : Vec 2 => f (x 0) * g (x 1)) ⊆ K := by
    intro x hx
    have hfx : x 0 ∈ tsupport f :=
      subset_tsupport f (fun h0 => hx (by simp [h0]))
    have hgx : x 1 ∈ tsupport g :=
      subset_tsupport g (fun h0 => hx (by simp [h0]))
    have h0 : |x 0| ≤ R := by
      have h := hRf (x 0) hfx
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left Rf Rg)
    have h1 : |x 1| ≤ R := by
      have h := hRg (x 1) hgx
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_right Rf Rg)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i <;> dsimp only
      · exact (abs_le.mp h0).1
      · exact (abs_le.mp h1).1
    · fin_cases i <;> dsimp only
      · exact (abs_le.mp h0).2
      · exact (abs_le.mp h1).2
  exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    (closure_minimal hsub isClosed_Icc)

lemma hasCompactSupport_periodicCellCutoff (L : ℕ) :
    HasCompactSupport (periodicCellCutoff L) :=
  hasCompactSupport_prod_two (hasCompactSupport_periodicCutoff1D L)
    (hasCompactSupport_periodicCutoff1D L)

lemma deriv_periodicCutoff1D (L : ℕ) (t : ℝ) :
    deriv (periodicCutoff1D L) t =
      deriv periodicStep1D t - deriv periodicStep1D (t - (L : ℝ)) := by
  have h1 : HasDerivAt periodicStep1D (deriv periodicStep1D t) t :=
    (contDiff_periodicStep1D.differentiable (by simp)).differentiableAt.hasDerivAt
  have h2' : HasDerivAt (periodicStep1D ∘ fun s => s - (L : ℝ))
      (deriv periodicStep1D (t - (L : ℝ)) * 1) t :=
    HasDerivAt.comp t
      (contDiff_periodicStep1D.differentiable (by simp)).differentiableAt.hasDerivAt
      ((hasDerivAt_id t).sub_const (L : ℝ))
  rw [mul_one] at h2'
  have h2 : HasDerivAt (fun s => periodicStep1D (s - (L : ℝ)))
      (deriv periodicStep1D (t - (L : ℝ))) t := h2'
  exact (h1.sub h2).deriv

lemma fderiv_periodicCellCutoff_basisVec (L : ℕ) (x : Vec 2) (b : Fin 2) :
    (fderiv ℝ (periodicCellCutoff L) x) (basisVec b) =
      if b = 0 then deriv (periodicCutoff1D L) (x 0) * periodicCutoff1D L (x 1)
      else periodicCutoff1D L (x 0) * deriv (periodicCutoff1D L) (x 1) := by
  have hd0 : HasFDerivAt (fun y : Vec 2 => periodicCutoff1D L (y 0))
      (deriv (periodicCutoff1D L) (x 0) • (ContinuousLinearMap.proj (0 : Fin 2) : Vec 2 →L[ℝ] ℝ)) x :=
    ((contDiff_periodicCutoff1D L).differentiable (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt
      x (hasFDerivAt_apply (0 : Fin 2) x)
  have hd1 : HasFDerivAt (fun y : Vec 2 => periodicCutoff1D L (y 1))
      (deriv (periodicCutoff1D L) (x 1) • (ContinuousLinearMap.proj (1 : Fin 2) : Vec 2 →L[ℝ] ℝ)) x :=
    ((contDiff_periodicCutoff1D L).differentiable (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt
      x (hasFDerivAt_apply (1 : Fin 2) x)
  have hmul : HasFDerivAt (periodicCellCutoff L) _ x := hd0.mul hd1
  rw [hmul.fderiv]
  fin_cases b <;>
    simp [basisVec, ContinuousLinearMap.proj_apply, mul_comm]

/-- For any $L$-periodic locally integrable function $F : \mathrm{Vec}\,2 \to \mathbb{R}$,
testing against any partial derivative $\partial_b \Phi_L$ gives zero integral. -/
theorem integral_mul_fderiv_periodicCellCutoff_eq_zero (L : ℕ) {F : Vec 2 → ℝ}
    (hF_loc : LocallyIntegrable F volume) (hF_per : IsPeriodicOnSupercell L F) (b : Fin 2) :
    (∫ x, F x * (fderiv ℝ (periodicCellCutoff L) x) (basisVec b)) = 0 := by
  have hd_cont : Continuous (deriv periodicStep1D) :=
    contDiff_periodicStep1D.continuous_deriv (by simp)
  have hθ_cont : Continuous (periodicCutoff1D L) :=
    (contDiff_periodicCutoff1D L).continuous
  fin_cases b
  · change (∫ x : Vec 2, F x * (fderiv ℝ (periodicCellCutoff L) x) (basisVec 0)) = 0
    let ψ₀ : Vec 2 → ℝ := fun x => deriv periodicStep1D (x 0) * periodicCutoff1D L (x 1)
    let v₀ : Vec 2 := Pi.single 0 (L : ℝ)
    have hψ₀_cont : Continuous ψ₀ :=
      (hd_cont.comp (continuous_apply 0)).mul (hθ_cont.comp (continuous_apply 1))
    have hψ₀_supp : HasCompactSupport ψ₀ :=
      hasCompactSupport_prod_two hasCompactSupport_deriv_periodicStep1D
        (hasCompactSupport_periodicCutoff1D L)
    have hint1 : Integrable (fun x => F x * ψ₀ x) volume := by
      simpa [smul_eq_mul] using
        hF_loc.integrable_smul_right_of_hasCompactSupport hψ₀_cont hψ₀_supp
    have hshift_eq : (fun x => F x * ψ₀ (x - v₀)) = (fun x => (fun y => F y * ψ₀ y) (x - v₀)) := by
      funext x
      have hper := hF_per (x - v₀) 0
      have hv : x - v₀ + v₀ = x := sub_add_cancel x v₀
      rw [hv] at hper
      dsimp [ψ₀]
      rw [← hper]
    have hint2 : Integrable (fun x => F x * ψ₀ (x - v₀)) volume := by
      rw [hshift_eq]
      exact hint1.comp_sub_right v₀
    have hfun : (fun x => F x * (fderiv ℝ (periodicCellCutoff L) x) (basisVec 0)) =
        fun x => F x * ψ₀ x - F x * ψ₀ (x - v₀) := by
      funext x
      rw [fderiv_periodicCellCutoff_basisVec L x 0]
      simp only [ ↓reduceIte, deriv_periodicCutoff1D, ψ₀, v₀, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
      ring
    rw [hfun, integral_sub hint1 hint2, hshift_eq,
      integral_sub_right_eq_self (fun y => F y * ψ₀ y) v₀, sub_self]
  · change (∫ x : Vec 2, F x * (fderiv ℝ (periodicCellCutoff L) x) (basisVec 1)) = 0
    let ψ₁ : Vec 2 → ℝ := fun x => periodicCutoff1D L (x 0) * deriv periodicStep1D (x 1)
    let v₁ : Vec 2 := Pi.single 1 (L : ℝ)
    have hψ₁_cont : Continuous ψ₁ :=
      (hθ_cont.comp (continuous_apply 0)).mul (hd_cont.comp (continuous_apply 1))
    have hψ₁_supp : HasCompactSupport ψ₁ :=
      hasCompactSupport_prod_two (hasCompactSupport_periodicCutoff1D L)
        hasCompactSupport_deriv_periodicStep1D
    have hint1 : Integrable (fun x => F x * ψ₁ x) volume := by
      simpa [smul_eq_mul] using
        hF_loc.integrable_smul_right_of_hasCompactSupport hψ₁_cont hψ₁_supp
    have hshift_eq : (fun x => F x * ψ₁ (x - v₁)) = (fun x => (fun y => F y * ψ₁ y) (x - v₁)) := by
      funext x
      have hper := hF_per (x - v₁) 1
      have hv : x - v₁ + v₁ = x := sub_add_cancel x v₁
      rw [hv] at hper
      dsimp [ψ₁]
      rw [← hper]
    have hint2 : Integrable (fun x => F x * ψ₁ (x - v₁)) volume := by
      rw [hshift_eq]
      exact hint1.comp_sub_right v₁
    have hfun : (fun x => F x * (fderiv ℝ (periodicCellCutoff L) x) (basisVec 1)) =
        fun x => F x * ψ₁ x - F x * ψ₁ (x - v₁) := by
      funext x
      rw [fderiv_periodicCellCutoff_basisVec L x 1]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, deriv_periodicCutoff1D, ψ₁, v₁,
        Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        sub_zero]
      ring
    rw [hfun, integral_sub hint1 hint2, hshift_eq,
      integral_sub_right_eq_self (fun y => F y * ψ₁ y) v₁, sub_self]

/-- The 1D transition remainder $w(t) = \mathbf{1}_{[-1, 0)}(t)\,\tau(t)$. -/
noncomputable def periodicRem1D : ℝ → ℝ :=
  (Set.Ico (-1 : ℝ) 0).indicator periodicStep1D

/-- The 1D half-open cell indicator $\chi_L(t) = \mathbf{1}_{[0, L)}(t)$. -/
noncomputable def cellIndicator1D (L : ℕ) : ℝ → ℝ :=
  (Set.Ico (0 : ℝ) (L : ℝ)).indicator (fun _ => 1)

lemma periodicStep1D_eq_Ici_add_rem (t : ℝ) :
    periodicStep1D t = (Set.Ici (0 : ℝ)).indicator (fun _ => 1) t + periodicRem1D t := by
  unfold periodicRem1D
  by_cases ht0 : 0 ≤ t
  · have hnot : t ∉ Set.Ico (-1 : ℝ) 0 := fun h => not_lt_of_ge ht0 h.2
    simp [Set.mem_Ici.mpr ht0, hnot, periodicStep1D_eq_one_of_nonneg ht0]
  · have hnot0 : t ∉ Set.Ici (0 : ℝ) := ht0
    push Not at ht0
    by_cases ht1 : -1 ≤ t
    · have hmem : t ∈ Set.Ico (-1 : ℝ) 0 := ⟨ht1, ht0⟩
      simp [hnot0, hmem]
    · push Not at ht1
      have hnot1 : t ∉ Set.Ico (-1 : ℝ) 0 := fun h => not_lt_of_ge h.1 ht1
      simp [hnot0, hnot1, periodicStep1D_eq_zero_of_le ht1.le]

lemma periodicCutoff1D_decomp (L : ℕ) (t : ℝ) :
    periodicCutoff1D L t =
      cellIndicator1D L t + periodicRem1D t - periodicRem1D (t - (L : ℝ)) := by
  unfold periodicCutoff1D cellIndicator1D
  rw [periodicStep1D_eq_Ici_add_rem t, periodicStep1D_eq_Ici_add_rem (t - (L : ℝ))]
  have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hIco : (Set.Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t -
      (Set.Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (t - (L : ℝ)) =
      (Set.Ico (0 : ℝ) (L : ℝ)).indicator (fun _ => (1 : ℝ)) t := by
    by_cases ht0 : 0 ≤ t
    · by_cases htL : t < (L : ℝ)
      · have hmem : t ∈ Set.Ico (0 : ℝ) (L : ℝ) := ⟨ht0, htL⟩
        have hsub : ¬ (0 ≤ t - (L : ℝ)) := by linarith
        simp [Set.mem_Ici.mpr ht0, hmem, hsub]
      · push Not at htL
        have hnot : t ∉ Set.Ico (0 : ℝ) (L : ℝ) := fun h => not_lt_of_ge htL h.2
        have hsub : 0 ≤ t - (L : ℝ) := by linarith
        simp [Set.mem_Ici.mpr ht0, hnot, hsub]
    · push Not at ht0
      have hnot0 : ¬ (0 ≤ t) := not_le_of_gt ht0
      have hnotL : ¬ (0 ≤ t - (L : ℝ)) := by linarith
      have hnotIco : t ∉ Set.Ico (0 : ℝ) (L : ℝ) := fun h => hnot0 h.1
      simp [hnot0, hnotL, hnotIco]
  linarith

private lemma measurable_periodicRem1D : Measurable periodicRem1D :=
  contDiff_periodicStep1D.continuous.measurable.indicator measurableSet_Ico

private lemma measurable_cellIndicator1D (L : ℕ) : Measurable (cellIndicator1D L) :=
  measurable_const.indicator measurableSet_Ico

private lemma norm_periodicRem1D_le_one (t : ℝ) : ‖periodicRem1D t‖ ≤ 1 := by
  unfold periodicRem1D
  by_cases ht : t ∈ Set.Ico (-1 : ℝ) 0
  · simp only [Set.indicator_of_mem ht, Real.norm_eq_abs, periodicStep1D]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · simp [Set.indicator_of_notMem ht]

private lemma norm_cellIndicator1D_le_one (L : ℕ) (t : ℝ) : ‖cellIndicator1D L t‖ ≤ 1 := by
  unfold cellIndicator1D
  by_cases ht : t ∈ Set.Ico (0 : ℝ) (L : ℝ) <;> simp [ht]

private lemma norm_periodicCutoff1D_le_one (L : ℕ) (t : ℝ) : ‖periodicCutoff1D L t‖ ≤ 1 := by
  unfold periodicCutoff1D periodicStep1D
  rw [Real.norm_eq_abs, abs_le]
  have h1 := Real.smoothTransition.nonneg (t + 1)
  have h2 := Real.smoothTransition.le_one (t + 1)
  have h3 := Real.smoothTransition.nonneg (t - (L : ℝ) + 1)
  have h4 := Real.smoothTransition.le_one (t - (L : ℝ) + 1)
  constructor <;> linarith

private lemma integrable_mul_bounded_box {G ψ : Vec 2 → ℝ}
    (hG : LocallyIntegrable G volume) (hψ_meas : Measurable ψ)
    {R C : ℝ} (hψ_bound : ∀ x, ‖ψ x‖ ≤ C)
    (hψ_supp : ∀ x, x ∉ Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R) → ψ x = 0) :
    Integrable (fun x => G x * ψ x) volume := by
  let K : Set (Vec 2) := Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)
  have hGK : IntegrableOn G K volume := hG.integrableOn_isCompact isCompact_Icc
  have hprodK : IntegrableOn (fun x => G x * ψ x) K volume := by
    simpa [IntegrableOn, mul_comm] using
      hGK.bdd_mul hψ_meas.aestronglyMeasurable.restrict (Filter.Eventually.of_forall hψ_bound)
  rw [← integrableOn_univ]
  refine hprodK.of_forall_sdiff_eq_zero MeasurableSet.univ ?_
  intro x hx
  rw [hψ_supp x hx.2, mul_zero]

private lemma periodicRem1D_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Set.Icc (-1 : ℝ) 0) :
    periodicRem1D t = 0 := by
  unfold periodicRem1D
  apply Set.indicator_of_notMem
  intro hmem
  exact ht ⟨hmem.1, hmem.2.le⟩

private lemma cellIndicator1D_eq_zero_of_notMem (L : ℕ) {t : ℝ}
    (ht : t ∉ Set.Icc (0 : ℝ) (L : ℝ)) : cellIndicator1D L t = 0 := by
  unfold cellIndicator1D
  apply Set.indicator_of_notMem
  intro hmem
  exact ht ⟨hmem.1, hmem.2.le⟩

private lemma integrable_mul_prod_two (L : ℕ) {G : Vec 2 → ℝ}
    (hG : LocallyIntegrable G volume) {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_b : ∀ t, ‖f t‖ ≤ 1) (hg_b : ∀ t, ‖g t‖ ≤ 1)
    (hf_supp : ∀ t, t ∉ Set.Icc (-((L : ℝ) + 1)) ((L : ℝ) + 1) → f t = 0)
    (hg_supp : ∀ t, t ∉ Set.Icc (-((L : ℝ) + 1)) ((L : ℝ) + 1) → g t = 0) :
    Integrable (fun x : Vec 2 => G x * (f (x 0) * g (x 1))) volume := by
  refine integrable_mul_bounded_box hG
    ((hf_meas.comp (measurable_pi_apply 0)).mul (hg_meas.comp (measurable_pi_apply 1)))
    (R := (L : ℝ) + 1) (C := 1) ?_ ?_
  · intro x
    rw [norm_mul]
    exact (mul_le_mul (hf_b (x 0)) (hg_b (x 1)) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  · intro x hx
    by_cases hx0 : x 0 ∈ Set.Icc (-((L : ℝ) + 1)) ((L : ℝ) + 1)
    · have hx1 : x 1 ∉ Set.Icc (-((L : ℝ) + 1)) ((L : ℝ) + 1) := by
        intro h1
        apply hx
        refine ⟨fun i => ?_, fun i => ?_⟩
        · fin_cases i <;> dsimp only
          · exact hx0.1
          · exact h1.1
        · fin_cases i <;> dsimp only
          · exact hx0.2
          · exact h1.2
      rw [hg_supp (x 1) hx1, mul_zero]
    · rw [hf_supp (x 0) hx0, zero_mul]

/-- The half-open supercell $[0, L)^2$ and the open supercell $(0, L)^2$ are a.e. equal. -/
lemma supercellHalfOpen_ae_eq_supercellOpen (L : ℕ) :
    (Set.pi Set.univ (fun _ : Fin 2 => Set.Ico (0 : ℝ) (L : ℝ))) =ᵐ[volume]
      supercellOpen 2 L := by
  let S_Ico : Set (Vec 2) := Set.pi Set.univ (fun _ : Fin 2 => Set.Ico (0 : ℝ) (L : ℝ))
  have hsub : supercellOpen 2 L ⊆ S_Ico := by
    intro x hx i _
    exact ⟨(hx i).1.le, (hx i).2⟩
  have hvol_eq : volume S_Ico = volume (supercellOpen 2 L) := by
    rw [volume_supercellOpen 2 (Nat.cast_nonneg L)]
    change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) S_Ico = (ENNReal.ofReal (L : ℝ)) ^ 2
    rw [Measure.pi_pi]
    simp [Real.volume_Ico]
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [measure_sdiff hsub (measurableSet_supercellOpen 2 L).nullMeasurableSet
      (finite_volume_supercell L), hvol_eq, tsub_self]
  · rw [sdiff_eq_empty.mpr hsub, measure_empty]

/-- For any $L$-periodic locally integrable function $G : \mathrm{Vec}\,2 \to \mathbb{R}$,
integrating $G \cdot \Phi_L$ over $\mathbb{R}^2$ recovers the cell integral $\int_{(0, L)^2} G$. -/
theorem integral_mul_periodicCellCutoff_eq_setIntegral (L : ℕ) {G : Vec 2 → ℝ}
    (hG_loc : LocallyIntegrable G volume) (hG_per : IsPeriodicOnSupercell L G) :
    (∫ x, G x * periodicCellCutoff L x) = ∫ x in supercellOpen 2 L, G x := by
  have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hθ_supp : ∀ t, t ∉ Set.Icc (-((L : ℝ) + 1)) ((L : ℝ) + 1) → periodicCutoff1D L t = 0 := by
    intro t ht
    apply periodicCutoff1D_eq_zero_of_notMem L
    intro hmem
    exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hχ_supp : ∀ t, t ∉ Set.Icc (-((L : ℝ) + 1)) ((L : ℝ) + 1) → cellIndicator1D L t = 0 := by
    intro t ht
    apply cellIndicator1D_eq_zero_of_notMem L
    intro hmem
    exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hw_supp : ∀ t, t ∉ Set.Icc (-((L : ℝ) + 1)) ((L : ℝ) + 1) → periodicRem1D t = 0 := by
    intro t ht
    apply periodicRem1D_eq_zero_of_notMem
    intro hmem
    exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hwL_supp : ∀ t, t ∉ Set.Icc (-((L : ℝ) + 1)) ((L : ℝ) + 1) →
      periodicRem1D (t - (L : ℝ)) = 0 := by
    intro t ht
    apply periodicRem1D_eq_zero_of_notMem
    intro hmem
    exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hwL_meas : Measurable (fun t : ℝ => periodicRem1D (t - (L : ℝ))) :=
    measurable_periodicRem1D.comp (measurable_id.sub measurable_const)
  -- Step 1: Telescope coordinate 0
  have hint_χθ := integrable_mul_prod_two L hG_loc (measurable_cellIndicator1D L)
    (contDiff_periodicCutoff1D L).continuous.measurable
    (norm_cellIndicator1D_le_one L) (norm_periodicCutoff1D_le_one L) hχ_supp hθ_supp
  have hint_wθ := integrable_mul_prod_two L hG_loc measurable_periodicRem1D
    (contDiff_periodicCutoff1D L).continuous.measurable
    norm_periodicRem1D_le_one (norm_periodicCutoff1D_le_one L) hw_supp hθ_supp
  have hint_wLθ := integrable_mul_prod_two L hG_loc hwL_meas
    (contDiff_periodicCutoff1D L).continuous.measurable
    (fun t => norm_periodicRem1D_le_one (t - (L : ℝ)))
    (norm_periodicCutoff1D_le_one L) hwL_supp hθ_supp
  have hint_sum0 : Integrable (fun x : Vec 2 =>
      G x * (cellIndicator1D L (x 0) * periodicCutoff1D L (x 1)) +
        G x * (periodicRem1D (x 0) * periodicCutoff1D L (x 1))) volume :=
    hint_χθ.add hint_wθ
  have hstep0_fun : (fun x : Vec 2 => G x * periodicCellCutoff L x) =
      fun x : Vec 2 =>
        (G x * (cellIndicator1D L (x 0) * periodicCutoff1D L (x 1)) +
          G x * (periodicRem1D (x 0) * periodicCutoff1D L (x 1))) -
          G x * (periodicRem1D (x 0 - (L : ℝ)) * periodicCutoff1D L (x 1)) := by
    funext x
    unfold periodicCellCutoff
    rw [periodicCutoff1D_decomp L (x 0)]
    ring
  let v₀ : Vec 2 := Pi.single 0 (L : ℝ)
  have hshift0 : (fun x : Vec 2 =>
      G x * (periodicRem1D (x 0 - (L : ℝ)) * periodicCutoff1D L (x 1))) =
      fun x : Vec 2 =>
        (fun y : Vec 2 => G y * (periodicRem1D (y 0) * periodicCutoff1D L (y 1))) (x - v₀) := by
    funext x
    have hper := hG_per (x - v₀) 0
    rw [sub_add_cancel] at hper
    dsimp [v₀]
    rw [← hper]
    simp
  have hstep0 : (∫ x, G x * periodicCellCutoff L x) =
      ∫ x, G x * (cellIndicator1D L (x 0) * periodicCutoff1D L (x 1)) := by
    rw [hstep0_fun,
      integral_sub hint_sum0 hint_wLθ,
      integral_add hint_χθ hint_wθ, hshift0,
      integral_sub_right_eq_self
        (fun y : Vec 2 => G y * (periodicRem1D (y 0) * periodicCutoff1D L (y 1))) v₀,
      add_sub_cancel_right]
  -- Step 2: Telescope coordinate 1
  have hint_χχ := integrable_mul_prod_two L hG_loc (measurable_cellIndicator1D L)
    (measurable_cellIndicator1D L)
    (norm_cellIndicator1D_le_one L) (norm_cellIndicator1D_le_one L) hχ_supp hχ_supp
  have hint_χw := integrable_mul_prod_two L hG_loc (measurable_cellIndicator1D L)
    measurable_periodicRem1D
    (norm_cellIndicator1D_le_one L) norm_periodicRem1D_le_one hχ_supp hw_supp
  have hint_χwL := integrable_mul_prod_two L hG_loc (measurable_cellIndicator1D L)
    hwL_meas
    (norm_cellIndicator1D_le_one L) (fun t => norm_periodicRem1D_le_one (t - (L : ℝ)))
    hχ_supp hwL_supp
  have hint_sum1 : Integrable (fun x : Vec 2 =>
      G x * (cellIndicator1D L (x 0) * cellIndicator1D L (x 1)) +
        G x * (cellIndicator1D L (x 0) * periodicRem1D (x 1))) volume :=
    hint_χχ.add hint_χw
  have hstep1_fun : (fun x : Vec 2 => G x * (cellIndicator1D L (x 0) * periodicCutoff1D L (x 1))) =
      fun x : Vec 2 =>
        (G x * (cellIndicator1D L (x 0) * cellIndicator1D L (x 1)) +
          G x * (cellIndicator1D L (x 0) * periodicRem1D (x 1))) -
          G x * (cellIndicator1D L (x 0) * periodicRem1D (x 1 - (L : ℝ))) := by
    funext x
    rw [periodicCutoff1D_decomp L (x 1)]
    ring
  let v₁ : Vec 2 := Pi.single 1 (L : ℝ)
  have hshift1 : (fun x : Vec 2 =>
      G x * (cellIndicator1D L (x 0) * periodicRem1D (x 1 - (L : ℝ)))) =
      fun x : Vec 2 =>
        (fun y : Vec 2 => G y * (cellIndicator1D L (y 0) * periodicRem1D (y 1))) (x - v₁) := by
    funext x
    have hper := hG_per (x - v₁) 1
    rw [sub_add_cancel] at hper
    dsimp [v₁]
    rw [← hper]
    simp
  have hstep1 : (∫ x, G x * (cellIndicator1D L (x 0) * periodicCutoff1D L (x 1))) =
      ∫ x, G x * (cellIndicator1D L (x 0) * cellIndicator1D L (x 1)) := by
    rw [hstep1_fun,
      integral_sub hint_sum1 hint_χwL,
      integral_add hint_χχ hint_χw, hshift1,
      integral_sub_right_eq_self
        (fun y : Vec 2 => G y * (cellIndicator1D L (y 0) * periodicRem1D (y 1))) v₁,
      add_sub_cancel_right]
  -- Step 3: Identify with the set integral on `supercellOpen 2 L`
  let S_Ico : Set (Vec 2) := Set.pi Set.univ (fun _ : Fin 2 => Set.Ico (0 : ℝ) (L : ℝ))
  have hS_meas : MeasurableSet S_Ico := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have h_ind : (fun x : Vec 2 => G x * (cellIndicator1D L (x 0) * cellIndicator1D L (x 1))) =
      S_Ico.indicator G := by
    funext x
    unfold cellIndicator1D
    have hmem : x ∈ S_Ico ↔ x 0 ∈ Set.Ico (0 : ℝ) (L : ℝ) ∧ x 1 ∈ Set.Ico (0 : ℝ) (L : ℝ) := by
      simp [S_Ico, Fin.forall_fin_two]
    by_cases hx : x ∈ S_Ico
    · obtain ⟨hx0, hx1⟩ := hmem.mp hx
      simp [hx, hx0, hx1]
    · by_cases hx0 : x 0 ∈ Set.Ico (0 : ℝ) (L : ℝ)
      · have hx1 : x 1 ∉ Set.Ico (0 : ℝ) (L : ℝ) := fun h1 => hx (hmem.mpr ⟨hx0, h1⟩)
        simp [hx, hx0, hx1]
      · simp [hx, hx0]
  rw [hstep0, hstep1, h_ind, integral_indicator hS_meas]
  exact setIntegral_congr_set (supercellHalfOpen_ae_eq_supercellOpen L)

end GClosure.Foundations
