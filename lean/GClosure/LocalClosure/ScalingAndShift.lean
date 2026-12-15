module

public import GClosure.LocalClosure.UniformFiniteSupercell
public import GClosure.LocalClosure.GammaBasics

@[expose] public section

/-!
# Section 7: rescaled and shifted densities

Everything is in the structure-free vocabulary of `Homogenization/RegistryStatement.lean`:
`cellEnergy p f L ξ = ⨅ φ, (ENNReal.ofReal (L ^ n))⁻¹ * integralFunctional f (0,L)ⁿ (ξ + Dφ)`
over `φ : PeriodicSobolevCorrector m n p L` (pairs `(φ, Dφ)` with
`IsPeriodicSobolevCorrector p L φ Dφ`), `homogenizedEnergy p f ξ = ⨅ L ≥ 1, cellEnergy p f L ξ`.

## Proof routes

* **Scaling (S7.a).** `g(x, A) = t^{-p} f(x, ξ + t A)` with `t > 0`. For a corrector `φ`,
  `t φ` (value and gradient multiplied by `t`) is a corrector and
  `g(x, 0 + Dφ) = t^{-p} f(x, ξ + D(tφ))`; `φ ↦ t φ` is a bijection of the correctors of
  period `j` (inverse `φ ↦ t⁻¹ φ`). `ENNReal.ofReal (c * s) = ENNReal.ofReal c * ENNReal.ofReal s`
  for `c ≥ 0`, `lintegral_const_mul'` (no measurability), `ENNReal.mul_iInf_of_ne`.
  Growth, for `t ≥ 1`, `|ξ| ≤ t`, `P = p.toReal ≥ 1`: from
  `|a + b|^P ≤ 2^{P-1} (|a|^P + |b|^P)`,
  `|ξ + tA|^P ≥ 2^{1-P} t^P |A|^P - t^P` and `|ξ + tA|^P ≤ 2^{P-1} t^P (1 + |A|^P)`.
  `matNorm` is the Frobenius norm (`matNorm_eq_frobeniusNorm`; triangle inequality and
  homogeneity may have to be proved from the definition, or found under `GClosure/`).
* **Finiteness (S7.e).** `cellEnergy_eq`, `Variational.cellEnergy_le_of_upper_growth`.
* **Shift (S7.c).** `f(x, ξ + A)`: the cell formula identity is immediate
  (`ξ + (η + Dφ) = (ξ + η) + Dφ`). `Γ`-convergence: for the liminf inequality add the
  affine maps `x ↦ ξ_{σ k} x` to the sequence and `x ↦ ξ x` to the limit (they converge
  strongly, entrywise convergence of the matrices); for the recovery sequence subtract
  `x ↦ ξ_k x` from a recovery sequence for `u + ξ x`. Affine maps as Sobolev pairs on the
  unit cube: `affinePair`, `hasWeakGradientOn_linear`, `memLp_affine_of_isBounded` in
  `GammaBasics.lean`. `SobolevWeaklyConverges` is convergence of `lpData` in the weak
  topology of the product of `L^p` spaces.
* **Uniformity on balls (S7.d).** By contradiction: a sequence of indices `σ k` (strictly
  increasing) and of matrices `ζ_k` in the ball violating the estimate; the ball is
  sequentially compact (bounded entries); along a convergent subsequence the hypothesis
  gives `H (σ (τ k)) (ζ (τ k)) → H∞ ζ`. The limit function is continuous along the
  subsequence: for each `l` choose an index `k_l` (strictly increasing) with
  `H k_l (ζ_l)` within `1/l` of `H∞ (ζ_l)` (pointwise convergence: the hypothesis for
  constant sequences), then `H k_l (ζ_l) → H∞ ζ` by the hypothesis, so `H∞ (ζ_l) → H∞ ζ`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

variable {m n : ℕ}

/-! ## 0. Private helpers: the Frobenius norm and the `p`-convexity inequality -/

/-- A matrix as a vector of the Euclidean space indexed by pairs of indices. -/
private noncomputable def ssMatE (A : Mat m n) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 (fun q => A q.1 q.2)

private lemma ss_matNorm_eq_norm (A : Mat m n) : matNorm A = ‖ssMatE A‖ := by
  rw [EuclideanSpace.norm_eq, matNorm, Fintype.sum_prod_type]
  simp [ssMatE, Real.norm_eq_abs, sq_abs]

private lemma ss_matE_add (A B : Mat m n) : ssMatE (A + B) = ssMatE A + ssMatE B := rfl

private lemma ss_matE_smul (c : ℝ) (A : Mat m n) : ssMatE (c • A) = c • ssMatE A := rfl

private lemma ss_matE_neg (A : Mat m n) : ssMatE (-A) = -ssMatE A := rfl

private lemma ss_matNorm_add_le (A B : Mat m n) : matNorm (A + B) ≤ matNorm A + matNorm B := by
  rw [ss_matNorm_eq_norm, ss_matNorm_eq_norm, ss_matNorm_eq_norm, ss_matE_add]
  exact norm_add_le _ _

private lemma ss_matNorm_smul (c : ℝ) (A : Mat m n) : matNorm (c • A) = |c| * matNorm A := by
  rw [ss_matNorm_eq_norm, ss_matNorm_eq_norm, ss_matE_smul, norm_smul, Real.norm_eq_abs]

private lemma ss_matNorm_neg (A : Mat m n) : matNorm (-A) = matNorm A := by
  rw [ss_matNorm_eq_norm, ss_matNorm_eq_norm, ss_matE_neg, norm_neg]

private lemma ss_rpow_add_le {a b P : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 1 ≤ P) :
    (a + b) ^ P ≤ 2 ^ (P - 1) * (a ^ P + b ^ P) := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hP

private lemma ss_matNorm_add_rpow_le (A B : Mat m n) {P : ℝ} (hP : 1 ≤ P) :
    matNorm (A + B) ^ P ≤ 2 ^ (P - 1) * (matNorm A ^ P + matNorm B ^ P) :=
  (Real.rpow_le_rpow (matNorm_nonneg _) (ss_matNorm_add_le A B) (by linarith)).trans
    (ss_rpow_add_le (matNorm_nonneg _) (matNorm_nonneg _) hP)

private lemma ss_two_rpow_mul (P : ℝ) : (2 : ℝ) ^ (1 - P) * 2 ^ (P - 1) = 1 := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have : (1 - P) + (P - 1) = 0 := by ring
  rw [this, Real.rpow_zero]

/-- `2^{1-P} |B|^P - |C|^P ≤ |C + B|^P`. -/
private lemma ss_lower (B C : Mat m n) {P : ℝ} (hP : 1 ≤ P) :
    2 ^ (1 - P) * matNorm B ^ P - matNorm C ^ P ≤ matNorm (C + B) ^ P := by
  have h := ss_matNorm_add_rpow_le (C + B) (-C) hP
  rw [show C + B + -C = B by abel, ss_matNorm_neg] at h
  have hc : (0 : ℝ) ≤ 2 ^ (1 - P) := (Real.rpow_pos_of_pos two_pos _).le
  calc 2 ^ (1 - P) * matNorm B ^ P - matNorm C ^ P
      ≤ 2 ^ (1 - P) * (2 ^ (P - 1) * (matNorm (C + B) ^ P + matNorm C ^ P)) -
          matNorm C ^ P := by
        have := mul_le_mul_of_nonneg_left h hc
        linarith
    _ = matNorm (C + B) ^ P := by
        rw [← mul_assoc, ss_two_rpow_mul]
        ring

private lemma ss_one_le_toReal {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) : 1 ≤ p.toReal := by
  have := ENNReal.toReal_mono hp_top hp
  simpa using this

private lemma ss_scaled_lower {P t α₁ α₂ fv : ℝ} (hP : 1 ≤ P) (ht : 1 ≤ t) {ξ A : Mat m n}
    (hξ : matNorm ξ ≤ t) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlow : α₁ * matNorm (ξ + t • A) ^ P - α₂ ≤ fv) :
    2 ^ (1 - P) * α₁ * matNorm A ^ P - (α₁ + α₂) ≤ (t ^ P)⁻¹ * fv := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hT1 : 1 ≤ t ^ P := Real.one_le_rpow ht (by linarith)
  have hT0 : 0 < t ^ P := lt_of_lt_of_le one_pos hT1
  have hξT : matNorm ξ ^ P ≤ t ^ P := Real.rpow_le_rpow (matNorm_nonneg _) hξ (by linarith)
  have hsm : matNorm (t • A) ^ P = t ^ P * matNorm A ^ P := by
    rw [ss_matNorm_smul, abs_of_pos ht0, Real.mul_rpow ht0.le (matNorm_nonneg _)]
  have h := ss_lower (t • A) ξ hP
  rw [hsm] at h
  have h1 : 2 ^ (1 - P) * matNorm A ^ P - 1 ≤ matNorm (ξ + t • A) ^ P / t ^ P := by
    rw [le_div_iff₀ hT0]
    have e : (2 ^ (1 - P) * matNorm A ^ P - 1) * t ^ P =
        2 ^ (1 - P) * (t ^ P * matNorm A ^ P) - t ^ P := by ring
    rw [e]
    linarith
  have h2 : α₂ / t ^ P ≤ α₂ := div_le_self hα₂.le hT1
  calc 2 ^ (1 - P) * α₁ * matNorm A ^ P - (α₁ + α₂)
      = α₁ * (2 ^ (1 - P) * matNorm A ^ P - 1) - α₂ := by ring
    _ ≤ α₁ * (matNorm (ξ + t • A) ^ P / t ^ P) - α₂ / t ^ P :=
        sub_le_sub (mul_le_mul_of_nonneg_left h1 hα₁.le) h2
    _ = (t ^ P)⁻¹ * (α₁ * matNorm (ξ + t • A) ^ P - α₂) := by ring
    _ ≤ (t ^ P)⁻¹ * fv := mul_le_mul_of_nonneg_left hlow (inv_nonneg.2 hT0.le)

private lemma ss_scaled_upper {P t α₃ fv : ℝ} (hP : 1 ≤ P) (ht : 1 ≤ t) {ξ A : Mat m n}
    (hξ : matNorm ξ ≤ t) (hα₃ : 0 < α₃)
    (hup : fv ≤ α₃ * (1 + matNorm (ξ + t • A) ^ P)) :
    (t ^ P)⁻¹ * fv ≤ (1 + 2 ^ (P - 1)) * α₃ * (1 + matNorm A ^ P) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hT1 : 1 ≤ t ^ P := Real.one_le_rpow ht (by linarith)
  have hT0 : 0 < t ^ P := lt_of_lt_of_le one_pos hT1
  have hξT : matNorm ξ ^ P ≤ t ^ P := Real.rpow_le_rpow (matNorm_nonneg _) hξ (by linarith)
  have hsm : matNorm (t • A) ^ P = t ^ P * matNorm A ^ P := by
    rw [ss_matNorm_smul, abs_of_pos ht0, Real.mul_rpow ht0.le (matNorm_nonneg _)]
  have hd : (0 : ℝ) ≤ 2 ^ (P - 1) := (Real.rpow_pos_of_pos two_pos _).le
  have hM : 0 ≤ matNorm A ^ P := Real.rpow_nonneg (matNorm_nonneg _) _
  have h := ss_matNorm_add_rpow_le ξ (t • A) hP
  rw [hsm] at h
  have hN : matNorm (ξ + t • A) ^ P ≤ 2 ^ (P - 1) * (t ^ P + t ^ P * matNorm A ^ P) :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) hd)
  have hTinv : 0 ≤ (t ^ P)⁻¹ := inv_nonneg.2 hT0.le
  have hTT : (t ^ P)⁻¹ * t ^ P = 1 := inv_mul_cancel₀ hT0.ne'
  have hTle : (t ^ P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  calc (t ^ P)⁻¹ * fv ≤ (t ^ P)⁻¹ * (α₃ * (1 + matNorm (ξ + t • A) ^ P)) :=
        mul_le_mul_of_nonneg_left hup hTinv
    _ ≤ (t ^ P)⁻¹ * (α₃ * (1 + 2 ^ (P - 1) * (t ^ P + t ^ P * matNorm A ^ P))) := by
        gcongr
    _ = α₃ * ((t ^ P)⁻¹ + 2 ^ (P - 1) * ((t ^ P)⁻¹ * t ^ P) * (1 + matNorm A ^ P)) := by
        ring
    _ = α₃ * ((t ^ P)⁻¹ + 2 ^ (P - 1) * (1 + matNorm A ^ P)) := by rw [hTT, mul_one]
    _ ≤ α₃ * (1 + 2 ^ (P - 1) * (1 + matNorm A ^ P)) := by
        gcongr
    _ ≤ (1 + 2 ^ (P - 1)) * α₃ * (1 + matNorm A ^ P) := by
        have e : (1 + 2 ^ (P - 1)) * α₃ * (1 + matNorm A ^ P) =
            α₃ * (1 + 2 ^ (P - 1) * (1 + matNorm A ^ P)) + α₃ * matNorm A ^ P := by ring
        rw [e]
        linarith [mul_nonneg hα₃.le hM]

private lemma ss_shift_lower {P R α₁ α₂ fv : ℝ} (hP : 1 ≤ P) {ξ A : Mat m n}
    (hξ : matNorm ξ ≤ R) (hα₁ : 0 < α₁)
    (hlow : α₁ * matNorm (ξ + A) ^ P - α₂ ≤ fv) :
    2 ^ (1 - P) * α₁ * matNorm A ^ P - (α₁ * R ^ P + α₂) ≤ fv := by
  have hξR : matNorm ξ ^ P ≤ R ^ P := Real.rpow_le_rpow (matNorm_nonneg _) hξ (by linarith)
  have h := ss_lower A ξ hP
  have h' : 2 ^ (1 - P) * matNorm A ^ P - R ^ P ≤ matNorm (ξ + A) ^ P := by linarith
  calc 2 ^ (1 - P) * α₁ * matNorm A ^ P - (α₁ * R ^ P + α₂)
      = α₁ * (2 ^ (1 - P) * matNorm A ^ P - R ^ P) - α₂ := by ring
    _ ≤ α₁ * matNorm (ξ + A) ^ P - α₂ :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left h' hα₁.le) _
    _ ≤ fv := hlow

private lemma ss_shift_upper {P R C fv : ℝ} (hP : 1 ≤ P) (hR : 0 ≤ R) {ξ A : Mat m n}
    (hξ : matNorm ξ ≤ R) (hC : 0 ≤ C)
    (hup : fv ≤ C * (1 + matNorm (ξ + A) ^ P)) :
    fv ≤ C * (1 + 2 ^ (P - 1) * (1 + R ^ P)) * (1 + matNorm A ^ P) := by
  have hξR : matNorm ξ ^ P ≤ R ^ P := Real.rpow_le_rpow (matNorm_nonneg _) hξ (by linarith)
  have hd : (0 : ℝ) ≤ 2 ^ (P - 1) := (Real.rpow_pos_of_pos two_pos _).le
  have hM : 0 ≤ matNorm A ^ P := Real.rpow_nonneg (matNorm_nonneg _) _
  have hRP : 0 ≤ R ^ P := Real.rpow_nonneg hR _
  have h := ss_matNorm_add_rpow_le ξ A hP
  have hN : matNorm (ξ + A) ^ P ≤ 2 ^ (P - 1) * (R ^ P + matNorm A ^ P) :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) hd)
  have key : 1 + 2 ^ (P - 1) * (R ^ P + matNorm A ^ P) ≤
      (1 + 2 ^ (P - 1) * (1 + R ^ P)) * (1 + matNorm A ^ P) := by
    have e : (1 + 2 ^ (P - 1) * (1 + R ^ P)) * (1 + matNorm A ^ P) =
        1 + 2 ^ (P - 1) * (R ^ P + matNorm A ^ P) + matNorm A ^ P + 2 ^ (P - 1) +
          2 ^ (P - 1) * (R ^ P * matNorm A ^ P) := by ring
    rw [e]
    linarith [mul_nonneg hd (mul_nonneg hRP hM)]
  calc fv ≤ C * (1 + matNorm (ξ + A) ^ P) := hup
    _ ≤ C * (1 + 2 ^ (P - 1) * (R ^ P + matNorm A ^ P)) := by gcongr
    _ ≤ C * ((1 + 2 ^ (P - 1) * (1 + R ^ P)) * (1 + matNorm A ^ P)) :=
        mul_le_mul_of_nonneg_left key hC
    _ = C * (1 + 2 ^ (P - 1) * (1 + R ^ P)) * (1 + matNorm A ^ P) := by ring

/-! ## 0'. Private helpers: rescaling correctors -/

private lemma ss_hasWeakGradientOn_const_mul {U : Set (Vec n)} {u : Vec n → ℝ}
    {Du : Vec n → Vec n} (h : HasWeakGradientOn U u Du) (c : ℝ) :
    HasWeakGradientOn U (fun x => c * u x) (fun x i => c * Du x i) := by
  intro i φ hφ hφc hs
  have e := h i φ hφ hφc hs
  simp only [mul_assoc, integral_const_mul]
  rw [e]
  ring

/-- The corrector `c φ`. -/
private noncomputable def ssSmulCorrector {p : ℝ≥0∞} {L : ℕ} (c : ℝ)
    (φ : PeriodicSobolevCorrector m n p L) : PeriodicSobolevCorrector m n p L :=
  ⟨(fun x => c • φ.val.1 x, fun x => c • φ.val.2 x),
    fun x i => by simp only [φ.property.1 x i],
    fun x i => by simp only [φ.property.2.1 x i],
    fun R hR a => (φ.property.2.2.1 R hR a).const_mul c,
    fun R hR a i => (φ.property.2.2.2.1 R hR a i).const_mul c,
    fun a => ss_hasWeakGradientOn_const_mul (φ.property.2.2.2.2 a) c⟩

/-! ## 1. The rescaled density (S7.a) -/

/-- The rescaled density `g(x, A) = t^{-p} f(x, ξ + t A)`. -/
noncomputable def scaledDensity (p : ℝ≥0∞) (f : Vec n → Mat m n → ℝ) (ξ : Mat m n) (t : ℝ) :
    Vec n → Mat m n → ℝ :=
  fun x A => (t ^ p.toReal)⁻¹ * f x (ξ + t • A)

theorem isPeriodicCaratheodoryDensity_scaledDensity (p : ℝ≥0∞) {f : Vec n → Mat m n → ℝ}
    (hf : IsPeriodicCaratheodoryDensity f) (ξ : Mat m n) {t : ℝ} (ht : 0 < t) :
    IsPeriodicCaratheodoryDensity (scaledDensity p f ξ t) := by
  obtain ⟨h0, hmeas, hcont, hper⟩ := hf
  have hc : 0 ≤ (t ^ p.toReal)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg ht.le _)
  refine ⟨?_, fun A => (hmeas _).const_mul _, ?_, fun A x i => ?_⟩
  · filter_upwards [h0] with x hx A using mul_nonneg hc (hx _)
  · filter_upwards [hcont] with x hx
    exact continuous_const.mul (hx.comp (continuous_const.add (continuous_const_smul t)))
  · simp only [scaledDensity, hper]

/-- For `t ≥ 1` and `|ξ| ≤ t` the rescaled density belongs to `𝓕(β, p, Q)` with
`β = (2^{1-p} α₁, α₁ + α₂, (1 + 2^{p-1}) α₃)`. -/
theorem hasPGrowth_scaledDensity {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : Vec n → Mat m n → ℝ} {α₁ α₂ α₃ : ℝ} (hf : HasPGrowth f p α₁ α₂ α₃)
    {ξ : Mat m n} {t : ℝ} (ht : 1 ≤ t) (hξ : matNorm ξ ≤ t) :
    HasPGrowth (scaledDensity p f ξ t) p
      (2 ^ (1 - p.toReal) * α₁) (α₁ + α₂) ((1 + 2 ^ (p.toReal - 1)) * α₃) := by
  obtain ⟨hα₁, hα₂, hα₃, hlow, hup⟩ := hf
  have hP : 1 ≤ p.toReal := ss_one_le_toReal hp hp_top
  unfold HasUpperPGrowth at hup
  refine ⟨mul_pos (Real.rpow_pos_of_pos two_pos _) hα₁, add_pos hα₁ hα₂,
    mul_pos (by positivity) hα₃, ?_, ?_⟩
  · filter_upwards [hlow] with x hx A
    exact ss_scaled_lower hP ht hξ hα₁ hα₂ (hx _)
  · unfold HasUpperPGrowth
    filter_upwards [hup] with x hx A
    exact ss_scaled_upper hP ht hξ hα₃ (hx _)

private lemma ss_integralFunctional_scaled (p : ℝ≥0∞) (f : Vec n → Mat m n → ℝ) (ξ : Mat m n)
    {t : ℝ} (ht : 0 < t) (U : Set (Vec n)) (G : Vec n → Mat m n) :
    integralFunctional (scaledDensity p f ξ t) U G =
      ENNReal.ofReal ((t ^ p.toReal)⁻¹) * integralFunctional f U (fun x => ξ + t • G x) := by
  unfold integralFunctional scaledDensity
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg ht.le p.toReal))]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- `c_j(g, 0) = t^{-p} c_j(f, ξ)`. -/
theorem cellEnergy_scaledDensity (p : ℝ≥0∞) (f : Vec n → Mat m n → ℝ) (ξ : Mat m n)
    {t : ℝ} (ht : 0 < t) (j : ℕ) :
    cellEnergy p (scaledDensity p f ξ t) j 0 =
      ENNReal.ofReal ((t ^ p.toReal)⁻¹) * cellEnergy p f j ξ := by
  have hc0 : ENNReal.ofReal ((t ^ p.toReal)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 (Real.rpow_pos_of_pos ht _))).ne'
  unfold cellEnergy
  rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  apply le_antisymm
  · refine le_iInf fun ψ => ?_
    refine (iInf_le _ (ssSmulCorrector t⁻¹ ψ)).trans_eq ?_
    rw [ss_integralFunctional_scaled p f ξ ht, mul_left_comm]
    congr 3
    funext x
    simp [ssSmulCorrector, smul_inv_smul₀ ht.ne']
  · refine le_iInf fun φ => ?_
    refine (iInf_le _ (ssSmulCorrector t φ)).trans_eq ?_
    rw [ss_integralFunctional_scaled p f ξ ht, mul_left_comm]
    congr 3
    funext x
    simp [ssSmulCorrector]

/-- `g_hom(0) = t^{-p} f_hom(ξ)`. -/
theorem homogenizedEnergy_scaledDensity (p : ℝ≥0∞) (f : Vec n → Mat m n → ℝ) (ξ : Mat m n)
    {t : ℝ} (ht : 0 < t) :
    homogenizedEnergy p (scaledDensity p f ξ t) 0 =
      ENNReal.ofReal ((t ^ p.toReal)⁻¹) * homogenizedEnergy p f ξ := by
  have hc0 : ENNReal.ofReal ((t ^ p.toReal)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 (Real.rpow_pos_of_pos ht _))).ne'
  unfold homogenizedEnergy
  rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  exact iInf_congr fun L => cellEnergy_scaledDensity p f ξ ht L.val

/-! ## 2. Finiteness of the cell values (S7.e) -/

/-- The zero corrector bounds every cell value of a density of upper `p`-growth. -/
theorem cellEnergy_le_of_hasUpperPGrowth {p : ℝ≥0∞} {f : Vec n → Mat m n → ℝ}
    (hf : IsPeriodicCaratheodoryDensity f) {C : ℝ} (hup : HasUpperPGrowth f p C)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) :
    cellEnergy p f L ξ ≤ ENNReal.ofReal (C * (1 + matNorm ξ ^ p.toReal)) := by
  rw [cellEnergy_eq p f hf L ξ]
  exact Homogenization.Variational.cellEnergy_le_of_upper_growth p _
    (HasUpperPGrowth.toVariational (hf := hf) hup) hL ξ

theorem cellEnergy_ne_top_of_hasUpperPGrowth {p : ℝ≥0∞} {f : Vec n → Mat m n → ℝ}
    (hf : IsPeriodicCaratheodoryDensity f) {C : ℝ} (hup : HasUpperPGrowth f p C)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) : cellEnergy p f L ξ ≠ ⊤ := by
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cellEnergy_le_of_hasUpperPGrowth hf hup hL ξ)

/-! ## 3. The shifted density (S7.c) -/

/-- The shifted density `(x, A) ↦ f(x, ξ + A)`. -/
def shiftedDensity (f : Vec n → Mat m n → ℝ) (ξ : Mat m n) : Vec n → Mat m n → ℝ :=
  fun x A => f x (ξ + A)

theorem isPeriodicCaratheodoryDensity_shiftedDensity {f : Vec n → Mat m n → ℝ}
    (hf : IsPeriodicCaratheodoryDensity f) (ξ : Mat m n) :
    IsPeriodicCaratheodoryDensity (shiftedDensity f ξ) := by
  obtain ⟨h0, hmeas, hcont, hper⟩ := hf
  refine ⟨?_, fun A => hmeas _, ?_, fun A x i => hper _ x i⟩
  · filter_upwards [h0] with x hx A using hx _
  · filter_upwards [hcont] with x hx
    exact hx.comp (continuous_const.add continuous_id)

theorem cellEnergy_shiftedDensity (p : ℝ≥0∞) (f : Vec n → Mat m n → ℝ) (ξ η : Mat m n)
    (j : ℕ) : cellEnergy p (shiftedDensity f ξ) j η = cellEnergy p f j (ξ + η) := by
  unfold cellEnergy integralFunctional shiftedDensity
  simp only [add_assoc]

theorem homogenizedEnergy_shiftedDensity (p : ℝ≥0∞) (f : Vec n → Mat m n → ℝ)
    (ξ η : Mat m n) :
    homogenizedEnergy p (shiftedDensity f ξ) η = homogenizedEnergy p f (ξ + η) := by
  unfold homogenizedEnergy
  exact iInf_congr fun L => cellEnergy_shiftedDensity p f ξ η L.val

/-- Densities of `𝓕(α, p, Q)` shifted by matrices of norm at most `R` belong to one class
`𝓕(α', p, Q)`. -/
theorem hasPGrowth_shiftedDensity {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : Vec n → Mat m n → ℝ} {α₁ α₂ α₃ : ℝ} (hf : HasPGrowth f p α₁ α₂ α₃)
    {ξ : Mat m n} {R : ℝ} (hR : 0 ≤ R) (hξ : matNorm ξ ≤ R) :
    HasPGrowth (shiftedDensity f ξ) p (2 ^ (1 - p.toReal) * α₁)
      (α₁ * R ^ p.toReal + α₂) (α₃ * (1 + 2 ^ (p.toReal - 1) * (1 + R ^ p.toReal))) := by
  obtain ⟨hα₁, hα₂, hα₃, hlow, hup⟩ := hf
  have hP : 1 ≤ p.toReal := ss_one_le_toReal hp hp_top
  unfold HasUpperPGrowth at hup
  refine ⟨mul_pos (Real.rpow_pos_of_pos two_pos _) hα₁,
    add_pos_of_nonneg_of_pos (mul_nonneg hα₁.le (Real.rpow_nonneg hR _)) hα₂,
    mul_pos hα₃ (by positivity), ?_, ?_⟩
  · filter_upwards [hlow] with x hx A
    exact ss_shift_lower hP hξ hα₁ (hx _)
  · unfold HasUpperPGrowth
    filter_upwards [hup] with x hx A
    exact ss_shift_upper hP hR hξ hα₃.le (hx _)

theorem hasUpperPGrowth_shiftedDensity {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : Vec n → Mat m n → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : HasUpperPGrowth f p C)
    {ξ : Mat m n} {R : ℝ} (hR : 0 ≤ R) (hξ : matNorm ξ ≤ R) :
    HasUpperPGrowth (shiftedDensity f ξ) p
      (C * (1 + 2 ^ (p.toReal - 1) * (1 + R ^ p.toReal))) := by
  have hP : 1 ≤ p.toReal := ss_one_le_toReal hp hp_top
  unfold HasUpperPGrowth at hf ⊢
  filter_upwards [hf] with x hx A
  exact ss_shift_upper hP hR hξ hC (hx _)

/-! ### Private helpers for the shifted `Γ`-convergence -/

private lemma ss_isBounded_cube : Bornology.IsBounded (supercellOpen n 1) :=
  (isOpenBox_supercellOpen n).isBounded

private lemma ss_integrable_mul_of_compactSupport {U : Set (Vec n)} {g ψ : Vec n → ℝ}
    (hg : Integrable g (volume.restrict U)) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => g x * ψ x) (volume.restrict U) := by
  obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuous hψ
  exact hg.mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall hC)

private lemma ss_hasWeakGradientOn_add {U : Set (Vec n)} {u v : Vec n → ℝ}
    {Du Dv : Vec n → Vec n}
    (hu : Integrable u (volume.restrict U)) (hv : Integrable v (volume.restrict U))
    (hDu : ∀ i, Integrable (fun x => Du x i) (volume.restrict U))
    (hDv : ∀ i, Integrable (fun x => Dv x i) (volume.restrict U))
    (h1 : HasWeakGradientOn U u Du) (h2 : HasWeakGradientOn U v Dv) :
    HasWeakGradientOn U (fun x => u x + v x) (fun x => Du x + Dv x) := by
  intro i φ hφ hφc hs
  have e1 := h1 i φ hφ hφc hs
  have e2 := h2 i φ hφ hφc hs
  have hdφ_cont : Continuous (fun x => (fderiv ℝ φ x) (basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) (basisVec i)) :=
    hφc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have i1 := ss_integrable_mul_of_compactSupport hu hdφ_cont hdφ_supp
  have i2 := ss_integrable_mul_of_compactSupport hv hdφ_cont hdφ_supp
  have i3 := ss_integrable_mul_of_compactSupport (hDu i) hφ.continuous hφc
  have i4 := ss_integrable_mul_of_compactSupport (hDv i) hφ.continuous hφc
  change ∫ x in U, (u x + v x) * (fderiv ℝ φ x) (basisVec i) =
    -∫ x in U, (Du x + Dv x) i * φ x
  simp only [Pi.add_apply, add_mul]
  rw [integral_add i1 i2, integral_add i3 i4, neg_add]
  exact congrArg₂ (· + ·) e1 e2

section ShiftPair

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Sobolev pair `x ↦ ξ x + u(x)` on the unit cube. -/
private noncomputable def ssShiftPair (ξ : Mat m n)
    (u : SobolevPair m n (supercellOpen n 1) p) : SobolevPair m n (supercellOpen n 1) p :=
  ⟨(fun x a => ∑ i, ξ a i * x i + u.val.1 x a, fun x => ξ + u.val.2 x),
    fun a => (memLp_affine_of_isBounded ss_isBounded_cube p (fun i => ξ a i)).add (u.property.1 a),
    fun a i => by
      have : IsFiniteMeasure (volume.restrict (supercellOpen n 1)) :=
        isFiniteMeasure_restrict.mpr ss_isBounded_cube.measure_lt_top.ne
      exact (memLp_const (ξ a i)).add (u.property.2.1 a i),
    fun a => by
      have : IsFiniteMeasure (volume.restrict (supercellOpen n 1)) :=
        isFiniteMeasure_restrict.mpr ss_isBounded_cube.measure_lt_top.ne
      have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
      exact ss_hasWeakGradientOn_add (u := fun x => ∑ i, ξ a i * x i)
        (v := fun x => u.val.1 x a) (Du := fun _ i => ξ a i) (Dv := fun x i => u.val.2 x a i)
        ((memLp_affine_of_isBounded ss_isBounded_cube p (fun i => ξ a i)).integrable hp1)
        ((u.property.1 a).integrable hp1)
        (fun i => (memLp_const (ξ a i)).integrable hp1)
        (fun i => (u.property.2.1 a i).integrable hp1)
        (hasWeakGradientOn_linear _ (fun i => ξ a i)) (u.property.2.2 a)⟩

private lemma ss_lpData_shiftPair (ξ : Mat m n) (u : SobolevPair m n (supercellOpen n 1) p) :
    (ssShiftPair ξ u).lpData = (affinePair p ss_isBounded_cube ξ).lpData + u.lpData := rfl

omit [Fact (1 ≤ p)] in
private lemma ss_lpData_affinePair_add (ξ η : Mat m n) :
    (affinePair p ss_isBounded_cube (ξ + η)).lpData =
      (affinePair p ss_isBounded_cube ξ).lpData + (affinePair p ss_isBounded_cube η).lpData := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => funext fun i => ?_)
  · simp only [SobolevPair.lpData, Prod.fst_add, Pi.add_apply]
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by
      simp [add_mul, Finset.sum_add_distrib])
  · simp only [SobolevPair.lpData, Prod.snd_add, Pi.add_apply]
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp)

omit [Fact (1 ≤ p)] in
private lemma ss_lpData_affinePair_smul (c : ℝ) (ξ : Mat m n) :
    (affinePair p ss_isBounded_cube (c • ξ)).lpData =
      c • (affinePair p ss_isBounded_cube ξ).lpData := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => funext fun i => ?_)
  · simp only [SobolevPair.lpData, Prod.smul_fst, Pi.smul_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by
      simp [Finset.mul_sum, mul_assoc])
  · simp only [SobolevPair.lpData, Prod.smul_snd, Pi.smul_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp)

/-- `ξ ↦ lpData (x ↦ ξ x)` as a linear map. -/
private noncomputable def ssAffineLin :
    Mat m n →ₗ[ℝ] SobolevLpData m n (supercellOpen n 1) p where
  toFun ξ := (affinePair p ss_isBounded_cube ξ).lpData
  map_add' := ss_lpData_affinePair_add
  map_smul' c ξ := by
    simp only [RingHom.id_apply]
    exact ss_lpData_affinePair_smul c ξ

private lemma ss_tendsto_toWeakSpace_iff {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {l : Filter ι} {f : ι → E} {x : E} :
    Tendsto (fun i => toWeakSpace ℝ E (f i)) l (𝓝 (toWeakSpace ℝ E x)) ↔
      ∀ ℓ : StrongDual ℝ E, Tendsto (fun i => ℓ (f i)) l (𝓝 (ℓ x)) := by
  let B := (topDualPairing ℝ E).flip
  have hind : IsInducing (fun (x : WeakBilin B) (y : StrongDual ℝ E) => B x y) := ⟨rfl⟩
  exact (hind.tendsto_nhds_iff (f := fun i => (toWeakSpace ℝ E (f i) : WeakBilin B))
    (y := (toWeakSpace ℝ E x : WeakBilin B))).trans tendsto_pi_nhds

private lemma ss_weak_shift {v : ℕ → SobolevPair m n (supercellOpen n 1) p}
    {u : SobolevPair m n (supercellOpen n 1) p}
    (hv : SobolevWeaklyConverges v u) {ξSeq : ℕ → Mat m n} {ξ : Mat m n}
    (hξ : Tendsto ξSeq atTop (𝓝 ξ)) :
    SobolevWeaklyConverges (fun k => ssShiftPair (ξSeq k) (v k)) (ssShiftPair ξ u) := by
  unfold SobolevWeaklyConverges at hv ⊢
  rw [ss_tendsto_toWeakSpace_iff] at hv ⊢
  intro ℓ
  simp only [ss_lpData_shiftPair, map_add]
  have hA : Tendsto (fun k => (affinePair p ss_isBounded_cube (ξSeq k)).lpData) atTop
      (𝓝 (affinePair p ss_isBounded_cube ξ).lpData) :=
    ((ssAffineLin (m := m) (n := n) (p := p)).continuous_of_finiteDimensional.tendsto ξ).comp hξ
  exact ((ℓ.continuous.tendsto _).comp hA).add (hv ℓ)

end ShiftPair

/-- **Shifted `Γ`-convergence.** If the functionals of `fSeq k` `Γ`-converge on the unit
cube to the functional of `f` and the matrices `ξSeq k` converge to `ξ`, then the
functionals of the shifted densities `fSeq k (x, ξSeq k + A)` `Γ`-converge to that of
`f (x, ξ + A)`. -/
theorem gammaConvergesOnUnitCube_shiftedDensity {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {fSeq : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hΓ : GammaConvergesOnUnitCube p fSeq f) {ξSeq : ℕ → Mat m n} {ξ : Mat m n}
    (hξ : ∀ a i, Tendsto (fun k => ξSeq k a i) atTop (𝓝 (ξ a i))) :
    GammaConvergesOnUnitCube p (fun k => shiftedDensity (fSeq k) (ξSeq k))
      (shiftedDensity f ξ) := by
  have hξ' : Tendsto ξSeq atTop (𝓝 ξ) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun i => hξ a i
  refine ⟨fun u v σ hσ hv => ?_, fun u => ?_⟩
  · exact hΓ.1 (ssShiftPair ξ u) (fun k => ssShiftPair (ξSeq (σ k)) (v k)) σ hσ
      (ss_weak_shift hv (hξ'.comp hσ.tendsto_atTop))
  · obtain ⟨v, hv, hle⟩ := hΓ.2 (ssShiftPair ξ u)
    have hw := ss_weak_shift hv hξ'.neg
    have hback : ssShiftPair (-ξ) (ssShiftPair ξ u) = u := by
      apply Subtype.ext
      refine Prod.ext (funext fun x => funext fun a => ?_) (funext fun x => ?_)
      · simp [ssShiftPair, Finset.sum_neg_distrib]
      · simp [ssShiftPair]
    rw [hback] at hw
    refine ⟨fun k => ssShiftPair (-ξSeq k) (v k), hw, ?_⟩
    have heq : ∀ k, integralFunctional (shiftedDensity (fSeq k) (ξSeq k)) (supercellOpen n 1)
        (ssShiftPair (-ξSeq k) (v k)).val.2 =
          integralFunctional (fSeq k) (supercellOpen n 1) (v k).val.2 := by
      intro k
      simp only [integralFunctional, shiftedDensity, ssShiftPair, add_neg_cancel_left]
    simp only [heq]
    exact hle

/-! ## 4. Continuous convergence gives uniform convergence on balls (S7.d) -/

private lemma ss_abs_entry_le (ζ : Mat m n) (a : Fin m) (i : Fin n) : |ζ a i| ≤ matNorm ζ := by
  unfold matNorm
  apply Real.abs_le_sqrt
  calc ζ a i ^ 2 ≤ ∑ j : Fin n, ζ a j ^ 2 :=
        Finset.single_le_sum (f := fun j => ζ a j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
    _ ≤ ∑ b : Fin m, ∑ j : Fin n, ζ b j ^ 2 :=
        Finset.single_le_sum (f := fun b => ∑ j : Fin n, ζ b j ^ 2)
          (fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a)

/-- If `H (σ k) (ζ_k) → H∞ ζ` for every strictly increasing `σ` and every sequence of
matrices `ζ_k → ζ`, and `H∞` is finite, then `H k → H∞` uniformly on every ball
`{|ζ| ≤ R}`. -/
theorem uniform_on_ball_of_continuous_convergence {H : ℕ → Mat m n → ℝ≥0∞}
    {Hlim : Mat m n → ℝ≥0∞} (hfin : ∀ ζ, Hlim ζ ≠ ⊤)
    (hconv : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (ζSeq : ℕ → Mat m n) (ζ : Mat m n),
      (∀ a i, Tendsto (fun k => ζSeq k a i) atTop (𝓝 (ζ a i))) →
      Tendsto (fun k => H (σ k) (ζSeq k)) atTop (𝓝 (Hlim ζ)))
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ ζ : Mat m n, matNorm ζ ≤ R →
      H k ζ ≤ Hlim ζ + ENNReal.ofReal ε ∧ Hlim ζ ≤ H k ζ + ENNReal.ofReal ε := by
  have he0 : ENNReal.ofReal (ε / 4) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h3e : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) ≤
      ENNReal.ofReal ε := by
    calc ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)
        = ENNReal.ofReal (ε / 4 + ε / 4 + ε / 4) := by
          rw [ENNReal.ofReal_add, ENNReal.ofReal_add] <;> positivity
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
  set e := ENNReal.ofReal (ε / 4) with he
  by_contra hcon
  have hfreq : ∃ᶠ k in atTop, ∃ ζ : Mat m n, matNorm ζ ≤ R ∧
      ¬(H k ζ ≤ Hlim ζ + ENNReal.ofReal ε ∧ Hlim ζ ≤ H k ζ + ENNReal.ofReal ε) := by
    rw [Filter.frequently_atTop]
    intro k₀
    by_contra h
    exact hcon ⟨k₀, fun k hk ζ hζ => not_not.1 fun hn => h ⟨k, hk, ζ, hζ, hn⟩⟩
  obtain ⟨σ, hσ, hσP⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose ζ hζR hζbad using hσP
  have hR0 : 0 ≤ R := (matNorm_nonneg _).trans (hζR 0)
  let z : ℕ → (Fin m → Fin n → ℝ) := fun j => ζ j
  have hz : ∀ j, z j ∈ Metric.closedBall (0 : Fin m → Fin n → ℝ) R := by
    intro j
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0]
    intro a
    rw [pi_norm_le_iff_of_nonneg hR0]
    intro i
    exact (Real.norm_eq_abs _).le.trans ((ss_abs_entry_le (ζ j) a i).trans (hζR j))
  obtain ⟨z₀, -, τ, hτ, hzτ⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hz
  let ζ₀ : Mat m n := z₀
  have hentry : ∀ a i, Tendsto (fun l => ζ (τ l) a i) atTop (𝓝 (ζ₀ a i)) := fun a i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hzτ a) i
  have hA := hconv (σ ∘ τ) (hσ.comp hτ) (fun l => ζ (τ l)) ζ₀ hentry
  have hpt : ∀ l, ∀ᶠ k in atTop,
      H k (ζ (τ l)) ≤ Hlim (ζ (τ l)) + e ∧ Hlim (ζ (τ l)) ≤ H k (ζ (τ l)) + e := by
    intro l
    have hc := hconv id strictMono_id (fun _ => ζ (τ l)) (ζ (τ l))
      (fun a i => tendsto_const_nhds)
    filter_upwards [hc.eventually_mem (ENNReal.Icc_mem_nhds (hfin (ζ (τ l))) he0)] with k hk
    exact ⟨hk.2, tsub_le_iff_right.1 hk.1⟩
  obtain ⟨κ, hκ, hκP⟩ := Filter.extraction_forall_of_eventually hpt
  have hB := hconv κ hκ (fun l => ζ (τ l)) ζ₀ hentry
  obtain ⟨l, hAl, hBl⟩ := ((hA.eventually_mem (ENNReal.Icc_mem_nhds (hfin ζ₀) he0)).and
    (hB.eventually_mem (ENNReal.Icc_mem_nhds (hfin ζ₀) he0))).exists
  have hAl1 : Hlim ζ₀ ≤ H (σ (τ l)) (ζ (τ l)) + e := tsub_le_iff_right.1 hAl.1
  have hAl2 : H (σ (τ l)) (ζ (τ l)) ≤ Hlim ζ₀ + e := hAl.2
  have hBl1 : Hlim ζ₀ ≤ H (κ l) (ζ (τ l)) + e := tsub_le_iff_right.1 hBl.1
  have hBl2 : H (κ l) (ζ (τ l)) ≤ Hlim ζ₀ + e := hBl.2
  obtain ⟨hκ1, hκ2⟩ := hκP l
  apply hζbad (τ l)
  constructor
  · calc H (σ (τ l)) (ζ (τ l)) ≤ Hlim ζ₀ + e := hAl2
      _ ≤ (H (κ l) (ζ (τ l)) + e) + e := by gcongr
      _ ≤ ((Hlim (ζ (τ l)) + e) + e) + e := by gcongr
      _ = Hlim (ζ (τ l)) + (e + e + e) := by ring
      _ ≤ Hlim (ζ (τ l)) + ENNReal.ofReal ε := by gcongr
  · calc Hlim (ζ (τ l)) ≤ H (κ l) (ζ (τ l)) + e := hκ2
      _ ≤ (Hlim ζ₀ + e) + e := by gcongr
      _ ≤ ((H (σ (τ l)) (ζ (τ l)) + e) + e) + e := by gcongr
      _ = H (σ (τ l)) (ζ (τ l)) + (e + e + e) := by ring
      _ ≤ H (σ (τ l)) (ζ (τ l)) + ENNReal.ofReal ε := by gcongr

end GClosure.Registry
