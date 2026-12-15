module

public import GClosure.Example.WellsDistance
public import GClosure.Example.Density
public import GClosure.Foundations.LipschitzWeakGradient

@[expose] public section

/-!
# Section 8: the piecewise affine maps `v_w` and the upper bound (Lemma 8.2)

For a unit complex number `w`, `vMapC w` is the continuous piecewise affine map with vertex
values `v_w(k,h) = w^(k+h)` on the triangulation of the plane by the triangles
`triangle k h 0 = (k,h) + T_+` and `triangle k h 1 = (k,h) + T_-`:
`vMapC w x = w^(k+h) * (1 + (a+b)(w²-1)/2 - |a-b|(w-1)²/2)`, `k = ⌊x 0⌋`, `h = ⌊x 1⌋`,
`a = fract (x 0)`, `b = fract (x 1)`. Since `(w²-1) ∓ (w-1)² = 2w(w-1)` or `2(w-1)`:

* for `b ≤ a` (closure of `T_+`): `1 + a (w-1) + b w (w-1)`;
* for `a ≤ b` (closure of `T_-`): `1 + a w (w-1) + b (w-1)`.

`vMap w = vecC ∘ vMapC w`, and `vGrad w x = rotC (w^(⌊x 0⌋+⌊x 1⌋)) * protoP w (twoPhaseChi x)`.
For `w = zApprox L` (a root of unity of order `L` close to `zC`) the pair `(vMap w, vGrad w)` is
an `L`-periodic competitor at slope `0` whose energy density is `≤ C |w - zC|²` at every point.

## Proof routes

* **Shift.** `⌊x + 1⌋ = ⌊x⌋ + 1`, `fract (x + 1) = fract x`, and `w ≠ 0`.
* **Lipschitz.** With `q(a,b) = 1 + max a b * (w-1) + min a b * w (w-1)` one has
  `vMapC w x = w^(k+h) * q(a,b)`, and `q(1,b) = w q(0,b)`, `q(a,1) = w q(a,0)` for
  `a, b ∈ [0,1]`. Hence for fixed `x 1` the function `t ↦ vMapC w (t, x 1)` equals
  `w^(k+h) q(t - k, b)` on the CLOSED interval `[k, k+1]`, where it is Lipschitz with a
  constant depending only on `w`; a function on `ℝ` that is `K`-Lipschitz on every
  `[k, k+1]`, `k ∈ ℤ`, is `K`-Lipschitz (split `[s,t]` at the integers in between, or
  induct). The same in the other variable. Then
  `|v(x) - v(y)| ≤ |v(x 0, x 1) - v(y 0, x 1)| + |v(y 0, x 1) - v(y 0, y 1)|`.
  (`Vec 2` carries the sup metric: `dist x y = max |x 0 - y 0| |x 1 - y 1|`.)
* **Gradient.** On the open set `triangle k h s` the map is affine with matrix
  `rotC (w^(k+h)) * protoP w s`, so `lineDeriv_basisVec_eq_of_eqOn_affine` identifies the
  line derivatives there; almost every point lies in some open triangle (the complement is
  contained in the countable union of the lines `x 0 ∈ ℤ`, `x 1 ∈ ℤ`, `x 0 - x 1 ∈ ℤ`, each of
  measure zero); conclude with `hasWeakGradientOn_univ_of_lipschitz` and
  `HasWeakGradientOn.congr_ae`.
* **Corrector.** Periodicity from `w ^ L = 1`; `vMap w` is continuous and `vGrad w` is
  measurable and bounded, so both are in `L⁴` of every bounded box.
* **Energy.** `twoPhaseDensity x (vGrad w x) = twoPhaseW s (R * protoP w s)` with
  `s = twoPhaseChi x` and `R` a rotation: `exists_twoPhaseW_protoP_le` in
  `WellsDistance.lean` (use that statement as it is). Then
  `|zApprox L - zC|² ≤ 4π² twoPhaseRate L` (`norm_zApprox_sub_zC_sq_le`) and
  `twoPhaseRate L ≤ 1/(4L²)` (`twoPhaseRate_le`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

/-! ## 1. The map `v_w` (V1) -/

private lemma ne_zero_of_norm_eq_one' {w : ℂ} (hw : ‖w‖ = 1) : w ≠ 0 := by
  rintro rfl; simp at hw

private lemma add_single_natCast_apply (x : Vec 2) (i : Fin 2) (n : ℕ) :
    ⌊(x + Pi.single i (n : ℝ) : Vec 2) 0⌋ + ⌊(x + Pi.single i (n : ℝ) : Vec 2) 1⌋ = ⌊x 0⌋ + ⌊x 1⌋ + n ∧
    Int.fract ((x + Pi.single i (n : ℝ) : Vec 2) 0) = Int.fract (x 0) ∧
    Int.fract ((x + Pi.single i (n : ℝ) : Vec 2) 1) = Int.fract (x 1) := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [Int.floor_add_natCast, Int.fract_add_natCast] <;> ring

private lemma vMapC_add_single_natCast {w : ℂ} (hw0 : w ≠ 0) (x : Vec 2) (i : Fin 2) (n : ℕ) :
    vMapC w (x + Pi.single i (n : ℝ)) = w ^ n * vMapC w x := by
  obtain ⟨h1, h2, h3⟩ := add_single_natCast_apply x i n
  unfold vMapC
  rw [h1, h2, h3, zpow_add₀ hw0, zpow_natCast]
  ring

/-- The rotation law (8.3): `v_w (x + e_i) = w v_w (x)`. -/
theorem vMapC_add_single {w : ℂ} (hw : ‖w‖ = 1) (x : Vec 2) (i : Fin 2) :
    vMapC w (x + Pi.single i 1) = w * vMapC w x := by
  have := vMapC_add_single_natCast (ne_zero_of_norm_eq_one' hw) x i 1
  simpa using this

/-- On the open triangle `(k,h) + T_s` the map `v_w` is the affine interpolation (8.1). -/
theorem vMapC_eq_of_mem_triangle (w : ℂ) {k h : ℤ} {s : Fin 2} {x : Vec 2}
    (hx : x ∈ triangle k h s) :
    vMapC w x = w ^ (k + h) *
      (1 + ((x 0 - k : ℝ) : ℂ) * (if s = 0 then w - 1 else w * (w - 1))
         + ((x 1 - h : ℝ) : ℂ) * (if s = 0 then w * (w - 1) else w - 1)) := by
  obtain ⟨hk, hh⟩ := floor_eq_of_mem_triangle hx
  have f0 : Int.fract (x 0) = x 0 - k := by rw [← Int.self_sub_floor, hk]
  have f1 : Int.fract (x 1) = x 1 - h := by rw [← Int.self_sub_floor, hh]
  unfold vMapC
  rw [hk, hh, f0, f1]
  unfold triangle at hx
  split_ifs at hx with hs
  · obtain ⟨c1, c2, c3⟩ := hx
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x 0 - k - (x 1 - h)), ite_eq_left hs, ite_eq_left hs]
    push_cast; ring
  · obtain ⟨c1, c2, c3⟩ := hx
    rw [abs_of_nonpos (by linarith : x 0 - k - (x 1 - h) ≤ 0), ite_eq_right hs, ite_eq_right hs]
    push_cast; ring

/-- On `(k,h) + T_s` the map `v_w` is affine with matrix `R_{w^(k+h)} P_s(w)`. -/
theorem vMap_eq_of_mem_triangle (w : ℂ) {k h : ℤ} {s : Fin 2} {x : Vec 2}
    (hx : x ∈ triangle k h s) :
    vMap w x = vecC (w ^ (k + h)) +
      matVecMul (rotC (w ^ (k + h)) * protoP w s) (x - ![(k : ℝ), (h : ℝ)]) := by
  unfold vMap
  rw [vMapC_eq_of_mem_triangle w hx]
  clear hx
  generalize w ^ (k + h) = u
  funext i
  fin_cases s <;> fin_cases i <;>
    simp [vecC, matVecMul, rotC, protoP, Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem vGrad_eq_of_mem_triangle (w : ℂ) {k h : ℤ} {s : Fin 2} {x : Vec 2}
    (hx : x ∈ triangle k h s) :
    vGrad w x = rotC (w ^ (k + h)) * protoP w s := by
  obtain ⟨hk, hh⟩ := floor_eq_of_mem_triangle hx
  unfold vGrad
  rw [hk, hh, twoPhaseChi_eq_of_mem_triangle hx]

/-- Almost every point of the plane lies in an open triangle of the triangulation. -/
theorem ae_exists_mem_triangle :
    ∀ᵐ x : Vec 2 ∂volume, ∃ (k h : ℤ) (s : Fin 2), x ∈ triangle k h s := by
  have hA : ∀ c : ℝ, volume {x : Vec 2 | x 0 = c} = 0 := by
    intro c
    rw [volume_pi]; exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 0 c
  have hB : ∀ c : ℝ, volume {x : Vec 2 | x 1 = c} = 0 := by
    intro c
    rw [volume_pi]; exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 1 c
  have hC : ∀ c : ℝ, volume {x : Vec 2 | x 0 - x 1 = c} = 0 := by
    intro c
    let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
    let S : AffineSubspace ℝ (Fin 2 → ℝ) := AffineSubspace.mk' (![c, 0]) (LinearMap.ker f)
    have hsub : {x : Vec 2 | x 0 - x 1 = c} ⊆ (S : Set (Fin 2 → ℝ)) := by
      intro x hx
      have hx' : x 0 - x 1 = c := hx
      show x ∈ S
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
      simp [f, Matrix.vecHead, Matrix.vecTail]
      linarith
    have hne : S ≠ ⊤ := by
      intro htop
      have hmem : (![c + 1, 0] : Fin 2 → ℝ) ∈ S := by rw [htop]; exact AffineSubspace.mem_top _ _ _
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker] at hmem
      simp [f] at hmem
    exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume S hne)
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null fun n : ℤ =>
    measure_union_null (measure_union_null (hA n) (hB n)) (hC n))
  intro x hx
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
  by_contra hcon
  push Not at hcon
  have ha0 : 0 < x 0 - ⌊x 0⌋ := by
    rcases (sub_nonneg.2 (Int.floor_le (x 0))).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (by linarith : x 0 = ⌊x 0⌋) (hcon ⌊x 0⌋).1.1
  have hb0 : 0 < x 1 - ⌊x 1⌋ := by
    rcases (sub_nonneg.2 (Int.floor_le (x 1))).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (by linarith : x 1 = ⌊x 1⌋) (hcon ⌊x 1⌋).1.2
  have ha1 : x 0 - ⌊x 0⌋ < 1 := by linarith [Int.lt_floor_add_one (x 0)]
  have hb1 : x 1 - ⌊x 1⌋ < 1 := by linarith [Int.lt_floor_add_one (x 1)]
  have hab : x 0 - ⌊x 0⌋ ≠ x 1 - ⌊x 1⌋ := by
    intro he; apply (hcon (⌊x 0⌋ - ⌊x 1⌋)).2; push_cast; linarith
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact hx ⟨⌊x 0⌋, ⌊x 1⌋, 1, by
      rw [triangle, ite_eq_right (by decide)]; exact ⟨ha0, hlt, hb1⟩⟩
  · exact hx ⟨⌊x 0⌋, ⌊x 1⌋, 0, by
      rw [triangle, ite_eq_left rfl]; exact ⟨hb0, hlt, ha1⟩⟩

/-- A function `ℝ → ℂ` that is `K`-Lipschitz on every `[k, k+1]` is `K`-Lipschitz. -/
private lemma norm_sub_le_of_Icc {g : ℝ → ℂ} {K : ℝ}
    (hg : ∀ k : ℤ, ∀ s t : ℝ, (k : ℝ) ≤ s → s ≤ k + 1 → (k : ℝ) ≤ t → t ≤ k + 1 →
      ‖g t - g s‖ ≤ K * |t - s|) (s t : ℝ) : ‖g t - g s‖ ≤ K * |t - s| := by
  have base : ∀ s t : ℝ, s ≤ t → t ≤ ⌊s⌋ + 1 → ‖g t - g s‖ ≤ K * (t - s) := by
    intro s t hst ht
    have := hg ⌊s⌋ s t (Int.floor_le s) (Int.lt_floor_add_one s).le
      ((Int.floor_le s).trans hst) ht
    rwa [abs_of_nonneg (sub_nonneg.2 hst)] at this
  have main : ∀ n : ℕ, ∀ s t : ℝ, s ≤ t → t ≤ ⌊s⌋ + 1 + n → ‖g t - g s‖ ≤ K * (t - s) := by
    intro n
    induction n with
    | zero => intro s t hst ht; exact base s t hst (by simpa using ht)
    | succ n ih =>
      intro s t hst ht
      by_cases h1 : t ≤ ⌊s⌋ + 1
      · exact base s t hst h1
      · push Not at h1
        have hm : ⌊((⌊s⌋ : ℝ) + 1)⌋ = ⌊s⌋ + 1 := by rw [Int.floor_add_one, Int.floor_intCast]
        have e1 := base s ((⌊s⌋ : ℝ) + 1) (Int.lt_floor_add_one s).le le_rfl
        have e2 := ih ((⌊s⌋ : ℝ) + 1) t h1.le (by rw [hm]; push_cast at ht ⊢; linarith)
        calc ‖g t - g s‖ = ‖(g t - g ((⌊s⌋ : ℝ) + 1)) + (g ((⌊s⌋ : ℝ) + 1) - g s)‖ := by
              congr 1; ring
          _ ≤ ‖g t - g ((⌊s⌋ : ℝ) + 1)‖ + ‖g ((⌊s⌋ : ℝ) + 1) - g s‖ := norm_add_le _ _
          _ ≤ K * (t - ((⌊s⌋ : ℝ) + 1)) + K * ((⌊s⌋ : ℝ) + 1 - s) := add_le_add e2 e1
          _ = K * (t - s) := by ring
  have key : ∀ s t : ℝ, s ≤ t → ‖g t - g s‖ ≤ K * |t - s| := by
    intro s t hst
    rw [abs_of_nonneg (sub_nonneg.2 hst)]
    refine main ⌈t - s⌉₊ s t hst ?_
    have h1 := Nat.le_ceil (t - s)
    have h2 := Int.lt_floor_add_one s
    linarith
  rcases le_total s t with hst | hst
  · exact key s t hst
  · rw [norm_sub_rev, abs_sub_comm]; exact key t s hst

private lemma norm_Q_sub_le {w : ℂ} (hw : ‖w‖ = 1) (a a' b : ℝ) :
    ‖(1 + ((a + b : ℝ) : ℂ) * (w ^ 2 - 1) / 2 - ((|a - b| : ℝ) : ℂ) * (w - 1) ^ 2 / 2) -
      (1 + ((a' + b : ℝ) : ℂ) * (w ^ 2 - 1) / 2 - ((|a' - b| : ℝ) : ℂ) * (w - 1) ^ 2 / 2)‖ ≤
      3 * |a - a'| := by
  have e : (1 + ((a + b : ℝ) : ℂ) * (w ^ 2 - 1) / 2 - ((|a - b| : ℝ) : ℂ) * (w - 1) ^ 2 / 2) -
      (1 + ((a' + b : ℝ) : ℂ) * (w ^ 2 - 1) / 2 - ((|a' - b| : ℝ) : ℂ) * (w - 1) ^ 2 / 2) =
      ((a - a' : ℝ) : ℂ) * ((w ^ 2 - 1) / 2) -
        ((|a - b| - |a' - b| : ℝ) : ℂ) * ((w - 1) ^ 2 / 2) := by
    push_cast; ring
  have h2C : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h1 : ‖(w ^ 2 - 1) / 2‖ ≤ 1 := by
    rw [norm_div, h2C]
    have : ‖w ^ 2 - 1‖ ≤ 2 := by
      calc ‖w ^ 2 - 1‖ ≤ ‖w ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hw]; norm_num
    linarith
  have h2 : ‖(w - 1) ^ 2 / 2‖ ≤ 2 := by
    rw [norm_div, norm_pow, h2C]
    have : ‖w - 1‖ ≤ 2 := by
      calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hw]; norm_num
    nlinarith [norm_nonneg (w - 1)]
  have h3 : |(|a - b| - |a' - b|)| ≤ |a - a'| := by
    have := abs_abs_sub_abs_le_abs_sub (a - b) (a' - b)
    rwa [show a - b - (a' - b) = a - a' by ring] at this
  rw [e]
  calc _ ≤ ‖((a - a' : ℝ) : ℂ) * ((w ^ 2 - 1) / 2)‖ +
        ‖((|a - b| - |a' - b| : ℝ) : ℂ) * ((w - 1) ^ 2 / 2)‖ := norm_sub_le _ _
    _ = |a - a'| * ‖(w ^ 2 - 1) / 2‖ + |(|a - b| - |a' - b|)| * ‖(w - 1) ^ 2 / 2‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ |a - a'| * 1 + |a - a'| * 2 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        · exact mul_le_mul h3 h2 (norm_nonneg _) (abs_nonneg _)
    _ = 3 * |a - a'| := by ring

private lemma vMapC_Icc_eq {w : ℂ} (hw0 : w ≠ 0) (k : ℤ) (t r : ℝ) (h0 : (k : ℝ) ≤ t)
    (h1 : t ≤ k + 1) :
    vMapC w ![t, r] = w ^ (k + ⌊r⌋) *
      (1 + ((t - k + Int.fract r : ℝ) : ℂ) * (w ^ 2 - 1) / 2
        - ((|t - k - Int.fract r| : ℝ) : ℂ) * (w - 1) ^ 2 / 2) := by
  show w ^ (⌊t⌋ + ⌊r⌋) * (1 + ((Int.fract t + Int.fract r : ℝ) : ℂ) * (w ^ 2 - 1) / 2
      - ((|Int.fract t - Int.fract r| : ℝ) : ℂ) * (w - 1) ^ 2 / 2) = _
  rcases h1.lt_or_eq with h1 | h1
  · have hf : ⌊t⌋ = k := Int.floor_eq_iff.2 ⟨h0, h1⟩
    rw [← Int.self_sub_floor t, hf]
  · subst h1
    have hf : ⌊(k : ℝ) + 1⌋ = k + 1 := by rw [Int.floor_add_one, Int.floor_intCast]
    have hfr : Int.fract ((k : ℝ) + 1) = 0 := by rw [Int.fract_add_one, Int.fract_intCast]
    have hb0 := Int.fract_nonneg r
    have hb1 := Int.fract_lt_one r
    rw [hf, hfr, abs_of_nonpos (by linarith : (0 : ℝ) - Int.fract r ≤ 0),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1 - k - Int.fract r)]
    simp only [zpow_add₀ hw0, zpow_one]
    push_cast; ring

private lemma norm_vMapC_sub_fst {w : ℂ} (hw : ‖w‖ = 1) (r t t' : ℝ) :
    ‖vMapC w ![t', r] - vMapC w ![t, r]‖ ≤ 3 * |t' - t| := by
  have hw0 := ne_zero_of_norm_eq_one' hw
  have key : ∀ k : ℤ, ∀ s u : ℝ, (k : ℝ) ≤ s → s ≤ k + 1 → (k : ℝ) ≤ u → u ≤ k + 1 →
      ‖vMapC w ![u, r] - vMapC w ![s, r]‖ ≤ 3 * |u - s| := by
    intro k s u hs0 hs1 hu0 hu1
    rw [vMapC_Icc_eq hw0 k u r hu0 hu1, vMapC_Icc_eq hw0 k s r hs0 hs1, ← mul_sub, norm_mul,
      norm_zpow, hw, one_zpow, one_mul]
    have := norm_Q_sub_le hw (u - k) (s - k) (Int.fract r)
    rwa [show u - k - (s - k) = u - s by ring] at this
  exact norm_sub_le_of_Icc (g := fun t => vMapC w ![t, r]) key t t'

private lemma vMapC_swap (w : ℂ) (t r : ℝ) : vMapC w ![t, r] = vMapC w ![r, t] := by
  show w ^ (⌊t⌋ + ⌊r⌋) * (1 + ((Int.fract t + Int.fract r : ℝ) : ℂ) * (w ^ 2 - 1) / 2
      - ((|Int.fract t - Int.fract r| : ℝ) : ℂ) * (w - 1) ^ 2 / 2) =
    w ^ (⌊r⌋ + ⌊t⌋) * (1 + ((Int.fract r + Int.fract t : ℝ) : ℂ) * (w ^ 2 - 1) / 2
      - ((|Int.fract r - Int.fract t| : ℝ) : ℂ) * (w - 1) ^ 2 / 2)
  rw [add_comm ⌊t⌋, add_comm (Int.fract t), abs_sub_comm]

private lemma vec2_eq (x : Vec 2) : x = ![x 0, x 1] := by
  funext i; fin_cases i <;> rfl

private lemma norm_vMapC_sub_le {w : ℂ} (hw : ‖w‖ = 1) (x y : Vec 2) :
    ‖vMapC w x - vMapC w y‖ ≤ 6 * dist x y := by
  have h0 : |x 0 - y 0| ≤ dist x y := by
    have := dist_le_pi_dist x y 0; rwa [Real.dist_eq] at this
  have h1 : |x 1 - y 1| ≤ dist x y := by
    have := dist_le_pi_dist x y 1; rwa [Real.dist_eq] at this
  have e1 := norm_vMapC_sub_fst hw (x 1) (y 0) (x 0)
  have e2 := norm_vMapC_sub_fst hw (y 0) (y 1) (x 1)
  rw [vMapC_swap w (x 1) (y 0), vMapC_swap w (y 1) (y 0)] at e2
  rw [congrArg (vMapC w) (vec2_eq x), congrArg (vMapC w) (vec2_eq y)]
  calc _ ≤ ‖vMapC w ![x 0, x 1] - vMapC w ![y 0, x 1]‖ +
        ‖vMapC w ![y 0, x 1] - vMapC w ![y 0, y 1]‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 3 * |x 0 - y 0| + 3 * |x 1 - y 1| := add_le_add e1 e2
    _ ≤ 6 * dist x y := by linarith

/-- `v_w` is Lipschitz. -/
theorem exists_lipschitzWith_vMap {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ K : ℝ≥0, ∀ a : Fin 2, LipschitzWith K (fun x => vMap w x a) := by
  refine ⟨6, fun a => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq]
  have hle : |vMap w x a - vMap w y a| ≤ ‖vMapC w x - vMapC w y‖ := by
    fin_cases a
    · show |(vMapC w x).re - (vMapC w y).re| ≤ _
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    · show |(vMapC w x).im - (vMapC w y).im| ≤ _
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  push_cast
  exact hle.trans (norm_vMapC_sub_le hw x y)

/-! ## 2. The competitor (V2) -/

/-- `vGrad w` is the weak gradient of `v_w` on the plane. -/
theorem hasWeakGradientOn_vMap {w : ℂ} (hw : ‖w‖ = 1) (a : Fin 2) :
    HasWeakGradientOn Set.univ (fun x => vMap w x a) (fun x i => vGrad w x a i) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_vMap hw
  refine (hasWeakGradientOn_univ_of_lipschitz (hK a)).congr_ae ?_
  rw [Measure.restrict_univ]
  filter_upwards [ae_exists_mem_triangle] with x hx
  obtain ⟨k, h, s, hxt⟩ := hx
  funext i
  rw [vGrad_eq_of_mem_triangle w hxt]
  refine lineDeriv_basisVec_eq_of_eqOn_affine (isOpen_triangle k h s)
    (c := vecC (w ^ (k + h)) a -
      ∑ j, (rotC (w ^ (k + h)) * protoP w s) a j * ![(k : ℝ), (h : ℝ)] j)
    (a := (rotC (w ^ (k + h)) * protoP w s) a) ?_ hxt i
  intro y hy
  show vMap w y a = _
  rw [vMap_eq_of_mem_triangle w hy]
  simp only [Pi.add_apply, matVecMul, Pi.sub_apply, Fin.sum_univ_two, mul_sub]
  ring

private lemma abs_entry_le_matNorm (A : Mat 2 2) (a i : Fin 2) : |A a i| ≤ matNorm A := by
  rw [← Real.sqrt_sq_eq_abs]
  unfold matNorm
  apply Real.sqrt_le_sqrt
  calc A a i ^ 2 ≤ ∑ j, A a j ^ 2 :=
        Finset.single_le_sum (f := fun j => A a j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
    _ ≤ ∑ b, ∑ j, A b j ^ 2 :=
        Finset.single_le_sum (f := fun b => ∑ j, A b j ^ 2)
          (fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a)

/-- If `w ^ L = 1` then `(v_w, ∇v_w)` is an element of `W^{1,4}_per(LQ; ℝ²)`. -/
theorem isPeriodicSobolevCorrector_vMap {w : ℂ} (hw : ‖w‖ = 1) {L : ℕ} (hwL : w ^ L = 1) :
    IsPeriodicSobolevCorrector 4 L (vMap w) (vGrad w) := by
  have hw0 := ne_zero_of_norm_eq_one' hw
  obtain ⟨K, hK⟩ := exists_lipschitzWith_vMap hw
  have hbox : ∀ R > (0 : ℝ), volume {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R} ≠ ⊤ := by
    intro R hR
    refine ne_top_of_le_ne_top
      (measure_closedBall_lt_top (μ := volume) (x := (0 : Vec 2)) (r := R)).ne (measure_mono ?_)
    intro x hx
    rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
    intro i
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    exact abs_le.2 ⟨(hx i).1.le, (hx i).2.le⟩
  have hmeas : ∀ R : ℝ, MeasurableSet {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R} := by
    intro R
    have : {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R} = Set.pi Set.univ (fun _ => Set.Ioo (-R) R) := by
      ext x; simp
    rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  refine ⟨?_, ?_, ?_, ?_, hasWeakGradientOn_vMap hw⟩
  · intro x i
    unfold vMap; rw [vMapC_add_single_natCast hw0, hwL, one_mul]
  · intro x i
    obtain ⟨h1, h2, h3⟩ := add_single_natCast_apply x i L
    have hchi : twoPhaseChi (x + Pi.single i (L : ℝ)) = twoPhaseChi x := by
      unfold twoPhaseChi; rw [h2, h3]
    unfold vGrad; rw [h1, hchi, zpow_add₀ hw0, zpow_natCast, hwL, mul_one]
  · intro R hR a
    have := isFiniteMeasure_restrict.2 (hbox R hR)
    refine MemLp.of_bound (hK a).continuous.aestronglyMeasurable (|vMap w 0 a| + K * R) ?_
    refine ae_restrict_of_forall_mem (hmeas R) fun x hx => ?_
    have h1 := (hK a).dist_le_mul x 0
    have h2 : dist x 0 ≤ R := (dist_pi_le_iff hR.le).2 fun i => by
      rw [Pi.zero_apply, Real.dist_eq, sub_zero]; exact abs_le.2 ⟨(hx i).1.le, (hx i).2.le⟩
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs]
    have h3 := abs_sub_abs_le_abs_sub (vMap w x a) (vMap w 0 a)
    have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
    linarith [mul_le_mul_of_nonneg_left h2 hK0]
  · intro R hR a i
    have := isFiniteMeasure_restrict.2 (hbox R hR)
    have hm : Measurable (fun x : Vec 2 => vGrad w x a i) := by
      have hn : Measurable (fun x : Vec 2 => (⌊x 0⌋, ⌊x 1⌋, twoPhaseChi x)) :=
        (Int.measurable_floor.comp (measurable_pi_apply 0)).prodMk
          ((Int.measurable_floor.comp (measurable_pi_apply 1)).prodMk measurable_twoPhaseChi)
      have hf : Measurable
          (fun p : ℤ × ℤ × Fin 2 => (rotC (w ^ (p.1 + p.2.1)) * protoP w p.2.2) a i) :=
        measurable_of_countable _
      have := hf.comp hn
      unfold vGrad
      simpa only [Function.comp_def] using this
    have hP : ∀ s : Fin 2, matNorm (protoP w s) ≤ matNorm (protoP w 0) + matNorm (protoP w 1) := by
      intro s
      fin_cases s
      · show matNorm (protoP w 0) ≤ _
        linarith [matNorm_nonneg (protoP w 1)]
      · show matNorm (protoP w 1) ≤ _
        linarith [matNorm_nonneg (protoP w 0)]
    have hbd : ∀ x, ‖vGrad w x a i‖ ≤ matNorm (protoP w 0) + matNorm (protoP w 1) := by
      intro x
      rw [Real.norm_eq_abs]
      refine (abs_entry_le_matNorm (vGrad w x) a i).trans ?_
      unfold vGrad
      have hn : ‖w ^ (⌊x 0⌋ + ⌊x 1⌋)‖ = 1 := by rw [norm_zpow, hw, one_zpow]
      rw [matNorm_rotC_mul hn]
      exact hP _
    exact MemLp.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbd)

/-! ## 3. The upper bound (L8.2) -/

/-- The energy density of `v_w` is `≤ C |w - z|²` at every point, for every unit `w`. -/
theorem exists_twoPhaseDensity_vGrad_le :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, ‖w‖ = 1 → ∀ x : Vec 2,
      twoPhaseDensity x (vGrad w x) ≤ C * ‖w - zC‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_twoPhaseW_protoP_le
  refine ⟨C, hC, fun w hw x => ?_⟩
  rw [twoPhaseDensity_apply]
  unfold vGrad
  have hn : ‖w ^ (⌊x 0⌋ + ⌊x 1⌋)‖ = 1 := by rw [norm_zpow, hw, one_zpow]
  exact h w hw _ _ (isSO2_rotC hn)

/-- **Lemma 8.2, equation (8.6)**: `c_L(f, 0) ≤ C dist(√2 L, ℤ)² / L²` for all `L ≥ 1`. -/
theorem exists_cellEnergy_zero_le :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      cellEnergy 4 twoPhaseDensity L 0 ≤ ENNReal.ofReal (C * twoPhaseRate L) := by
  obtain ⟨C, hC, h⟩ := exists_twoPhaseDensity_vGrad_le
  refine ⟨C * (4 * Real.pi ^ 2), by positivity, fun L hL => ?_⟩
  have hw : ‖zApprox L‖ = 1 := zApprox_norm L
  let φ : PeriodicSobolevCorrector 2 2 4 L :=
    ⟨(vMap (zApprox L), vGrad (zApprox L)), isPeriodicSobolevCorrector_vMap hw (zApprox_pow hL)⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hbound : ∀ x, twoPhaseDensity x ((0 : Mat 2 2) + vGrad (zApprox L) x) ≤
      C * (4 * Real.pi ^ 2) * twoPhaseRate L := by
    intro x
    rw [zero_add]
    calc _ ≤ C * ‖zApprox L - zC‖ ^ 2 := h _ hw x
      _ ≤ C * (4 * Real.pi ^ 2 * twoPhaseRate L) :=
          mul_le_mul_of_nonneg_left (norm_zApprox_sub_zC_sq_le hL) hC.le
      _ = _ := by ring
  have hvol : volume (supercellOpen 2 (L : ℝ)) = ENNReal.ofReal ((L : ℝ) ^ 2) := by
    rw [volume_supercellOpen 2 hLpos.le, ENNReal.ofReal_pow hLpos.le]
  have h0 : ENNReal.ofReal ((L : ℝ) ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (iInf_le _ φ).trans ?_
  unfold integralFunctional
  calc _ ≤ (ENNReal.ofReal ((L : ℝ) ^ 2))⁻¹ * ∫⁻ x in supercellOpen 2 (L : ℝ),
        ENNReal.ofReal (C * (4 * Real.pi ^ 2) * twoPhaseRate L) := by
        gcongr with x
        first
          | exact ENNReal.ofReal_le_ofReal (hbound x)
          | exact hbound x
    _ = ENNReal.ofReal (C * (4 * Real.pi ^ 2) * twoPhaseRate L) := by
        rw [setLIntegral_const, hvol, mul_comm (ENNReal.ofReal (C * _ * _)), ← mul_assoc,
          ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]

/-- **Lemma 8.2**: `f_hom(0) = 0`. -/
theorem homogenizedEnergy_twoPhaseDensity_zero :
    homogenizedEnergy 4 twoPhaseDensity 0 = 0 := by
  obtain ⟨C, hC, h⟩ := exists_cellEnergy_zero_le
  unfold homogenizedEnergy
  refine le_antisymm ?_ zero_le
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (C / n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C)
    rwa [ENNReal.ofReal_zero] at this
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (iInf_le _ (⟨n, hn⟩ : {L : ℕ // 1 ≤ L})).trans
    ((h n hn).trans (ENNReal.ofReal_le_ofReal ?_))
  have hr := twoPhaseRate_le hn
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc C * twoPhaseRate n ≤ C * (1 / (4 * (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hr hC.le
    _ = C / (4 * (n : ℝ) ^ 2) := by ring
    _ ≤ C / n := by
        apply div_le_div_of_nonneg_left hC.le (by positivity)
        nlinarith

end GClosure.Example
