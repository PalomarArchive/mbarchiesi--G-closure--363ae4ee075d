module

public import GClosure.Example.ChainDefs
public import GClosure.Example.Arithmetic
public import GClosure.Example.Wells
public import GClosure.Foundations.LipschitzWeakGradient
public import GClosure.Foundations.AffinePullback
public import GClosure.Analysis.Compactness.EllipticPdes.Analysis.PoincareInequality
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Section 8: the edge estimate (8.8) of Lemma 8.3

Standing objects (`ChainDefs.lean`): `IsPeriodicGradientField L u G` (each row of `G` is the
weak gradient on the whole plane of the corresponding component of `u`, and `u`, `G` are
square integrable on every bounded box) and
`TriangleClose G k h s ρ ε` (`‖ρ‖ = 1` and `∫_{(k,h)+T_s} |G - R_{ρ z^(k+h)} P_s|² ≤ ε`).

## Statement

If `ρ` is admissible on a triangle `T` and `σ` on a neighbour `S` across a diagonal or a
vertical edge, then `|ρ - σ|² ≤ C (ε + η)`, with `C` independent of the triangles, of `G` and
of `L`. Periodicity of `G` is not used.

## Proof route (differs from the paper: no trace inequality, no vector `b_T`)

Fix a row `a` and write `g = (G a 0, G a 1)`. The curl-free identity
(`HasWeakGradientOn.setIntegral_mul_fderiv_comm`, with `U = univ`, `i = 0`, `j = 1`) says
`∫ g₀ ∂₁φ = ∫ g₁ ∂₀φ` for every smooth compactly supported `φ`.

Let `M` be the matrix field equal to `M_T` on `T` and to `M_S` on `S`, and `m` its row `a`.
Take `φ` smooth, nonnegative, supported in a small square (half-side `r < 1/4`) centred at
the midpoint of the common edge, equal to `1` near the midpoint; the square is contained in
`T ∪ S ∪ (the edge)`, and the edge is a null set. Then

`∫ (m₀ ∂₁φ - m₁ ∂₀φ) = - ∫ ((g₀ - m₀) ∂₁φ - (g₁ - m₁) ∂₀φ)`,

and the right-hand side is at most `(√ε + √η) ‖∇φ‖_{L²}` in absolute value (Cauchy-Schwarz
on `T` and on `S`; an entry of a row is bounded by the Frobenius norm `matNorm`; if `ε` or
`η` is `⊤` there is nothing to prove). The left-hand side is computed by Fubini and the
fundamental theorem of calculus in one variable:

* **vertical edge** `x₀ = c` (`T` on the left, `S` on the right): `∫ ∂₁φ dx₁ = 0` on every
  vertical line, and `∫_{x₀ < c} ∂₀φ dx₀ = φ(c, x₁)`, `∫_{x₀ > c} ∂₀φ dx₀ = -φ(c, x₁)`, so the
  left-hand side is `-(m^T₁ - m^S₁) ∫ φ(c, t) dt`;
* **diagonal edge** `x₀ - k = x₁ - h` (`T` above: `x₀ - k < x₁ - h`; `S` below): integrating
  `∂₁φ` in `x₁` over `{x₁ > x₀ - k + h}` gives `-φ(x₀, x₀ - k + h)`, integrating `∂₀φ` in `x₀`
  over `{x₀ < x₁ + k - h}` gives `φ(x₁ + k - h, x₁)`; so the left-hand side is
  `-((m^T₀ + m^T₁) - (m^S₀ + m^S₁)) ∫ φ(t, t - k + h) dt`.

Hence, with `τ = e₂` (vertical) or `τ = e₁ + e₂` (diagonal) and `I_φ > 0` the integral of
`φ` along the edge, `|(M_T - M_S) τ|² I_φ² ≤ 4 (ε + η) ‖∇φ‖²_{L²}` after summing over the
two rows. With `M_T = R_α P_s`:

* diagonal, `T = (k,h) + T_-` with `M_T = R_α P_-`, `S = (k,h) + T_+` with `M_S = R_β P_+`:
  `P_- (e₁+e₂) = P_+ (e₁+e₂) = zd + d = z² - 1` (as complex numbers, see
  `matVecMul_rotC_vecC` and `twoPhaseP` in `Defs.lean`), so `(M_T - M_S) τ = (α - β)(z² - 1)`;
* vertical, `T = (k,h) + T_+` with `M_T = R_α P_+`, `S = (k+1,h) + T_-` with `M_S = R_β P_-`:
  `P_+ e₂ = zd`, `P_- e₂ = d`, so `(M_T - M_S) τ = (αz - β) d`.

With `α = ρ z^(k+h)` and `β = σ z^(k+h)` (diagonal), `β = σ z^(k+1+h)` (vertical), the modulus
is `|ρ - σ| |z² - 1|`, respectively `|ρ - σ| |d|`. Both `z² - 1` and `d = z - 1` are nonzero
(`zC_pow_ne_one`), and `|z| = 1` (`zC_norm`).

Uniformity in `(k, h)`: translate the test function by the integer vector `(k, h)`; `I_φ`
and `‖∇φ‖_{L²}` do not change. It may be convenient to prove first a version at
`k = h = 0` for a general pair `α, β ∈ ℂ` and a general weak gradient field, and to apply it
to the translated field `x ↦ G (x + (k,h))` (which is a weak gradient of `x ↦ u (x + (k,h))`).

Useful: `integral_fin_two_arrow` and related lemmas convert integrals over `Vec 2` to
iterated integrals; `ContDiffBump` gives smooth bumps; `measurableSet_triangle`,
`isOpen_triangle`, `mem_triangle_add_int` are in `Arithmetic.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

/- Both edges will be pulled back to the vertical axis through the origin. -/

private noncomputable def edgeBump : ContDiffBump (0 : Vec 2) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private noncomputable def edgeD (i : Fin 2) (x : Vec 2) : ℝ :=
  fderiv ℝ edgeBump x (basisVec i)

private def edgeLeft : Set (Vec 2) :=
  {x | x 0 < 0} ∩ tsupport edgeBump

private def edgeRight : Set (Vec 2) :=
  {x | 0 < x 0} ∩ tsupport edgeBump

private lemma edgeD_cont (i : Fin 2) : Continuous (edgeD i) := by
  have hb : ContDiff ℝ 1 edgeBump := edgeBump.contDiff
  exact (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma edgeD_compact (i : Fin 2) : HasCompactSupport (edgeD i) :=
  edgeBump.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (basisVec i)

private lemma edgeD_int (i : Fin 2) : Integrable (edgeD i) volume :=
  (edgeD_cont i).integrable_of_hasCompactSupport (edgeD_compact i)

private lemma edgeD_mem (i : Fin 2) : MemLp (edgeD i) 2 volume :=
  (edgeD_cont i).memLp_of_hasCompactSupport (edgeD_compact i)

private lemma edgeD_vanish (i : Fin 2) {x : Vec 2} (hx : x ∉ tsupport edgeBump) :
    edgeD i x = 0 := by
  simp [edgeD, fderiv_of_notMem_tsupport ℝ hx]

private noncomputable def edgeMass : ℝ :=
  ∫ z : Vec 1, edgeBump ![0, z 0]

private lemma edgeMass_pos : 0 < edgeMass := by
  let q : Vec 1 → Vec 2 := fun z => ![0, z 0]
  have hq : Continuous q := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_apply 0
  have hl : Function.LeftInverse (fun x : Vec 2 => fun _ : Fin 1 => x 1) q := by
    intro z
    funext j
    fin_cases j
    rfl
  have he := hl.isClosedEmbedding (continuous_pi fun _ => continuous_apply 1) hq
  have h0 : q 0 = 0 := by ext i; fin_cases i <;> rfl
  apply (edgeBump.continuous.comp hq).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (edgeBump.hasCompactSupport.comp_isClosedEmbedding he) (fun _ => edgeBump.nonneg)
    (x := 0)
  rw [Function.comp_apply, h0]
  exact (edgeBump.pos_of_mem_ball (Metric.mem_ball_self edgeBump.rOut_pos)).ne'

/-- The derivative of the restriction of the bump to a coordinate line. -/
private lemma edge_slice (i : Fin 2) (z : Vec 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∀ t, ψ t = edgeBump (i.insertNth t z)) ∧
      (∀ t, deriv ψ t = edgeD i (i.insertNth t z)) := by
  let x₀ : Vec 2 := i.insertNth 0 z
  let ψ := fun t : ℝ => edgeBump (i.insertNth t z)
  have he : ψ = edgeBump ∘ Function.update x₀ i := by
    funext t
    simp [ψ, x₀, Fin.update_insertNth]
  have hb : ContDiff ℝ 1 edgeBump := edgeBump.contDiff
  refine ⟨ψ, ?_, ?_, fun _ => rfl, ?_⟩
  · rw [he]
    exact hb.comp (contDiff_update _ x₀ i)
  · rw [he]
    exact edgeBump.hasCompactSupport.comp_isClosedEmbedding (isClosedEmbedding_update x₀ i)
  · intro t
    have h := ((hb.differentiable one_ne_zero).differentiableAt
      (x := Function.update x₀ i t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x₀ i t)
    simpa [he, x₀, Function.comp_def, Fin.update_insertNth, basisVec, edgeD] using h.deriv

private lemma edge_slice_zero (i : Fin 2) (z : Vec 1) :
    (∫ t : ℝ, edgeD i (i.insertNth t z)) = 0 := by
  obtain ⟨ψ, hd, hc, _, he⟩ := edge_slice i z
  simp_rw [← he]
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => (hd.differentiable one_ne_zero t).hasDerivAt)
    ((hd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv)
    (hd.continuous.integrable_of_hasCompactSupport hc)

private lemma edgeD_zero (i : Fin 2) : (∫ x, edgeD i x) = 0 := by
  rw [integral_peel_coord i (edgeD_int i)]
  simp_rw [edge_slice_zero]
  simp

private lemma edgeD_left (i : Fin 2) :
    (∫ x in edgeLeft, edgeD i x) =
      ∫ z : Vec 1, ∫ t : ℝ, ({x : Vec 2 | x 0 < 0}.indicator (edgeD i)) (i.insertNth t z) := by
  have h : MeasurableSet {x : Vec 2 | x 0 < 0} :=
    measurableSet_lt (measurable_pi_apply 0) measurable_const
  have he : (∫ x in {x : Vec 2 | x 0 < 0}, edgeD i x) = ∫ x in edgeLeft, edgeD i x := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h inter_subset_left ?_
    exact fun _ hx => edgeD_vanish i (fun hy => hx.2 ⟨hx.1, hy⟩)
  rw [← he, ← integral_indicator h, integral_peel_coord i ((edgeD_int i).indicator h)]

private lemma edgeD_normal : (∫ x in edgeLeft, edgeD 0 x) = edgeMass := by
  rw [edgeD_left]
  apply integral_congr_ae
  filter_upwards with z
  obtain ⟨ψ, hd, hc, he, hd'⟩ := edge_slice 0 z
  calc
    _ = ∫ t in Iio (0 : ℝ), deriv ψ t := by
      rw [← integral_indicator measurableSet_Iio]
      apply integral_congr_ae
      filter_upwards with t
      simp only [Set.indicator_apply, mem_ofPred_eq, Fin.insertNth_apply_same, mem_Iio, hd']
    _ = ψ 0 := by
      rw [← integral_Iic_eq_integral_Iio, HasCompactSupport.integral_Iic_deriv_eq hd hc]
    _ = edgeBump ![0, z 0] := by
      rw [he]
      congr 1
      ext j
      fin_cases j <;> rfl

private lemma edgeD_tangent : (∫ x in edgeLeft, edgeD 1 x) = 0 := by
  rw [edgeD_left]
  have h (z : Vec 1) :
      (∫ t : ℝ, ({x : Vec 2 | x 0 < 0}.indicator (edgeD 1)) ((1 : Fin 2).insertNth t z)) = 0 := by
    have he (t : ℝ) : ((1 : Fin 2).insertNth t z : Vec 2) 0 = z 0 := by rfl
    by_cases hz : z 0 < 0
    · simpa only [Set.indicator_apply, mem_ofPred_eq, he, ite_eq_left hz] using edge_slice_zero 1 z
    · simp [he, hz]
  simp_rw [h]
  simp

private lemma edgeD_ae (i : Fin 2) :
    ∀ᵐ x ∂volume, x ∉ edgeLeft ∪ edgeRight → edgeD i x = 0 := by
  have hz : ∀ᵐ x : Vec 2 ∂volume, x 0 ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 0 0
  filter_upwards [hz] with x hx h
  apply edgeD_vanish
  intro ht
  rcases lt_or_gt_of_ne hx with hl | hr
  · exact h (Or.inl ⟨hl, ht⟩)
  · exact h (Or.inr ⟨hr, ht⟩)

/- Control of the two test integrals of one row. -/

private def edgeControl (H : Vec 2 → Mat 2 2) (T : Set (Vec 2)) (A : Mat 2 2) (e : ℝ) : Prop :=
  ∀ a i : Fin 2, MemLp (fun x => H x a i - A a i) 2 (volume.restrict T) ∧
    (∫ x in T, (H x a i - A a i) ^ 2) ≤ e

private noncomputable def edgeCost (i : Fin 2) : ℝ := ∫ x, edgeD i x ^ 2

private lemma edgeCost_nonneg (i : Fin 2) : 0 ≤ edgeCost i :=
  integral_nonneg fun _ => sq_nonneg _

private lemma edge_side {g : Vec 2 → ℝ} {T : Set (Vec 2)} {c e : ℝ}
    (hm : MemLp (fun x => g x - c) 2 (volume.restrict T))
    (he : (∫ x in T, (g x - c) ^ 2) ≤ e) (j : Fin 2) :
    IntegrableOn (fun x => g x * edgeD j x) T ∧
      ((∫ x in T, g x * edgeD j x) - c * ∫ x in T, edgeD j x) ^ 2 ≤ e * edgeCost j := by
  have hw := (edgeD_mem j).restrict T
  have hi : IntegrableOn (fun x => (g x - c) * edgeD j x) T := hm.integrable_mul hw
  have hc : IntegrableOn (fun x => c * edgeD j x) T := ((edgeD_int j).const_mul c).integrableOn
  have hfun : (fun x => g x * edgeD j x) =
      fun x => (g x - c) * edgeD j x + c * edgeD j x := by
    funext x
    ring
  rw [hfun]
  refine ⟨hi.add hc, ?_⟩
  rw [integral_add hi hc, integral_const_mul, add_sub_cancel_right]
  refine (EllipticPdes.Analysis.sq_integral_mul_le hm hw).trans ?_
  have he0 : 0 ≤ e := (integral_nonneg fun _ => sq_nonneg _).trans he
  exact mul_le_mul he (setIntegral_le_integral (edgeD_mem j).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _) he0

private lemma edge_pair {H : Vec 2 → Mat 2 2} {A B : Mat 2 2} {e d : ℝ}
    (hL : edgeControl H edgeLeft A e) (hR : edgeControl H edgeRight B d) (a i j : Fin 2) :
    ((∫ x, H x a i * edgeD j x) - (A a i - B a i) * ∫ x in edgeLeft, edgeD j x) ^ 2 ≤
      2 * (e + d) * edgeCost j := by
  have hd : Disjoint edgeLeft edgeRight :=
    disjoint_left.2 fun x hx hy => lt_asymm (show x 0 < 0 from hx.1) (show 0 < x 0 from hy.1)
  have hs : MeasurableSet edgeRight :=
    (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (isClosed_tsupport _).measurableSet
  obtain ⟨hi, hl⟩ := edge_side (g := fun x => H x a i) (hL a i).1 (hL a i).2 j
  obtain ⟨hi', hr⟩ := edge_side (g := fun x => H x a i) (hR a i).1 (hR a i).2 j
  have hz := edgeD_zero j
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (edgeD_ae j),
    setIntegral_union hd hs (edgeD_int j).integrableOn (edgeD_int j).integrableOn] at hz
  have hv : ∀ᵐ x ∂volume, x ∉ edgeLeft ∪ edgeRight → H x a i * edgeD j x = 0 := by
    filter_upwards [edgeD_ae j] with x hx h using by rw [hx h, mul_zero]
  have heq : (∫ x, H x a i * edgeD j x) - (A a i - B a i) * (∫ x in edgeLeft, edgeD j x) =
      ((∫ x in edgeLeft, H x a i * edgeD j x) - A a i * ∫ x in edgeLeft, edgeD j x) +
      ((∫ x in edgeRight, H x a i * edgeD j x) - B a i * ∫ x in edgeRight, edgeD j x) := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hv, setIntegral_union hd hs hi hi']
    linear_combination B a i * hz
  rw [heq]
  refine add_sq_le.trans ?_
  linarith only [hl, hr]

private lemma edge_row {H : Vec 2 → Mat 2 2} {A B : Mat 2 2} {e d : ℝ}
    (hL : edgeControl H edgeLeft A e) (hR : edgeControl H edgeRight B d)
    (a : Fin 2) {v : Vec 2 → ℝ} (hw : HasWeakGradientOn univ v (fun x i => H x a i)) :
    (A a 1 - B a 1) ^ 2 * edgeMass ^ 2 ≤ 4 * (edgeCost 0 + edgeCost 1) * (e + d) := by
  have h := hw.setIntegral_mul_fderiv_comm edgeBump.contDiff edgeBump.hasCompactSupport
    (subset_univ _) 0 1
  rw [setIntegral_univ, setIntegral_univ] at h
  change (∫ x, H x a 0 * edgeD 1 x) = ∫ x, H x a 1 * edgeD 0 x at h
  have h0 := edge_pair hL hR a 0 1
  have h1 := edge_pair hL hR a 1 0
  rw [edgeD_tangent, mul_zero, sub_zero, h] at h0
  rw [edgeD_normal] at h1
  linarith only [h0, h1, sq_nonneg (2 * (∫ x, H x a 1 * edgeD 0 x) -
    (A a 1 - B a 1) * edgeMass)]

/- Pull the gradient and its error back by an area-preserving affine map. -/

private lemma edge_mem_compact {f : Vec 2 → ℝ}
    (hf : ∀ R > 0, MemLp f 2 (volume.restrict {x : Vec 2 | ∀ i, x i ∈ Ioo (-R) R}))
    {K : Set (Vec 2)} (hK : IsCompact K) : MemLp f 2 (volume.restrict K) := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Vec 2)
  apply MemLp.mono_measure _ (hf (|r| + 1) (by positivity))
  refine Measure.restrict_mono ?_ le_rfl
  intro x hx i
  have h1 : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp (hr hx)
  have h2 := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at h2
  exact abs_lt.mp (by linarith [le_abs_self r])

private lemma edge_loc {f : Vec 2 → ℝ}
    (hf : ∀ R > 0, MemLp f 2 (volume.restrict {x : Vec 2 | ∀ i, x i ∈ Ioo (-R) R})) :
    LocallyIntegrableOn f univ := by
  rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (edge_mem_compact hf hK).integrable (by norm_num)

private noncomputable def edgePull (G : Vec 2 → Mat 2 2) (M : Mat 2 2) (b x : Vec 2) : Mat 2 2 :=
  G (matVecMul M x + b) * M

private lemma edge_pull_weak {L : ℕ} {u : Vec 2 → Vec 2} {G : Vec 2 → Mat 2 2}
    (hG : IsPeriodicGradientField L u G) {M : Mat 2 2} (hM : M.det ≠ 0) (b : Vec 2) (a : Fin 2) :
    HasWeakGradientOn univ (fun x => u (matVecMul M x + b) a)
      (fun x i => edgePull G M b x a i) := by
  have hu := edge_loc (f := fun x => u x a) fun R hR => hG.memLp_map R hR a
  have hg (i : Fin 2) := edge_loc (f := fun x => G x a i) fun R hR => hG.memLp_grad R hR a i
  have hw := HasWeakGradientOn.comp_affine isOpen_univ (hG.weak a) hu hg M hM b
  rw [show {y : Vec 2 | matVecMul M y + b ∈ univ} = univ from rfl] at hw
  exact hw

private lemma edge_pull_mem {L : ℕ} {u : Vec 2 → Vec 2} {G : Vec 2 → Mat 2 2}
    (hG : IsPeriodicGradientField L u G) {M : Mat 2 2} (hM : M.det ≠ 0) (b : Vec 2)
    {T : Set (Vec 2)} (hT : T ⊆ tsupport edgeBump) (A : Mat 2 2) (a i : Fin 2) :
    MemLp (fun x => edgePull G M b x a i - (A * M) a i) 2 (volume.restrict T) := by
  let F := fun y => matVecMul M y + b
  have hc : Continuous (fun y => matVecMul M y) :=
    continuous_pi fun _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j)
  have hk : IsCompact (tsupport edgeBump) := edgeBump.hasCompactSupport
  have hK : IsCompact (F '' tsupport edgeBump) := hk.image (hc.add continuous_const)
  have hm (j : Fin 2) : MemLp (fun y => G (F y) a j) 2 (volume.restrict T) := by
    have hh := edge_mem_compact (f := fun x => G x a j) (fun R hR => hG.memLp_grad R hR a j) hK
    refine MemLp.mono_measure (Measure.restrict_mono ?_ le_rfl) (memLp_comp_affine M hM b hh)
    exact fun y hy => ⟨y, hT hy, rfl⟩
  have : IsFiniteMeasure (volume.restrict T) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hT).trans_lt hk.measure_lt_top).ne
  have hall : MemLp (fun x => edgePull G M b x a i) 2 (volume.restrict T) := by
    simp only [edgePull, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hm 0).mul_const _).add ((hm 1).mul_const _)
  exact hall.sub (memLp_const _)

private lemma edge_entry_sq (A : Mat 2 2) (a i : Fin 2) : A a i ^ 2 ≤ matNorm A ^ 2 := by
  rw [matNorm_sq]
  calc
    _ ≤ ∑ j, A a j ^ 2 :=
      Finset.single_le_sum (f := fun j => A a j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ ∑ b, ∑ j, A b j ^ 2 :=
      Finset.single_le_sum (f := fun b => ∑ j, A b j ^ 2)
        (fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a)

private lemma edge_mul_sq (X A M : Mat 2 2) (hM : matNorm M ^ 2 ≤ 3) (a i : Fin 2) :
    ((X * M) a i - (A * M) a i) ^ 2 ≤ 3 * matNorm (X - A) ^ 2 := by
  calc
    _ ≤ matNorm (X * M - A * M) ^ 2 := edge_entry_sq _ a i
    _ = matNorm ((X - A) * M) ^ 2 := by rw [sub_mul]
    _ ≤ (matNorm (X - A) * matNorm M) ^ 2 :=
      pow_le_pow_left₀ (matNorm_nonneg _) (matNorm_mul_le _ _) 2
    _ ≤ _ := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right hM (sq_nonneg _)

private lemma edge_pull_control {L : ℕ} {u : Vec 2 → Vec 2} {G : Vec 2 → Mat 2 2}
    (hG : IsPeriodicGradientField L u G) {M : Mat 2 2} (hM : M.det = 1) (hm : matNorm M ^ 2 ≤ 3)
    (b : Vec 2) {T S : Set (Vec 2)} (hT : T ⊆ tsupport edgeBump)
    (hS : T ⊆ {y | matVecMul M y + b ∈ S}) {A : Mat 2 2} {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (he : ∫⁻ x in S, ENNReal.ofReal (matNorm (G x - A) ^ 2) ≤ ε) :
    edgeControl (edgePull G M b) T (A * M) (3 * ε.toReal) := by
  have hM0 : M.det ≠ 0 := by rw [hM]; exact one_ne_zero
  have hf : ∫⁻ y in T, ENNReal.ofReal (matNorm (G (matVecMul M y + b) - A) ^ 2) ≤ ε := by
    refine (lintegral_mono_set hS).trans ?_
    have h := lintegral_comp_affine M hM0 b S
      (fun x => ENNReal.ofReal (matNorm (G x - A) ^ 2))
    rw [hM, inv_one, abs_one, ENNReal.ofReal_one, one_mul] at h
    exact h.le.trans he
  intro a i
  have hg := edge_pull_mem hG hM0 b hT A a i
  refine ⟨hg, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hg.integrable_sq.aestronglyMeasurable]
  have hle : (∫⁻ y in T, ENNReal.ofReal ((edgePull G M b y a i - (A * M) a i) ^ 2)) ≤
      ENNReal.ofReal 3 * ε := by
    refine le_trans ?_ (mul_le_mul_right hf (ENNReal.ofReal 3))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (edge_mul_sq _ A M hm a i)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hε) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h

/- The second column after the shear is the action on the edge tangent. -/

private def edgeShear (c : ℝ) : Mat 2 2 := !![1, c; 0, 1]

private noncomputable def edgeVec (A : Mat 2 2) (c : ℝ) : ℂ :=
  ⟨(A * edgeShear c) 0 1, (A * edgeShear c) 1 1⟩

private def edgeCovers (c : ℝ) (b : Vec 2) (T S : Set (Vec 2)) : Prop :=
  (edgeLeft ⊆ {y | matVecMul (edgeShear c) y + b ∈ T}) ∧
  (edgeRight ⊆ {y | matVecMul (edgeShear c) y + b ∈ S})

private lemma edge_jump {L : ℕ} {u : Vec 2 → Vec 2} {G : Vec 2 → Mat 2 2}
    (hG : IsPeriodicGradientField L u G) {c : ℝ} (hc : c = 1 ∨ c = 0)
    {b : Vec 2} {T S : Set (Vec 2)} (hcov : edgeCovers c b T S)
    {A B : Mat 2 2} {ε η : ℝ≥0∞} (hε : ε ≠ ⊤) (hη : η ≠ ⊤)
    (hA : ∫⁻ x in T, ENNReal.ofReal (matNorm (G x - A) ^ 2) ≤ ε)
    (hB : ∫⁻ x in S, ENNReal.ofReal (matNorm (G x - B) ^ 2) ≤ η) :
    ‖edgeVec A c - edgeVec B c‖ ^ 2 * edgeMass ^ 2 ≤
      24 * (edgeCost 0 + edgeCost 1) * (ε.toReal + η.toReal) := by
  have hM : (edgeShear c).det = 1 := by simp [Matrix.det_fin_two, edgeShear]
  have hm : matNorm (edgeShear c) ^ 2 ≤ 3 := by
    rcases hc with rfl | rfl <;> norm_num [matNorm_sq, Fin.sum_univ_two, edgeShear]
  have hM0 : (edgeShear c).det ≠ 0 := by rw [hM]; exact one_ne_zero
  have hl := edge_pull_control hG hM hm b (T := edgeLeft) inter_subset_right hcov.1 hε hA
  have hr := edge_pull_control hG hM hm b (T := edgeRight) inter_subset_right hcov.2 hη hB
  have h (a : Fin 2) := edge_row hl hr a (edge_pull_weak hG hM0 b a)
  have he : ‖edgeVec A c - edgeVec B c‖ ^ 2 =
      ((A * edgeShear c) 0 1 - (B * edgeShear c) 0 1) ^ 2 +
      ((A * edgeShear c) 1 1 - (B * edgeShear c) 1 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
    rfl
  rw [he, add_mul]
  exact (add_le_add (h 0) (h 1)).trans_eq (by ring)

private lemma edge_box {y : Vec 2} (hy : y ∈ tsupport edgeBump) (i : Fin 2) :
    -(1 / 8) ≤ y i ∧ y i ≤ 1 / 8 := by
  rw [edgeBump.tsupport_eq, mem_closedBall_zero_iff] at hy
  have h := (norm_le_pi_norm y i).trans hy
  rw [Real.norm_eq_abs] at h
  exact abs_le.mp h

private lemma edge_diag_covers (k h : ℤ) :
    edgeCovers 1 ![(k : ℝ) + 1 / 2, (h : ℝ) + 1 / 2] (triangle k h 1) (triangle k h 0) := by
  constructor
  · intro y hy
    have h0 : y 0 < 0 := hy.1
    have hx := edge_box hy.2 0
    have hy' := edge_box hy.2 1
    rw [mem_ofPred_eq, triangle, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    simp only [mem_ofPred_eq, Pi.add_apply, matVecMul, Fin.sum_univ_two]
    norm_num [edgeShear]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro y hy
    have h0 : 0 < y 0 := hy.1
    have hx := edge_box hy.2 0
    have hy' := edge_box hy.2 1
    rw [mem_ofPred_eq, triangle, ite_eq_left rfl]
    simp only [mem_ofPred_eq, Pi.add_apply, matVecMul, Fin.sum_univ_two]
    norm_num [edgeShear]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma edge_vert_covers (k h : ℤ) :
    edgeCovers 0 ![(k : ℝ) + 1, (h : ℝ) + 1 / 2] (triangle k h 0) (triangle (k + 1) h 1) := by
  constructor
  · intro y hy
    have h0 : y 0 < 0 := hy.1
    have hx := edge_box hy.2 0
    have hy' := edge_box hy.2 1
    rw [mem_ofPred_eq, triangle, ite_eq_left rfl]
    simp only [mem_ofPred_eq, Pi.add_apply, matVecMul, Fin.sum_univ_two]
    norm_num [edgeShear]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro y hy
    have h0 : 0 < y 0 := hy.1
    have hx := edge_box hy.2 0
    have hy' := edge_box hy.2 1
    rw [mem_ofPred_eq, triangle, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    simp only [mem_ofPred_eq, Pi.add_apply, matVecMul, Fin.sum_univ_two]
    norm_num [edgeShear]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma edge_rot (A : Mat 2 2) (c : ℝ) (w : ℂ) :
    edgeVec (rotC w * A) c = w * edgeVec A c := by
  have he (B : Mat 2 2) : (⟨(rotC w * B) 0 1, (rotC w * B) 1 1⟩ : ℂ) =
      w * ⟨B 0 1, B 1 1⟩ := by
    apply Complex.ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;>
      simp [rotC, sub_eq_add_neg]
    exact add_comm _ _
  simp only [edgeVec, mul_assoc]
  exact he _

private lemma edge_diag (s : Fin 2) : edgeVec (twoPhaseP s) 1 = zC ^ 2 - 1 := by
  calc
    _ = dC + zC * dC := by
      fin_cases s <;> apply Complex.ext <;>
        simp [edgeVec, edgeShear, Matrix.mul_apply, Fin.sum_univ_two, twoPhaseP, add_comm]
    _ = _ := by unfold dC; ring

private lemma edge_norm_diag (k h : ℤ) (ρ σ : ℂ) :
    ‖edgeVec (rotC (ρ * zC ^ (k + h)) * twoPhaseP 1) 1 -
      edgeVec (rotC (σ * zC ^ (k + h)) * twoPhaseP 0) 1‖ = ‖ρ - σ‖ * ‖zC ^ 2 - 1‖ := by
  rw [edge_rot, edge_rot, edge_diag, edge_diag, ← sub_mul, ← sub_mul,
    norm_mul, norm_mul, norm_zpow, zC_norm, one_zpow, mul_one]

private lemma edge_norm_vert (k h : ℤ) (ρ σ : ℂ) :
    ‖edgeVec (rotC (ρ * zC ^ (k + h)) * twoPhaseP 0) 0 -
      edgeVec (rotC (σ * zC ^ (k + 1 + h)) * twoPhaseP 1) 0‖ = ‖ρ - σ‖ * ‖dC‖ := by
  have h0 : edgeVec (twoPhaseP 0) 0 = zC * dC := by
    apply Complex.ext <;> simp [edgeVec, edgeShear, Matrix.mul_apply, Fin.sum_univ_two, twoPhaseP]
  have h1 : edgeVec (twoPhaseP 1) 0 = dC := by
    apply Complex.ext <;> simp [edgeVec, edgeShear, Matrix.mul_apply, Fin.sum_univ_two, twoPhaseP]
  have hz : zC ≠ 0 := norm_ne_zero_iff.mp (by rw [zC_norm]; exact one_ne_zero)
  have he : ρ * zC ^ (k + h) * (zC * dC) = ρ * zC ^ (k + 1 + h) * dC := by
    rw [show k + 1 + h = k + h + 1 by omega, zpow_add₀ hz (k + h) 1, zpow_one]
    ring
  rw [edge_rot, edge_rot, h0, h1, he, ← sub_mul, ← sub_mul,
    norm_mul, norm_mul, norm_zpow, zC_norm, one_zpow, mul_one]

private noncomputable def edgeK (r : ℝ) : ℝ :=
  24 * (edgeCost 0 + edgeCost 1) / (r ^ 2 * edgeMass ^ 2)

private lemma edge_scaled {x r C : ℝ} {ε η : ℝ≥0∞}
    (hr : 0 < r) (hC : 0 < C) (hK : edgeK r ≤ C)
    (h : ε ≠ ⊤ → η ≠ ⊤ → (x * r) ^ 2 * edgeMass ^ 2 ≤
      24 * (edgeCost 0 + edgeCost 1) * (ε.toReal + η.toReal)) :
    ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal C * (ε + η) := by
  by_cases ht : ε + η = ⊤
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  obtain ⟨hε, hη⟩ := ENNReal.add_ne_top.mp ht
  have h' := h hε hη
  rw [mul_pow, mul_assoc] at h'
  have hreal : x ^ 2 ≤ C * (ε.toReal + η.toReal) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    rw [edgeK, div_mul_eq_mul_div, le_div_iff₀ (mul_pos (pow_pos hr 2) (pow_pos edgeMass_pos 2))]
    exact h'
  have he := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hε, ENNReal.ofReal_toReal hη] at he

/-- **K2, the edge estimate (8.8).** There is a constant `C` such that, for every weak
gradient field `G` on the plane and all integers `k, h`: if `ρ` is admissible with error
`ε` on one triangle and `σ` with error `η` on a neighbour, then `|ρ - σ|² ≤ C (ε + η)`,
in the two cases

* (diagonal edge) the triangles `(k,h) + T_-` and `(k,h) + T_+`;
* (vertical edge) the triangles `(k,h) + T_+` and `(k+1,h) + T_-`. -/
theorem exists_edge_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (u : Vec 2 → Vec 2) (G : Vec 2 → Mat 2 2),
      IsPeriodicGradientField L u G → ∀ (k h : ℤ) (ρ σ : ℂ) (ε η : ℝ≥0∞),
        (TriangleClose G k h 1 ρ ε → TriangleClose G k h 0 σ η →
          ENNReal.ofReal (‖ρ - σ‖ ^ 2) ≤ ENNReal.ofReal C * (ε + η)) ∧
        (TriangleClose G k h 0 ρ ε → TriangleClose G (k + 1) h 1 σ η →
          ENNReal.ofReal (‖ρ - σ‖ ^ 2) ≤ ENNReal.ofReal C * (ε + η)) := by
  have hz1 : zC ≠ 1 := by simpa using zC_pow_ne_one (L := 1) le_rfl
  have hd : 0 < ‖dC‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hz : 0 < ‖zC ^ 2 - 1‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (zC_pow_ne_one (L := 2) (by norm_num)))
  let C := max (edgeK ‖zC ^ 2 - 1‖) (edgeK ‖dC‖) + 1
  have hdiag : edgeK ‖zC ^ 2 - 1‖ ≤ C := by
    unfold C
    linarith only [le_max_left (edgeK ‖zC ^ 2 - 1‖) (edgeK ‖dC‖)]
  have hvert : edgeK ‖dC‖ ≤ C := by
    unfold C
    linarith only [le_max_right (edgeK ‖zC ^ 2 - 1‖) (edgeK ‖dC‖)]
  have hC : 0 < C := by
    have h0 : 0 ≤ edgeK ‖dC‖ := by
      unfold edgeK
      exact div_nonneg (mul_nonneg (by norm_num)
        (add_nonneg (edgeCost_nonneg 0) (edgeCost_nonneg 1))) (by positivity)
    unfold C
    linarith only [h0, le_max_right (edgeK ‖zC ^ 2 - 1‖) (edgeK ‖dC‖)]
  refine ⟨C, hC, ?_⟩
  intro L u G hG k h ρ σ ε η
  constructor
  · intro hρ hσ
    apply edge_scaled hz hC hdiag
    intro hε hη
    have hj := edge_jump hG (Or.inl rfl) (edge_diag_covers k h) hε hη hρ.2 hσ.2
    rwa [edge_norm_diag] at hj
  · intro hρ hσ
    apply edge_scaled hd hC hvert
    intro hε hη
    have hj := edge_jump hG (Or.inr rfl) (edge_vert_covers k h) hε hη hρ.2 hσ.2
    rwa [edge_norm_vert] at hj

end GClosure.Example
