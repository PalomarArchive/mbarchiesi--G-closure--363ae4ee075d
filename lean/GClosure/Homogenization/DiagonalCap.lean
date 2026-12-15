module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
# Section 3 (Part 1): Diagonal Cap Selection and Equiintegrability Tail Bounds

This module proves two auxiliary results used in the Lean proof of **Lemma 3.1**
(`lem:replacement`) of M. Barchiesi, *"The local character of $G$-closure for nonconvex integral
functionals"* (2026): a diagonal cap selection and a maximal-function equiintegrability tail
bound.

Note on the proof. Neither result is stated in the paper, which proves Lemma 3.1 by choosing the
truncation level with a dyadic averaging argument. The Lean proof selects the truncation levels
along a subsequence by the diagonal cap selection below.

## Main Results
* `diagonal_cap_selection` (diagonal cap selection): If $g_k \ge 0$ is bounded in $L^p(Q)$, then after
  passing to a subsequence $\sigma : \mathbb{N} \to \mathbb{N}$ (strictly increasing), there exist
  thresholds $\lambda_k \uparrow \infty$ such that the truncated powers
  $b_k(x) := \min(g_{\sigma(k)}(x), \lambda_k)^p$ have uniformly vanishing high-threshold tails:
  $$
    \lim_{R\to\infty} \limsup_{k\to\infty}
      \int_{\{x \in Q : b_k(x) > 2R\}} b_k(x)\,d\mu = 0.
  $$
* `setIntegral_le_cap_mul_measure_add_tail`: Small-measure integral bound from high-threshold tail
  control.
* `maximal_tail_integral_le` (maximal-function tail bound): If a sublinear operator $\mathcal{M}$ satisfies
  the strong $(p,p)$ bound $\|\mathcal{M} q\|_{L^p}^p \le C_{n,p} \|q\|_{L^p}^p$ and $\mathcal{M}(R) \le R$,
  then for every $\Lambda > 2R > 0$,
  $$
    \int_{\{h_k > \Lambda\}} h_k^p\,d\mu \le 2^p C_{n,p} \int_{\{q_k > R\}} q_k^p\,d\mu
  $$
  where $h_k = \mathcal{M} q_k$.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Homogenization

/-! ## 1. Pointwise Algebraic Inequalities for the Cap Selection and the Maximal Tail Bound -/

/-- Pointwise inequality in the proof of the diagonal cap selection:
for $0 \le b \le a$ and $R \ge 0$, if $b > 2R$, then $b \le 2(b - \min(a, R))$. -/
lemma le_two_mul_sub_min_of_gt_two_mul {a b R : ℝ}
    (_hR : 0 ≤ R) (hba : b ≤ a) (hb : 2 * R < b) :
    b ≤ 2 * (b - min a R) := by
  have hmin : min a R = R := min_eq_right (by linarith)
  rw [hmin]
  linarith

/-- Nonnegativity of $b - \min(a, R)$ whenever $b = \min(a, r)$ with $R \le r$. -/
lemma sub_min_nonneg_of_le_cap {a R r : ℝ} (hRr : R ≤ r) :
    0 ≤ min a r - min a R := by
  exact sub_nonneg.mpr (min_le_min_left a hRr)

/-- Indicator bound for the diagonal cap selection: for $b = \min(a, r)$ with $R \le r$ and $0 \le R$,
$\mathbf{1}_{\{b > 2R\}} b \le 2 (b - \min(a, R))$. -/
lemma indicator_gt_two_mul_le {α : Type*} (a : α → ℝ) (R r : ℝ)
    (hR : 0 ≤ R) (hRr : R ≤ r) (x : α) :
    ({y | 2 * R < min (a y) r}.indicator (fun y => min (a y) r)) x ≤
      2 * (min (a x) r - min (a x) R) := by
  by_cases hx : x ∈ {y | 2 * R < min (a y) r}
  · rw [Set.indicator_of_mem hx]
    exact le_two_mul_sub_min_of_gt_two_mul hR (min_le_left (a x) r) hx
  · rw [Set.indicator_of_notMem hx]
    have hsub : 0 ≤ min (a x) r - min (a x) R := sub_min_nonneg_of_le_cap hRr
    linarith

/-- Integral form of the tail bound in the proof of the diagonal cap selection:
for $b_k = \min(a_k, r_k)$ with $0 \le R \le r_k$,
$$
  \int_{\{b_k > 2R\}} b_k\,d\mu \le 2\Bigl(\int \min(a_k, r_k)\,d\mu - \int \min(a_k, R)\,d\mu\Bigr).
$$ -/
lemma setIntegral_gt_two_mul_le_two_mul_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a : α → ℝ) (R r : ℝ) (hR : 0 ≤ R) (hRr : R ≤ r)
    (ha_meas : Measurable a)
    (hr_int : Integrable (fun x => min (a x) r) μ)
    (hR_int : Integrable (fun x => min (a x) R) μ) :
    ∫ x in {y | 2 * R < min (a y) r}, min (a x) r ∂μ ≤
      2 * ((∫ x, min (a x) r ∂μ) - (∫ x, min (a x) R ∂μ)) := by
  have hS : MeasurableSet {y | 2 * R < min (a y) r} :=
    measurableSet_lt measurable_const (ha_meas.min measurable_const)
  rw [← integral_indicator hS]
  have h1 : Integrable ({y | 2 * R < min (a y) r}.indicator (fun y => min (a y) r)) μ :=
    hr_int.indicator hS
  have h2 : Integrable (fun x => 2 * (min (a x) r - min (a x) R)) μ :=
    (hr_int.sub hR_int).const_mul 2
  have hint := integral_mono h1 h2 (indicator_gt_two_mul_le a R r hR hRr)
  rw [integral_const_mul, integral_sub hr_int hR_int] at hint
  exact hint

/-- Pointwise bound for the maximal-function tail bound:
if $0 \le h \le R + m$ and $\Lambda > 2R \ge 0$, then on the set $\{h > \Lambda\}$ we have
$h \le 2m$ and hence $h^p \le (2m)^p = 2^p m^p$ for $p \ge 0$. -/
lemma rpow_le_two_mul_tail_of_gt {h R m Λ p : ℝ}
    (_hR : 0 ≤ R) (hp : 0 ≤ p) (hΛ : 2 * R < Λ) (hh_le : h ≤ R + m) (hh_gt : Λ < h) :
    h ^ p ≤ (2 ^ p) * (m ^ p) := by
  have hm_pos : 0 < m := by linarith
  have hh_pos : 0 ≤ h := by linarith
  have hh_le_2m : h ≤ 2 * m := by linarith
  calc
    h ^ p ≤ (2 * m) ^ p := Real.rpow_le_rpow hh_pos hh_le_2m hp
    _ = (2 ^ p) * (m ^ p) := Real.mul_rpow (by norm_num) (le_of_lt hm_pos)

/-- Indicator bound for the maximal-function tail bound:
if $0 \le h(x) \le R + m(x)$, $0 \le m(x)$, and $\Lambda > 2R \ge 0$, then
$\mathbf{1}_{\{h > \Lambda\}}(x) h(x)^p \le 2^p m(x)^p$ for all $x$. -/
lemma indicator_rpow_le_two_rpow_mul {α : Type*} (h m : α → ℝ) (R Λ p : ℝ)
    (hR : 0 ≤ R) (hp : 0 ≤ p) (hΛ : 2 * R < Λ)
    (hm_nonneg : ∀ x, 0 ≤ m x) (hh_le : ∀ x, h x ≤ R + m x) (x : α) :
    ({y | Λ < h y}.indicator (fun y => (h y) ^ p)) x ≤ (2 ^ p) * (m x) ^ p := by
  by_cases hx : x ∈ {y | Λ < h y}
  · rw [Set.indicator_of_mem hx]
    exact rpow_le_two_mul_tail_of_gt hR hp hΛ (hh_le x) hx
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) p) (Real.rpow_nonneg (hm_nonneg x) p)

/-- Integral form of the maximal-function tail bound:
if $0 \le h_k(x) \le R + m_k(x)$ where $\int m_k(x)^p\,d\mu \le C_{n,p} \int_{\{q_k > R\}} q_k(x)^p\,d\mu$,
then for $\Lambda > 2R \ge 0$,
$$
  \int_{\{h_k > \Lambda\}} h_k(x)^p\,d\mu \le 2^p C_{n,p} \int_{\{q_k > R\}} q_k(x)^p\,d\mu.
$$ -/
lemma maximal_tail_integral_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h m q : α → ℝ) (R Λ p C_np : ℝ)
    (hR : 0 ≤ R) (hp : 0 ≤ p) (hΛ : 2 * R < Λ)
    (hm_nonneg : ∀ x, 0 ≤ m x) (hh_le : ∀ x, h x ≤ R + m x)
    (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => (h x) ^ p) μ)
    (hm_int : Integrable (fun x => (m x) ^ p) μ)
    (hm_bound : ∫ x, (m x) ^ p ∂μ ≤ C_np * ∫ x in {y | R < q y}, (q x) ^ p ∂μ) :
    ∫ x in {y | Λ < h y}, (h x) ^ p ∂μ ≤
      (2 ^ p) * C_np * ∫ x in {y | R < q y}, (q x) ^ p ∂μ := by
  have hS : MeasurableSet {y | Λ < h y} := measurableSet_lt measurable_const hh_meas
  rw [← integral_indicator hS]
  have h1 : Integrable ({y | Λ < h y}.indicator (fun y => (h y) ^ p)) μ := hh_int.indicator hS
  have h2 : Integrable (fun x => (2 ^ p) * (m x) ^ p) μ := hm_int.const_mul (2 ^ p)
  have hint := integral_mono h1 h2 (indicator_rpow_le_two_rpow_mul h m R Λ p hR hp hΛ hm_nonneg hh_le)
  rw [integral_const_mul] at hint
  have h2p_nonneg : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  calc
    ∫ x, ({y | Λ < h y}.indicator (fun y => (h y) ^ p)) x ∂μ
      ≤ (2 ^ p) * ∫ x, (m x) ^ p ∂μ := hint
    _ ≤ (2 ^ p) * (C_np * ∫ x in {y | R < q y}, (q x) ^ p ∂μ) :=
        mul_le_mul_of_nonneg_left hm_bound h2p_nonneg
    _ = (2 ^ p) * C_np * ∫ x in {y | R < q y}, (q x) ^ p ∂μ := by ring

/-- Small-measure integral bound from high-threshold tail control:
for any nonnegative measurable function $b \ge 0$, measurable set $B$, and threshold $2R \ge 0$,
$$
  \int_B b\,d\mu \le 2R\,\mu(B) + \int_{\{b > 2R\}} b\,d\mu.
$$ -/
lemma setIntegral_le_cap_mul_measure_add_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {b : α → ℝ} {B : Set α} (R : ℝ) (_hR : 0 ≤ R)
    (hB : MeasurableSet B) (hb_meas : Measurable b)
    (hb_int : Integrable b μ) (hb_nonneg : ∀ x, 0 ≤ b x) :
    ∫ x in B, b x ∂μ ≤
      (2 * R) * (μ B).toReal + ∫ x in {x | 2 * R < b x}, b x ∂μ := by
  let S := {x | 2 * R < b x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hb_meas
  have h_pw : ∀ x, B.indicator b x ≤
      B.indicator (fun _ => 2 * R) x + S.indicator b x := by
    intro x
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
      by_cases hgt : x ∈ S
      · rw [Set.indicator_of_mem hgt]
        have := hb_nonneg x
        linarith
      · rw [Set.indicator_of_notMem hgt]
        have hle : b x ≤ 2 * R := not_lt.mp hgt
        linarith
    · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB, zero_add]
      exact Set.indicator_nonneg (fun y _ => hb_nonneg y) x
  have h1 : Integrable (B.indicator b) μ := hb_int.indicator hB
  have h2 : Integrable (B.indicator (fun _ => 2 * R)) μ :=
    (integrable_const (2 * R)).indicator hB
  have h3 : Integrable (S.indicator b) μ := hb_int.indicator hS
  have hint_le := integral_mono h1 (h2.add h3) h_pw
  have hadd : ∫ x, (B.indicator (fun _ => 2 * R) x + S.indicator b x) ∂μ =
      (∫ x, B.indicator (fun _ => 2 * R) x ∂μ) + ∫ x, S.indicator b x ∂μ :=
    integral_add h2 h3
  rw [integral_indicator hB] at hint_le
  have hint_le' : ∫ x in B, b x ∂μ ≤
      (∫ x, B.indicator (fun _ => 2 * R) x ∂μ) + ∫ x, S.indicator b x ∂μ :=
    le_trans hint_le (le_of_eq hadd)
  rw [integral_indicator hB, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
    at hint_le'
  exact hint_le'

/-! ## 2. Diagonal Subsequence Extraction and the Diagonal Cap Selection -/

/-- Compactness of a countable product of closed intervals $\prod_{r \in \mathbb{N}} [0, M]$:
for any sequence $I : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ satisfying $0 \le I_k(r) \le M$
for all $k, r$, there exist a limit sequence $L : \mathbb{N} \to \mathbb{R}$ and a strictly
increasing subsequence $\sigma : \mathbb{N} \to \mathbb{N}$ such that
$I_{\sigma(k)}(r) \to L(r)$ as $k \to \infty$ for every $r \in \mathbb{N}$. -/
theorem diagonal_subseq_of_bounded_table {M : ℝ} (I : ℕ → ℕ → ℝ)
    (h_nonneg : ∀ k r, 0 ≤ I k r) (h_bound : ∀ k r, I k r ≤ M) :
    ∃ (L : ℕ → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ r, 0 ≤ L r ∧ L r ≤ M) ∧
      (∀ r, Tendsto (fun k => I (σ k) r) atTop (𝓝 (L r))) := by
  let K : Set (ℕ → ℝ) := Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) M)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have h_in_K : ∀ k, I k ∈ K := by
    intro k r _
    exact ⟨h_nonneg k r, h_bound k r⟩
  obtain ⟨L, hL_in_K, σ, hσ_mono, hσ_tendsto⟩ := hK.tendsto_subseq h_in_K
  refine ⟨L, σ, hσ_mono, ?_, ?_⟩
  · intro r
    exact hL_in_K r (Set.mem_univ r)
  · intro r
    exact (continuous_apply r).tendsto L |>.comp hσ_tendsto

/-- Given a family of sequences $I_k(r)$ converging to $L(r)$ as $k \to \infty$ for each $r \in \mathbb{N}$,
we can pass to a further strictly increasing subsequence $\tau : \mathbb{N} \to \mathbb{N}$ along which
$|I_{\tau(k)}(r) - L(r)| \le \frac{1}{r+1}$ for all $r \le k$ (and in particular for $r = k$,
which is the diagonal estimate used in the cap selection). -/
theorem slowly_growing_diagonal_selection (I : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (h_conv : ∀ r, Tendsto (fun k => I k r) atTop (𝓝 (L r))) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ k r : ℕ, r ≤ k → |I (τ k) r - L r| ≤ 1 / ((r : ℝ) + 1) := by
  have h_ev : ∀ r : ℕ, ∃ N : ℕ, ∀ k ≥ N, |I k r - L r| ≤ 1 / ((r : ℝ) + 1) := by
    intro r
    have hpos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
    have hmem : Metric.closedBall (L r) (1 / ((r : ℝ) + 1)) ∈ 𝓝 (L r) :=
      Metric.closedBall_mem_nhds (L r) hpos
    rcases Filter.eventually_atTop.mp ((h_conv r).eventually hmem) with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    simpa [Real.dist_eq] using hN k hk
  choose N_fn hN_fn using h_ev
  let M_fn : ℕ → ℕ := fun k => Nat.recOn k (N_fn 0) (fun m prev => max prev (N_fn (m + 1)))
  have hM_mono : Monotone M_fn := by
    refine monotone_nat_of_le_succ (fun k => ?_)
    dsimp [M_fn]
    exact le_max_left (M_fn k) (N_fn (k + 1))
  have hN_le_M : ∀ r, N_fn r ≤ M_fn r := by
    intro r
    cases r with
    | zero => exact le_rfl
    | succ m =>
      dsimp [M_fn]
      exact le_max_right (M_fn m) (N_fn (m + 1))
  let τ : ℕ → ℕ := fun k => Nat.recOn k (M_fn 0) (fun m prev => max (prev + 1) (M_fn (m + 1)))
  have hτ_mono : StrictMono τ := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    dsimp [τ]
    exact Nat.lt_of_succ_le (le_max_left (τ k + 1) (M_fn (k + 1)))
  have hM_le_τ : ∀ k, M_fn k ≤ τ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ m =>
      dsimp [τ]
      exact le_max_right (τ m + 1) (M_fn (m + 1))
  refine ⟨τ, hτ_mono, fun k r hrk => ?_⟩
  have hN_le : N_fn r ≤ τ k :=
    le_trans (hN_le_M r) (le_trans (hM_mono hrk) (hM_le_τ k))
  exact hN_fn r (τ k) hN_le

/-- Monotone bounded sequence of real numbers converges to its supremum `⨆ r, L r`. -/
lemma tendsto_monotone_bounded_seq (L : ℕ → ℝ) {M : ℝ}
    (hL_mono : Monotone L) (hL_bound : ∀ r, L r ≤ M) :
    Tendsto L atTop (𝓝 (⨆ r, L r)) :=
  tendsto_atTop_ciSup hL_mono ⟨M, Set.forall_mem_range.mpr hL_bound⟩

/-- **Diagonal cap selection.**
Let $(X, \mu)$ be a finite measure space and let $a_k = g_k^p \ge 0$ be a sequence of measurable
nonnegative functions uniformly bounded in $L^1(\mu)$ by $M \ge 0$ ($\int a_k\,d\mu \le M$).
Then there exists a strictly increasing subsequence $\psi : \mathbb{N} \to \mathbb{N}$ such that,
setting $b_k(x) := \min(a_{\psi(k)}(x), (k : \mathbb{R}))$, for every $\varepsilon > 0$ there
exists $R \in \mathbb{N}$ ($R \ge 1$) such that for all $k \ge R$,
$$
  \int_{\{x : 2R < b_k(x)\}} b_k(x)\,d\mu \le \varepsilon.
$$
In particular, $\lim_{R\to\infty} \limsup_{k\to\infty} \int_{\{b_k > 2R\}} b_k\,d\mu = 0$,
and with $\lambda_k = k^{1/p}$, $\{\min(g_{\psi(k)}, \lambda_k)^p\}$ is equiintegrable at infinity. -/
theorem diagonal_cap_selection {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (a : ℕ → α → ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (ha_meas : ∀ k, Measurable (a k))
    (ha_int : ∀ k, Integrable (a k) μ)
    (ha_nonneg : ∀ k x, 0 ≤ a k x)
    (ha_bound : ∀ k, ∫ x, a k x ∂μ ≤ M) :
    ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧
      ∀ ε > 0, ∃ R : ℕ, 1 ≤ R ∧ ∀ k ≥ R,
        ∫ x in {y | 2 * (R : ℝ) < min (a (ψ k) y) (k : ℝ)},
          min (a (ψ k) x) (k : ℝ) ∂μ ≤ ε := by
  let I : ℕ → ℕ → ℝ := fun k r => ∫ x, min (a k x) (r : ℝ) ∂μ
  have hI_int : ∀ (k r : ℕ), Integrable (fun x => min (a k x) (r : ℝ)) μ := by
    intro k r
    refine (ha_int k).mono' ((ha_meas k).min measurable_const).aestronglyMeasurable ?_
    filter_upwards with x
    have h0 : 0 ≤ min (a k x) (r : ℝ) := le_min (ha_nonneg k x) (Nat.cast_nonneg r)
    rw [Real.norm_of_nonneg h0]
    exact min_le_left (a k x) (r : ℝ)
  have hI_nonneg : ∀ k r, 0 ≤ I k r := by
    intro k r
    exact integral_nonneg (fun x => le_min (ha_nonneg k x) (Nat.cast_nonneg r))
  have hI_bound : ∀ k r, I k r ≤ M := by
    intro k r
    have hle : ∫ x, min (a k x) (r : ℝ) ∂μ ≤ ∫ x, a k x ∂μ :=
      integral_mono (hI_int k r) (ha_int k) (fun x => min_le_left (a k x) (r : ℝ))
    exact le_trans hle (ha_bound k)
  obtain ⟨L, σ, hσ_mono, hL_bounds, hσ_conv⟩ :=
    diagonal_subseq_of_bounded_table I hI_nonneg hI_bound
  have hI_mono : ∀ k, Monotone (I k) := by
    intro k r₁ r₂ hr
    exact integral_mono (hI_int k r₁) (hI_int k r₂)
      (fun x => min_le_min_left (a k x) (Nat.cast_le.mpr hr))
  have hL_mono : Monotone L := by
    intro r₁ r₂ hr
    exact le_of_tendsto_of_tendsto (hσ_conv r₁) (hσ_conv r₂)
      (Eventually.of_forall (fun k => hI_mono (σ k) hr))
  obtain ⟨τ, hτ_mono, hτ_diag⟩ :=
    slowly_growing_diagonal_selection (fun k r => I (σ k) r) L hσ_conv
  let ψ := σ ∘ τ
  have hψ_mono : StrictMono ψ := hσ_mono.comp hτ_mono
  refine ⟨ψ, hψ_mono, ?_⟩
  intro ε hε
  have hL_bdd : BddAbove (Set.range L) := ⟨M, Set.forall_mem_range.mpr (fun r => (hL_bounds r).2)⟩
  have hL_tendsto : Tendsto L atTop (𝓝 (⨆ r, L r)) :=
    tendsto_monotone_bounded_seq L hL_mono (fun r => (hL_bounds r).2)
  have h_ev : ∀ᶠ R in atTop, (⨆ r, L r) - L R ≤ ε / 6 := by
    have h_sub : Tendsto (fun R => (⨆ r, L r) - L R) atTop (𝓝 ((⨆ r, L r) - (⨆ r, L r))) :=
      tendsto_const_nhds.sub hL_tendsto
    rw [sub_self] at h_sub
    have h_mem : Set.Iic (ε / 6) ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds (by linarith)
    exact h_sub.eventually h_mem
  rcases Filter.eventually_atTop.mp h_ev with ⟨R₀, hR₀⟩
  obtain ⟨R₁, hR₁⟩ := exists_nat_gt (6 / ε)
  let R := max 1 (max R₀ R₁)
  have hR_ge_one : 1 ≤ R := le_max_left 1 (max R₀ R₁)
  have hR_ge_R₀ : R₀ ≤ R := le_trans (le_max_left R₀ R₁) (le_max_right 1 (max R₀ R₁))
  have hR_ge_R₁ : R₁ ≤ R := le_trans (le_max_right R₀ R₁) (le_max_right 1 (max R₀ R₁))
  refine ⟨R, hR_ge_one, fun k hk => ?_⟩
  have hRk : (R : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have h_tail := setIntegral_gt_two_mul_le_two_mul_sub μ (a (ψ k)) (R : ℝ) (k : ℝ)
    (Nat.cast_nonneg R) hRk (ha_meas (ψ k)) (hI_int (ψ k) k) (hI_int (ψ k) R)
  have h_diag_k : I (ψ k) k ≤ L k + 1 / ((k : ℝ) + 1) := by
    have h1 : I (σ (τ k)) k - L k ≤ 1 / ((k : ℝ) + 1) := (abs_le.mp (hτ_diag k k le_rfl)).2
    change I (ψ k) k - L k ≤ 1 / ((k : ℝ) + 1) at h1
    linarith
  have h_diag_R : L R - 1 / ((R : ℝ) + 1) ≤ I (ψ k) R := by
    have h1 : -(1 / ((R : ℝ) + 1)) ≤ I (σ (τ k)) R - L R := (abs_le.mp (hτ_diag k R hk)).1
    change -(1 / ((R : ℝ) + 1)) ≤ I (ψ k) R - L R at h1
    linarith
  have hLk_le : L k ≤ ⨆ r, L r := le_ciSup hL_bdd k
  have hLR_ge : (⨆ r, L r) - ε / 6 ≤ L R := by
    have := hR₀ R hR_ge_R₀
    linarith
  have hR_inv : 1 / ((R : ℝ) + 1) ≤ ε / 6 := by
    have hR_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hR_pos]
    have h1 : 6 / ε < (R : ℝ) + 1 := by
      have : (R₁ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR_ge_R₁
      linarith
    have h2 : 6 < ((R : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  have hk_inv : 1 / ((k : ℝ) + 1) ≤ 1 / ((R : ℝ) + 1) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le hR_pos (by linarith)
  change ∫ x in {y | 2 * (R : ℝ) < min (a (ψ k) y) (k : ℝ)}, min (a (ψ k) x) (k : ℝ) ∂μ ≤
    2 * (I (ψ k) k - I (ψ k) R) at h_tail
  linarith

end GClosure.Homogenization
