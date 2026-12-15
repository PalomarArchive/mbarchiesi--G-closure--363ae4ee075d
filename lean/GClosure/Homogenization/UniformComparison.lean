module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Sequences
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# Section 4: Uniform Comparison on a Class of Lipschitz Maps (`lem:epiliminf`)

This module formalizes **Lemma 4.1** (*Uniform comparison for bounded Lipschitz maps*,
`lem:epiliminf`) of M. Barchiesi,
*"The local character of $G$-closure for nonconvex integral functionals"* (2026).

## Main Results
* `fixed_tolerance_uniform_comparison`: If $K$ is a sequentially compact metric space (such as
  $K_M = \{u \in W^{1,\infty}(Q;\mathbb{R}^m) : u(x_0) = 0,\, \operatorname{Lip}(u) \le M\}$
  equipped with the uniform metric on $\overline{Q}$), and the $\Gamma$-liminf inequality
  $$
    F(u) \le \liminf_{k\to\infty} F_k(u_k)
  $$
  holds for every sequence $u_k \in K$ converging to $u \in K$ (with $F(u) < \infty$), then for
  every tolerance $\rho > 0$ there exists $N_\rho \in \mathbb{N}$ such that for all $k \ge N_\rho$
  and every $u \in K$, there exists $v \in K$ with
  $$
    \operatorname{dist}(v, u) \le \rho \qquad \text{and} \qquad F(v) \le F_k(u) + \rho.
  $$
* `lemma_4_1_uniform_epiliminf` (**Lemma 4.1**): Applying `fixed_tolerance_uniform_comparison`
  to $\rho_m = \frac{1}{m+1}$ yields a sequence $\eta_k \downarrow 0$ ($\eta_k > 0$) such that
  for every $k$ sufficiently large and every $u \in K$, there exists $v \in K$ with
  $$
    \operatorname{dist}(v, u) \le \eta_k \qquad \text{and} \qquad F(v) \le F_k(u) + \eta_k.
  $$
* `isCompact_anchored_lipschitz_class`: Proof via Mathlib's `BoundedContinuousFunction.arzela_ascoli₂`
  that the anchored $M$-Lipschitz class $K_M$ on $\overline{Q} = [0,1]^n$ is compact in the
  supremum norm.
-/

open Set Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

namespace GClosure.Homogenization

/-! ## 1. Abstract Uniform Epi-Liminf Lemma on Sequentially Compact Metric Spaces -/

/-- First step in the proof of Lemma 4.1 (second paragraph of the proof):
Fix $\rho > 0$. If $K$ is a sequentially compact subset of a metric space $X$ and for every
sequence $u_k \in K$ converging to $u \in K$ along a subsequence $\sigma$ we have
$$
  \forall \varepsilon > 0,\ \exists^\infty j,\ F(u) \le F_{\sigma(j)}(u_{\sigma(j)}) + \varepsilon
$$
(the $\Gamma$-liminf condition on $K$), then for all sufficiently large $k$, every $u \in K$
admits a comparison element $v \in K$ with $\operatorname{dist}(v, u) \le \rho$ and
$F(v) \le F_k(u) + \rho$. -/
theorem fixed_tolerance_uniform_comparison {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsSeqCompact K)
    (F_seq : ℕ → X → ℝ) (F : X → ℝ)
    (h_liminf : ∀ (u : X), u ∈ K → ∀ (u_seq : ℕ → X) (σ : ℕ → ℕ),
      StrictMono σ → (∀ j, u_seq j ∈ K) →
      Tendsto (fun j => u_seq j) atTop (𝓝 u) →
      ∀ ε > 0, ∃ᶠ j in atTop, F u ≤ F_seq (σ j) (u_seq j) + ε)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ K, ∃ v ∈ K,
      dist v u ≤ ρ ∧ F v ≤ F_seq k u + ρ := by
  by_contra! h_contra
  -- `h_contra` says: for every N, there exist k ≥ N and u ∈ K such that ∀ v ∈ K, dist v u ≤ ρ → F_seq k u + ρ < F v
  have h_freq : ∃ᶠ k in atTop, ∃ u ∈ K, ∀ v ∈ K, dist v u ≤ ρ → F_seq k u + ρ < F v := by
    rw [Filter.frequently_atTop]
    exact h_contra
  obtain ⟨σ, hσ_mono, hσ_prop⟩ := extraction_of_frequently_atTop h_freq
  choose u_sub hu_in_K hu_bad using hσ_prop
  -- By sequential compactness of K, extract a convergent subsequence τ of u_sub
  obtain ⟨u_lim, hu_lim_in_K, τ, hτ_mono, hτ_conv⟩ := hK hu_in_K
  let ψ := σ ∘ τ
  have hψ_mono : StrictMono ψ := hσ_mono.comp hτ_mono
  -- Eventually dist u_lim (u_sub (τ j)) ≤ ρ
  have h_dist_ev : ∀ᶠ j in atTop, dist u_lim (u_sub (τ j)) ≤ ρ := by
    have h_ball : Metric.closedBall u_lim ρ ∈ 𝓝 u_lim := Metric.closedBall_mem_nhds u_lim hρ
    filter_upwards [hτ_conv.eventually h_ball] with j hj
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hj
  -- So eventually F_seq (ψ j) (u_sub (τ j)) + ρ < F u_lim
  have h_strict_ev : ∀ᶠ j in atTop, F_seq (ψ j) (u_sub (τ j)) + ρ < F u_lim := by
    filter_upwards [h_dist_ev] with j hj
    exact hu_bad (τ j) u_lim hu_lim_in_K hj
  -- On the other hand, the Γ-liminf condition with ε = ρ / 2 gives frequently F u_lim ≤ F_seq (ψ j) (u_sub (τ j)) + ρ / 2
  have h_freq_liminf :=
    h_liminf u_lim hu_lim_in_K (fun j => u_sub (τ j)) ψ hψ_mono (fun j => hu_in_K (τ j)) hτ_conv
      (ρ / 2) (by linarith)
  obtain ⟨j, hj_strict, hj_liminf⟩ := (h_freq_liminf.and_eventually h_strict_ev).exists
  linarith

/-- **Lemma 4.1** (*Uniform comparison for bounded Lipschitz maps*, `lem:epiliminf`):
Under the hypotheses of `fixed_tolerance_uniform_comparison`, assuming also that $K$ is nonempty
and $F_k \ge 0$ on $K$, there exists a sequence $\eta : \mathbb{N} \to \mathbb{R}$ with
$\eta_k > 0$ and $\eta_k \to 0$ as $k \to \infty$ such that for all $k \ge N_0$ (and for all $k$
after setting $\eta_k$ suitably on the initial finitely many indices), for every $u \in K$ there
exists $v \in K$ satisfying
$$
  \operatorname{dist}(v, u) \le \eta_k \qquad \text{and} \qquad F(v) \le F_k(u) + \eta_k.
$$ -/
theorem lemma_4_1_uniform_epiliminf {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsSeqCompact K) (x₀ : X) (hx₀ : x₀ ∈ K)
    (F_seq : ℕ → X → ℝ) (F : X → ℝ)
    (hF_nonneg : ∀ k u, u ∈ K → 0 ≤ F_seq k u)
    (h_liminf : ∀ (u : X), u ∈ K → ∀ (u_seq : ℕ → X) (σ : ℕ → ℕ),
      StrictMono σ → (∀ j, u_seq j ∈ K) →
      Tendsto (fun j => u_seq j) atTop (𝓝 u) →
      ∀ ε > 0, ∃ᶠ j in atTop, F u ≤ F_seq (σ j) (u_seq j) + ε) :
    ∃ η : ℕ → ℝ, (∀ k, 0 < η k) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ k : ℕ, ∀ u ∈ K, ∃ v ∈ K,
        dist v u ≤ η k ∧ F v ≤ F_seq k u + η k := by
  -- Apply fixed_tolerance_uniform_comparison to ρ_m = 1 / (m + 1)
  have h_step : ∀ m : ℕ, ∃ N : ℕ, ∀ k : ℕ, k ≥ N → ∀ u ∈ K, ∃ v ∈ K,
      dist v u ≤ 1 / ((m : ℝ) + 1) ∧ F v ≤ F_seq k u + 1 / ((m : ℝ) + 1) := by
    intro m
    exact fixed_tolerance_uniform_comparison hK F_seq F h_liminf
      (1 / ((m : ℝ) + 1)) (by positivity)
  choose N_raw hN_raw using h_step
  -- Make the threshold sequence strictly increasing: N_m
  let N_seq : ℕ → ℕ := fun (m : ℕ) =>
    Nat.recOn (motive := fun _ => ℕ) m (N_raw 0) (fun (m' prev : ℕ) => max (prev + 1) (N_raw (m' + 1)))
  have hN_mono : StrictMono N_seq := by
    refine strictMono_nat_of_lt_succ (fun m => ?_)
    dsimp [N_seq]
    exact Nat.lt_of_succ_le (le_max_left (N_seq m + 1) (N_raw (m + 1)))
  have hN_ge : ∀ m, N_raw m ≤ N_seq m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ m' =>
      dsimp [N_seq]
      exact le_max_right (N_seq m' + 1) (N_raw (m' + 1))
  -- Also K is bounded because it is sequentially compact: dist u x₀ ≤ D for all u ∈ K
  have hK_bdd : ∃ D : ℝ, 0 < D ∧ ∀ u ∈ K, dist u x₀ ≤ D := by
    by_contra! h_unbdd
    have h_ex : ∀ m : ℕ, ∃ u : X, u ∈ K ∧ (m : ℝ) + 1 < dist u x₀ := by
      intro m
      obtain ⟨u, huK, huD⟩ := h_unbdd ((m : ℝ) + 1) (by positivity)
      exact ⟨u, huK, huD⟩
    choose u_unbdd hu_unbdd_in hu_unbdd_gt using h_ex
    obtain ⟨u_lim, _, φ, hφ_mono, hφ_conv⟩ := hK hu_unbdd_in
    have h_dist_conv : Tendsto (fun j => dist (u_unbdd (φ j)) x₀) atTop (𝓝 (dist u_lim x₀)) :=
      Filter.Tendsto.dist hφ_conv tendsto_const_nhds
    have h_ev := h_dist_conv.eventually (Iio_mem_nhds (lt_add_one (dist u_lim x₀)))
    rcases Filter.eventually_atTop.mp h_ev with ⟨J, hJ⟩
    obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt (dist u_lim x₀ + 1)
    let j := max J M_nat
    have hj_lt : dist (u_unbdd (φ j)) x₀ < dist u_lim x₀ + 1 := hJ j (le_max_left J M_nat)
    have hj_gt : (φ j : ℝ) + 1 < dist (u_unbdd (φ j)) x₀ := hu_unbdd_gt (φ j)
    have hφj_ge : (M_nat : ℝ) ≤ (φ j : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right J M_nat) (hφ_mono.id_le j))
    linarith
  rcases hK_bdd with ⟨D, hD_pos, hD_bound⟩
  let C_init : ℝ := max D (|F x₀| + 1)
  have hC_init_pos : 0 < C_init := lt_of_lt_of_le hD_pos (le_max_left D (|F x₀| + 1))
  -- Define η k: for k < N_seq 0, use C_init; for k ≥ N_seq 0, use 1 / (m_k + 1)
  let g_of : ℕ → ℕ → ℕ := fun (k m : ℕ) => cond (Nat.ble (N_seq m) k) m 0
  let m_of : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup (g_of k)
  let η : ℕ → ℝ := fun k =>
    cond (Nat.ble (N_seq 0) k) (1 / ((m_of k : ℝ) + 1)) C_init
  refine ⟨η, ?_, ?_, ?_⟩
  · intro k
    dsimp [η]
    cases Nat.ble (N_seq 0) k
    · exact hC_init_pos
    · exact div_pos one_pos (by positivity)
  · -- Prove Tendsto η atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨max (N_seq 0) (N_seq M), fun k hk => ?_⟩
    have hk_ge_0 : N_seq 0 ≤ k := le_trans (le_max_left (N_seq 0) (N_seq M)) hk
    have hk_ge_M : N_seq M ≤ k := le_trans (le_max_right (N_seq 0) (N_seq M)) hk
    have hk_ble0 : Nat.ble (N_seq 0) k = true := Nat.ble_eq.mpr hk_ge_0
    have hM_ble : Nat.ble (N_seq M) k = true := Nat.ble_eq.mpr hk_ge_M
    have hM_le_k : M < k + 1 :=
      Nat.lt_succ_of_le (le_trans (hN_mono.id_le M) hk_ge_M)
    have hM_in : M ∈ Finset.range (k + 1) := Finset.mem_range.mpr hM_le_k
    have hM_le_m : M ≤ m_of k := by
      have hsup := Finset.le_sup (f := g_of k) hM_in
      simpa [g_of, hM_ble, m_of] using hsup
    have hη_eq : η k = 1 / ((m_of k : ℝ) + 1) := by
      dsimp [η]
      rw [hk_ble0]
      rfl
    rw [Real.dist_eq, sub_zero, hη_eq, abs_of_pos (div_pos one_pos (by positivity))]
    have h1 : 1 / ((m_of k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (M : ℝ) ≤ (m_of k : ℝ) := Nat.cast_le.mpr hM_le_m
      linarith
    have h2 : 1 / ((M : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
      linarith
    exact lt_of_le_of_lt h1 h2
  · -- Prove that for every k and u ∈ K, there exists v ∈ K with dist v u ≤ η k and F v ≤ F_seq k u + η k
    intro k u hu
    cases hble0 : Nat.ble (N_seq 0) k with
    | false =>
      -- For the finitely many initial k < N_seq 0, choose v = x₀ ∈ K!
      have hη_eq : η k = C_init := by dsimp [η]; rw [hble0]; rfl
      refine ⟨x₀, hx₀, ?_, ?_⟩
      · rw [hη_eq, dist_comm]
        exact le_trans (hD_bound u hu) (le_max_left D (|F x₀| + 1))
      · rw [hη_eq]
        have hF0 : F x₀ ≤ |F x₀| + 1 := by linarith [le_abs_self (F x₀)]
        have hC2 : |F x₀| + 1 ≤ C_init := le_max_right D (|F x₀| + 1)
        have hFk_nonneg : 0 ≤ F_seq k u := hF_nonneg k u hu
        linarith
    | true =>
      -- For k ≥ N_seq 0, N_seq (m_of k) ≤ k, so N_raw (m_of k) ≤ k
      have hk_ge_0 : N_seq 0 ≤ k := Nat.ble_eq.mp hble0
      have h_mem_sup : N_seq (m_of k) ≤ k := by
        have hS_ne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
        obtain ⟨m_max, _, hm_max_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (k + 1)) hS_ne (g_of k)
        change N_seq ((Finset.range (k + 1)).sup (g_of k)) ≤ k
        rw [hm_max_eq]
        dsimp [g_of]
        cases hble : Nat.ble (N_seq m_max) k with
        | true => exact Nat.ble_eq.mp hble
        | false => exact hk_ge_0
      have h_raw_le : N_raw (m_of k) ≤ k := le_trans (hN_ge (m_of k)) h_mem_sup
      obtain ⟨v, hv_in, hv_dist, hv_F⟩ := hN_raw (m_of k) k h_raw_le u hu
      have hη_eq : η k = 1 / ((m_of k : ℝ) + 1) := by dsimp [η]; rw [hble0]; rfl
      rw [hη_eq]
      exact ⟨v, hv_in, hv_dist, hv_F⟩

/-! ## 2. Arzelà–Ascoli Compactness of the Anchored Lipschitz Class $K_M$ -/

/-- The anchored $M$-Lipschitz class $K_M$ on a compact metric domain $\Omega$ (such as $\overline{Q} = [0,1]^n$):
$$
  K_M(\Omega, x_0) := \bigl\{u \in C(\Omega; Y) : u(x_0) = 0 \text{ and } \forall x, y \in \Omega,\,
    \operatorname{dist}(u(x), u(y)) \le M\,\operatorname{dist}(x, y)\bigr\}.
$$ -/
def anchoredLipschitzSet (Ω : Type*) [PseudoMetricSpace Ω] [CompactSpace Ω]
    (Y : Type*) [SeminormedAddCommGroup Y] (x₀ : Ω) (M : ℝ) : Set (Ω →ᵇ Y) :=
  {u : Ω →ᵇ Y | u x₀ = 0 ∧ ∀ x y : Ω, dist (u x) (u y) ≤ M * dist x y}

/-- Every map in `anchoredLipschitzSet Ω Y x₀ M` is closed under uniform convergence:
the set $K_M(\Omega, x_0)$ is closed in $\Omega \to_b Y$. -/
lemma isClosed_anchoredLipschitzSet (Ω : Type*) [PseudoMetricSpace Ω] [CompactSpace Ω]
    (Y : Type*) [NormedAddCommGroup Y] (x₀ : Ω) (M : ℝ) :
    IsClosed (anchoredLipschitzSet Ω Y x₀ M) := by
  have h1 : IsClosed {u : Ω →ᵇ Y | u x₀ = 0} :=
    isClosed_eq (continuous_eval_const x₀) continuous_const
  have h2 : IsClosed {u : Ω →ᵇ Y | ∀ x y : Ω, dist (u x) (u y) ≤ M * dist x y} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun x => isClosed_iInter (fun y => ?_))
    exact isClosed_le
      (Continuous.dist (continuous_eval_const x) (continuous_eval_const y))
      continuous_const
  exact h1.inter h2

/-- Equicontinuity of the anchored $M$-Lipschitz class $K_M(\Omega, x_0)$. -/
lemma equicontinuous_anchoredLipschitzSet (Ω : Type*) [PseudoMetricSpace Ω] [CompactSpace Ω]
    (Y : Type*) [SeminormedAddCommGroup Y] (x₀ : Ω) (M : ℝ) :
    Equicontinuous ((↑) : anchoredLipschitzSet Ω Y x₀ M → Ω → Y) := by
  refine Metric.equicontinuous_of_continuity_modulus (fun t => M * t) ?_ _ ?_
  · have h0 : Tendsto (fun t : ℝ => M * t) (𝓝 0) (𝓝 (M * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using h0
  · intro x y u
    exact u.2.2 x y

/-- By Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli₂`), if $\Omega$ is bounded with
diameter bound $\operatorname{dist}(x, x_0) \le D$ and $Y$ is a proper normed space (such as
$\mathbb{R}^m$), then `anchoredLipschitzSet Ω Y x₀ M` is compact (and hence sequentially compact)
in the uniform norm. -/
theorem isCompact_anchoredLipschitzSet (Ω : Type*) [PseudoMetricSpace Ω] [CompactSpace Ω]
    (Y : Type*) [NormedAddCommGroup Y] [ProperSpace Y]
    (x₀ : Ω) (M D : ℝ) (hM : 0 ≤ M) (hD : ∀ x : Ω, dist x x₀ ≤ D) :
    IsCompact (anchoredLipschitzSet Ω Y x₀ M) := by
  refine arzela_ascoli₂ (Metric.closedBall (0 : Y) (M * D))
    (isCompact_closedBall (0 : Y) (M * D))
    (anchoredLipschitzSet Ω Y x₀ M)
    (isClosed_anchoredLipschitzSet Ω Y x₀ M)
    ?_
    (equicontinuous_anchoredLipschitzSet Ω Y x₀ M)
  intro u x hu
  rw [Metric.mem_closedBall, ← hu.1]
  exact le_trans (hu.2 x x₀) (mul_le_mul_of_nonneg_left (hD x) hM)

theorem isSeqCompact_anchoredLipschitzSet (Ω : Type*) [PseudoMetricSpace Ω] [CompactSpace Ω]
    (Y : Type*) [NormedAddCommGroup Y] [ProperSpace Y]
    (x₀ : Ω) (M D : ℝ) (hM : 0 ≤ M) (hD : ∀ x : Ω, dist x x₀ ≤ D) :
    IsSeqCompact (anchoredLipschitzSet Ω Y x₀ M) :=
  (isCompact_anchoredLipschitzSet Ω Y x₀ M D hM hD).isSeqCompact

end GClosure.Homogenization
