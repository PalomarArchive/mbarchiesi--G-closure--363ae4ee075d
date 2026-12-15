module

public import GClosure.Homogenization.SobolevGluing

@[expose] public section

/-!
# Shell gluing and numerical convergence reductions

The concrete shell cutoff/gluing properties are proved, along with finite
pigeonhole and numerical limit lemmas. The convergence lemmas of Sections 4 and 5
assume the relevant cell limits and the homogenization lower estimate. They do
not derive those hypotheses from Gamma-convergence: they are numerical reductions.
Theorem 2.1 itself is proved in `RegistryStatement.lean`
(`Registry.homogenization_continuity`), and `Main.lean` uses that theorem, not
the reductions of this file.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Homogenization

/-! ## 1. Finite-Shell Pigeonhole Selection (Equation (5.7), `eq:shell`) -/

/-- **Finite-shell pigeonhole lemma (Equation (5.7), `eq:shell`, in the proof of Lemma 5.2)**:
If $N \ge 1$ and $a : \mathrm{Fin}\,N \to \mathbb{R}$ satisfies $\sum_{s \in \mathrm{Fin}\,N} a(s) \le B$,
then there exists a shell index $s \in \mathrm{Fin}\,N$ such that
$$
  a(s) \le \frac{B}{N}.
$$ -/
lemma exists_fin_le_div_of_sum_le {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ) {B : ℝ}
    (h_sum : ∑ s : Fin N, a s ≤ B) :
    ∃ s : Fin N, a s ≤ B / (N : ℝ) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨s₀, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hN_pos, mul_comm]
  calc
    (N : ℝ) * a s₀ = ∑ _s : Fin N, a s₀ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ s : Fin N, a s := Finset.sum_le_sum (fun s _ => hs₀ s (Finset.mem_univ s))
    _ ≤ B := h_sum

/-- **Concrete Concentric-Shell Sobolev Gluing for Lemma 5.2 (the glued map $\widetilde w_k = u + \tau_k (w_k - u)$
in the proof of Lemma 5.2)**:
For any shell index $s \in \mathrm{Fin}\,N$ ($N \ge 1$) and collar parameter $\rho > 0$, gluing
an outer target $u \in W^{1,p}((0,1)^d)$ and an inner recovery map $v \in W^{1,p}((0,1)^d)$
($1 \le p \le \infty$) with the concentric shell cutoff $\vartheta_s = \mathrm{shellCutoff}\,d\,\rho\,N\,s$
produces a function $w = u + \vartheta_s(v - u) \in W^{1,p}((0,1)^d)$ such that:
1. $w = v$ on the inner closed cube $Q_{\rho_s} = [\rho_s, 1 - \rho_s]^d$;
2. $w = u$ outside the outer shell boundary $Q_{\rho_s - \rho/(4N)}$;
3. For every $x \in (0,1)^d$ and coordinate $i$, the shell cutoff gradient error satisfies
   $$\bigl|\partial_i w(x) - \bigl(\vartheta_s(x)\,\partial_i v(x) + (1 - \vartheta_s(x))\,\partial_i u(x)\bigr)\bigr|
     \le \frac{64 N}{\rho}\,|v(x) - u(x)|.$$ -/
theorem shell_gluing_properties {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N) (s : Fin N)
    (u v : W1pFunction (GClosure.Foundations.supercellOpen d 1) p) :
    let ϑ := shellCutoff d ρ N s
    let w := W1pFunction.glueWithCutoff hp u v (shellCutoff_contDiff d ρ N s)
      (shellCutoff_hasCompactSupport d hρ hN s)
    (∀ x ∈ innerClosedCube d (shellRadius ρ N s), w.toFun x = v.toFun x) ∧
    (∀ x ∉ innerClosedCube d (shellRadius ρ N s - ρ / (4 * (N : ℝ))), w.toFun x = u.toFun x) ∧
    (∀ x : GClosure.Foundations.Vec d, ∀ i : Fin d,
      |w.grad x i - (ϑ x * v.grad x i + (1 - ϑ x) * u.grad x i)| ≤
        (64 * (N : ℝ) / ρ) * |v.toFun x - u.toFun x|) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact W1pFunction.glueWithCutoff_eq_inner_of_eq_one hp u v
      (shellCutoff_contDiff d ρ N s) (shellCutoff_hasCompactSupport d hρ hN s)
      (shellCutoff_eq_one_on_inner d hρ hN s hx)
  · intro x hx
    rw [W1pFunction.glueWithCutoff_toFun, shellCutoff_eq_zero_outside_outer d hρ hN s hx]
    ring
  · intro x i
    have hgrad := W1pFunction.glueWithCutoff_grad hp u v
      (shellCutoff_contDiff d ρ N s) (shellCutoff_hasCompactSupport d hρ hN s) x i
    have hdiff :
        (W1pFunction.glueWithCutoff hp u v (shellCutoff_contDiff d ρ N s)
          (shellCutoff_hasCompactSupport d hρ hN s)).grad x i -
          (shellCutoff d ρ N s x * v.grad x i +
            (1 - shellCutoff d ρ N s x) * u.grad x i) =
          (v.toFun x - u.toFun x) *
            (fderiv ℝ (shellCutoff d ρ N s) x) (GClosure.Foundations.basisVec i) := by
      rw [hgrad]
      ring
    rw [hdiff, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (shellCutoff_deriv_bound d hρ hN s x i) (abs_nonneg _)

/-! ## 2. Lemma 5.2: Fixed-Tile Boundary Modification (`lem:boundary`) -/

/-- A scalar shell energy bound under the given gluing and shell estimates. -/
theorem shell_energy_bound_of_gluing_estimates
    {F_u C C_u : ℝ} (hC : 0 ≤ C) (_hCu : 0 ≤ C_u)
    (F_k_w : ℕ → ℝ)
    (h_rec : ∀ ε > 0, ∀ᶠ k in atTop, F_k_w k ≤ F_u + ε)
    -- Collar integral of u: I_u(ρ) = ∫_{C_ρ} (1 + |∇u|^p) dx, which can be made arbitrarily small:
    (I_u : ℝ → ℝ)
    (h_collar_u : ∀ δ > 0, ∃ ρ > 0, I_u ρ ≤ δ)
    -- Modified energy F_k(w̃_k(ρ, N)) and cutoff error (N/ρ)^p ‖w_k - u‖_{L^p}^p → 0:
    (F_k_mod : ℝ → ℕ → ℕ → ℝ)
    (cutoffErr : ℝ → ℕ → ℕ → ℝ)
    (h_cutoff_tendsto : ∀ ρ > 0, ∀ N ≥ 1, Tendsto (cutoffErr ρ N) atTop (𝓝 0))
    (h_mod_bound : ∀ ρ > 0, ∀ N ≥ 1, ∀ k : ℕ,
      F_k_mod ρ N k ≤ F_k_w k + C * I_u ρ + C_u / (N : ℝ) + cutoffErr ρ N k)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ (ρ : ℝ) (N : ℕ), 0 < ρ ∧ 1 ≤ N ∧
      ∀ ε > 0, ∀ᶠ k in atTop, F_k_mod ρ N k ≤ F_u + σ + ε := by
  -- Step 1: Choose ρ > 0 so that C * I_u(ρ) ≤ σ / 2
  obtain ⟨ρ, hρ_pos, hI_ρ⟩ := h_collar_u ((σ / 2) / (C + 1)) (div_pos (half_pos hσ) (by positivity))
  have hC_I_ρ : C * I_u ρ ≤ σ / 2 := by
    calc
      C * I_u ρ ≤ C * ((σ / 2) / (C + 1)) := mul_le_mul_of_nonneg_left hI_ρ hC
      _ ≤ (C + 1) * ((σ / 2) / (C + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (div_pos (half_pos hσ) (by positivity)))
      _ = σ / 2 := mul_div_cancel₀ (σ / 2) (by positivity)
  -- Step 2: Choose N ≥ 1 so that C_u / N ≤ σ / 2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_u / (σ / 2))
  let N := max N₀ 1
  have hN_ge_one : 1 ≤ N := le_max_right N₀ 1
  have hCu_N : C_u / (N : ℝ) ≤ σ / 2 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hN_pos]
    have h1 : C_u < (N₀ : ℝ) * (σ / 2) := (div_lt_iff₀ (half_pos hσ)).mp hN₀
    have h2 : (N₀ : ℝ) * (σ / 2) ≤ (N : ℝ) * (σ / 2) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left N₀ 1)) (le_of_lt (half_pos hσ))
    linarith
  refine ⟨ρ, N, hρ_pos, hN_ge_one, fun ε hε => ?_⟩
  -- Step 3: For fixed ρ and N, use limsup F_k(w_k) ≤ F(u) and cutoffErr(ρ, N, k) → 0
  have h_rec_ε := h_rec (ε / 2) (half_pos hε)
  have h_cut_ε : ∀ᶠ k in atTop, cutoffErr ρ N k < ε / 2 := by
    have h_tend := (Metric.tendsto_atTop.mp (h_cutoff_tendsto ρ hρ_pos N hN_ge_one)) (ε / 2) (half_pos hε)
    rcases h_tend with ⟨K₀, hK₀⟩
    refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk => ?_⟩
    have hd := hK₀ k hk
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  filter_upwards [h_rec_ε, h_cut_ε] with k hk_rec hk_cut
  have h_mb := h_mod_bound ρ hρ_pos N hN_ge_one k
  linarith

/-! ## 3. A convergence criterion from upper and lower bounds -/

/-- Criterion for convergence in $\mathbb{R}$ from asymptotic upper and lower bounds:
if for every $\varepsilon > 0$, eventually $L - \varepsilon \le x_k \le L + \varepsilon$,
then $x_k \to L$ as $k \to \infty$. -/
lemma tendsto_of_eventually_le_and_ge {x : ℕ → ℝ} {L : ℝ}
    (h_upper : ∀ ε > 0, ∀ᶠ k in atTop, x k ≤ L + ε)
    (h_lower : ∀ ε > 0, ∀ᶠ k in atTop, L - ε ≤ x k) :
    Tendsto x atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h_up := Filter.eventually_atTop.mp (h_upper (ε / 2) (half_pos hε))
  have h_lo := Filter.eventually_atTop.mp (h_lower (ε / 2) (half_pos hε))
  rcases h_up with ⟨K₁, hK₁⟩
  rcases h_lo with ⟨K₂, hK₂⟩
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have hk₁ := hK₁ k (le_trans (le_max_left K₁ K₂) hk)
  have hk₂ := hK₂ k (le_trans (le_max_right K₁ K₂) hk)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## 4. Theorem 2.1: Continuity of Multi-Cell Homogenization Under $\Gamma$-Convergence (`thm:main`) -/

/-- An abstract limit argument from supplied cell limits and an eventual
lower bound on the numerical sequence. -/
theorem convergence_of_uniform_upper_and_lower_estimates
    (fk_hom : ℕ → ℝ) (f_hom : ℝ)
    (c_fk : ℕ → ℕ → ℝ) (c_f : ℕ → ℝ)
    (h_fk_hom_le : ∀ k : ℕ, ∀ j ≥ 1, fk_hom k ≤ c_fk j k)
    (h_f_hom_inf : ∀ δ > 0, ∃ j ≥ 1, c_f j ≤ f_hom + δ)
    (h_prop_5_3 : ∀ j ≥ 1, Tendsto (c_fk j) atTop (𝓝 (c_f j)))
    (h_prop_5_1 : ∀ ε > 0, ∀ᶠ k in atTop, f_hom - ε ≤ fk_hom k) :
    Tendsto fk_hom atTop (𝓝 f_hom) ∧ (∀ j ≥ 1, Tendsto (c_fk j) atTop (𝓝 (c_f j))) := by
  refine ⟨tendsto_of_eventually_le_and_ge ?_ h_prop_5_1, h_prop_5_3⟩
  -- Upper bound: fix ε > 0, choose j ≥ 1 with c_f j ≤ f_hom + ε / 2, and use c_fk j k → c_f j
  intro ε hε
  obtain ⟨j, hj, hcj⟩ := h_f_hom_inf (ε / 2) (half_pos hε)
  have h_tend := (Metric.tendsto_atTop.mp (h_prop_5_3 j hj)) (ε / 2) (half_pos hε)
  rcases h_tend with ⟨K₀, hK₀⟩
  refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk => ?_⟩
  have hd := hK₀ k hk
  rw [Real.dist_eq] at hd
  have h_le_cj : c_fk j k < c_f j + ε / 2 := by linarith [(abs_lt.mp hd).2]
  have h_fk_le := h_fk_hom_le k j hj
  linarith

/-- If a supercell sequence $c(j)$ is bounded below by $B$ for all $j \ge 1$, its range on
$\{j : \mathbb{N} // 1 \le j\}$ is `BddBelow`. -/
lemma bddBelow_supercell_range {c : ℕ → ℝ} {B : ℝ} (hB : ∀ j ≥ 1, B ≤ c j) :
    BddBelow (Set.range (fun j : {j : ℕ // 1 ≤ j} => c j.val)) :=
  ⟨B, by rintro _ ⟨j, rfl⟩; exact hB j.val j.property⟩

/-- For any $j \ge 1$, the multi-cell infimum $\inf_{i \ge 1} c(i)$ is at most $c(j)$. -/
lemma ciInf_supercell_le {c : ℕ → ℝ} {B : ℝ} (hB : ∀ i ≥ 1, B ≤ c i) {j : ℕ} (hj : 1 ≤ j) :
    (⨅ i : {i : ℕ // 1 ≤ i}, c i.val) ≤ c j :=
  ciInf_le (bddBelow_supercell_range hB) ⟨j, hj⟩

/-- By definition of the multi-cell infimum $f_{\mathrm{hom}} = \inf_{j \ge 1} c(j)$, for every
$\delta > 0$ there exists $j \ge 1$ such that $c(j) \le f_{\mathrm{hom}} + \delta$. -/
lemma exists_supercell_le_ciInf_add {c : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ j ≥ 1, c j ≤ (⨅ i : {i : ℕ // 1 ≤ i}, c i.val) + δ := by
  have : Nonempty {i : ℕ // 1 ≤ i} := ⟨⟨1, le_refl 1⟩⟩
  have h_lt : (⨅ i : {i : ℕ // 1 ≤ i}, c i.val) < (⨅ i : {i : ℕ // 1 ≤ i}, c i.val) + δ :=
    lt_add_of_pos_right _ hδ
  obtain ⟨⟨j, hj⟩, hj_lt⟩ := exists_lt_of_ciInf_lt h_lt
  exact ⟨j, hj, le_of_lt hj_lt⟩

/-- Convergence of bounded-below infima from fixed-index convergence and a
supplied eventual lower estimate. Gamma-convergence is not a hypothesis here. -/
theorem infimum_convergence_of_cell_limits_and_lower_estimate
    (c_fk : ℕ → ℕ → ℝ) (c_f : ℕ → ℝ) {B : ℝ}
    (hB_fk : ∀ k : ℕ, ∀ j ≥ 1, B ≤ c_fk j k)
    (h_prop_5_3 : ∀ j ≥ 1, Tendsto (c_fk j) atTop (𝓝 (c_f j)))
    (h_prop_5_1 : ∀ ε > 0, ∀ᶠ k in atTop,
      (⨅ j : {j : ℕ // 1 ≤ j}, c_f j.val) - ε ≤ ⨅ j : {j : ℕ // 1 ≤ j}, c_fk j.val k) :
    Tendsto (fun k => ⨅ j : {j : ℕ // 1 ≤ j}, c_fk j.val k)
      atTop (𝓝 (⨅ j : {j : ℕ // 1 ≤ j}, c_f j.val)) ∧
    (∀ j ≥ 1, Tendsto (c_fk j) atTop (𝓝 (c_f j))) :=
  convergence_of_uniform_upper_and_lower_estimates
    (fun k => ⨅ j : {j : ℕ // 1 ≤ j}, c_fk j.val k)
    (⨅ j : {j : ℕ // 1 ≤ j}, c_f j.val)
    c_fk c_f
    (fun k _j hj => ciInf_supercell_le (hB_fk k) hj)
    (fun _δ hδ => exists_supercell_le_ciInf_add hδ)
    h_prop_5_3
    h_prop_5_1

/-! ## 5. Corollary 2.2: Homogeneous $\Gamma$-Limits (`cor:homogeneous`) -/

/-- Identification of numerical values from supplied two-sided bounds and
convergence. The variational lower bound from homogeneity is not derived here. -/
theorem homogeneous_value_identification_of_bounds
    (fk_hom : ℕ → ℝ) (W_star_hom W_star_xi : ℝ)
    (c_fk : ℕ → ℕ → ℝ) (c_W_star : ℕ → ℝ)
    -- Weak lower semicontinuity bound: W^*(ξ) ≤ c_j(W^*, ξ)
    (h_wlsc : ∀ j ≥ 1, W_star_xi ≤ c_W_star j)
    -- Zero corrector bound: c_j(W^*, ξ) ≤ W^*(ξ)
    (h_zero_comp : ∀ j ≥ 1, c_W_star j ≤ W_star_xi)
    -- Homogenized formula is the infimum of c_j(W^*, ξ):
    (h_hom_le : ∀ j ≥ 1, W_star_hom ≤ c_W_star j)
    (h_hom_ge : (∀ j ≥ 1, W_star_xi ≤ c_W_star j) → W_star_xi ≤ W_star_hom)
    -- Theorem 2.1 hypotheses:
    (h_thm_2_1 : Tendsto fk_hom atTop (𝓝 W_star_hom) ∧
      (∀ j ≥ 1, Tendsto (c_fk j) atTop (𝓝 (c_W_star j)))) :
    (∀ j ≥ 1, c_W_star j = W_star_xi) ∧
    W_star_hom = W_star_xi ∧
    Tendsto fk_hom atTop (𝓝 W_star_xi) := by
  have h_cj_eq : ∀ j ≥ 1, c_W_star j = W_star_xi :=
    fun j hj => le_antisymm (h_zero_comp j hj) (h_wlsc j hj)
  have h_hom_eq : W_star_hom = W_star_xi := by
    refine le_antisymm ?_ (h_hom_ge h_wlsc)
    have h1 := h_hom_le 1 (le_refl 1)
    rw [h_cj_eq 1 (le_refl 1)] at h1
    exact h1
  refine ⟨h_cj_eq, h_hom_eq, ?_⟩
  rw [← h_hom_eq]
  exact h_thm_2_1.1

end GClosure.Homogenization
