module

public import GClosure.Homogenization.TorusLipschitzTruncation

@[expose] public section

/-!
# Bounded-slope replacement with varying period (Lemma 3.1, varying-period form)

`exists_bounded_slope_replacement` in `TorusLipschitzTruncation.lean` proves Lemma 3.1
(`lem:replacement`) of M. Barchiesi, *"The local character of $G$-closure for nonconvex integral
functionals"* (2026) for a fixed period `L`. Lemma 3.1 and Proposition 5.1 of the paper apply it
with a period `L k` (`j_k` in the paper) depending on the index. This file proves that version,
`exists_bounded_slope_replacement_varying`. The proof is the same: the period only enters through
the per-index rescaling to the unit torus, while the diagonal cap, the maximal-function bound and
the Lipschitz truncation take place on the unit cube and the constants do not depend on `L k`.

Note on the proof. The paper proves Lemma 3.1 by choosing the truncation level with a dyadic
averaging argument. The proof formalised here selects the truncation levels along a subsequence by
a diagonal cap selection (`diagonal_cap_selection`), which is not in the paper. The theorems below
therefore prove a sequential form of the lemma: after passing to a subsequence, with a slope bound
that may depend on the sequence.
-/

open MeasureTheory Set Filter Topology Metric GClosure.Foundations GClosure.Homogenization
open GClosure.Analysis.Maximal
open scoped ENNReal NNReal Pointwise Convolution

noncomputable section

namespace GClosure.Homogenization.Variational

/-- **Lemma 3.1, varying period (`lem:replacement` in `G_closure.tex`)**, in sequential form.
Let $1 < p < \infty$, let $L_k \ge 1$ be a sequence of periods, $\varepsilon > 0$,
$\xi \in \mathrm{Mat}\,m\,n$, let $(f_k)$ be periodic densities with
`HasPGrowth (fSeq k) p α₁ α₂ α₃`, and let $\varphi_k$ be $L_k$-periodic correctors with
`supercellEnergy (fSeq k) (L k) ξ (φSeq k) ≤ ENNReal.ofReal E₀`. Then there are a strictly
increasing $\tau$, a slope bound $M > 0$ (independent of $k$ and of the periods), and
$L_{\tau(k)}$-periodic correctors $\tilde\varphi_k$ which are $M$-Lipschitz, have gradient
entries bounded by $M$, and satisfy
`supercellEnergy (fSeq (τ k)) (L (τ k)) ξ (φ_tilde k) ≤
  supercellEnergy (fSeq (τ k)) (L (τ k)) ξ (φSeq (τ k)) + ENNReal.ofReal ε`. -/
theorem exists_bounded_slope_replacement_varying {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {L : ℕ → ℕ} (hL : ∀ k, 1 ≤ L k)
    {fSeq : ℕ → PeriodicDensity m n} {α₁ α₂ α₃ : ℝ}
    (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃)
    (ξ : Mat m n) (φSeq : ∀ k, PeriodicCorrector m n p (L k))
    {E₀ : ℝ} (hE₀_nn : 0 ≤ E₀)
    (hE₀ : ∀ k, supercellEnergy (fSeq k) (L k) ξ (φSeq k) ≤ ENNReal.ofReal E₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : ℕ → ℕ) (M : ℝ) (φ_tilde : ∀ k, PeriodicCorrector m n p (L (τ k))),
      StrictMono τ ∧ 0 < M ∧
      (∀ k x y a, |(φ_tilde k).value x a - (φ_tilde k).value y a| ≤ M * ‖x - y‖) ∧
      (∀ k x a i, |(φ_tilde k).gradient x a i| ≤ M) ∧
      (∀ k, supercellEnergy (fSeq (τ k)) (L (τ k)) ξ (φ_tilde k) ≤
        supercellEnergy (fSeq (τ k)) (L (τ k)) ξ (φSeq (τ k)) + ENNReal.ofReal ε) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hp_pos : 0 < p.toReal := by linarith
  have hLpos : ∀ k, (0 : ℝ) < (L k : ℝ) := fun k => by exact_mod_cast (Nat.succ_le_iff.mp (hL k))
  have hcube1 : cube n (1 : ℕ) = cube n 1 := by simp [cube]
  let μ := volume.restrict (cube n 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (finite_volume_unitCube n)
  -- Step 1: Rescale `φSeq k` to `Ψ_init k : PeriodicCorrector m n p 1` and mollify with `δ = ε / 2`
  have hε2 : 0 < ε / 2 := half_pos hε
  have hex_smooth : ∀ k : ℕ, ∃ Ψ : PeriodicCorrector m n p 1,
      (∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun y => Ψ.value y a)) ∧
      (∀ a i x, Ψ.gradient x a i = (fderiv ℝ (fun y => Ψ.value y a) x) (basisVec i)) ∧
      (∫ y in cube n 1, (fSeq k).toFun ((L k : ℝ) • y) (ξ + Ψ.gradient y)) ≤
        (∫ y in cube n 1, (fSeq k).toFun ((L k : ℝ) • y)
          (ξ + ((φSeq k).rescaleToUnit (hL k)).gradient y)) + ε / 2 :=
    fun k => PeriodicCorrector.exists_smooth_unit_approx hp_top (fSeq k) (hf k).upper
      (hL k) ξ ((φSeq k).rescaleToUnit (hL k)) hε2
  choose Ψ hΨ_smooth hΨ_fderiv hΨ_energy using hex_smooth
  -- Identify `supercellEnergy (fSeq k) (L k) ξ (φSeq k)` with the unit-cube Bochner integral
  have hφ_int : ∀ k, IntegrableOn
      (fun y => (fSeq k).toFun ((L k : ℝ) • y) (ξ + ((φSeq k).rescaleToUnit (hL k)).gradient y))
      (cube n 1) volume := fun k =>
    (fSeq k).integrableOn_comp_of_memLp hp1 hp_top (hf k).upper
      (quasiMeasurePreserving_smul_of_pos n (hLpos k)) (finite_volume_unitCube n)
      (fun a i => (memLp_const (ξ a i)).add
        (hcube1 ▸ ((φSeq k).rescaleToUnit (hL k)).gradient_memLp_cube a i))
  have hs_Q : ∀ k, Measure.QuasiMeasurePreserving (fun y : Vec n => (L k : ℝ) • y) μ volume :=
    fun k => (quasiMeasurePreserving_smul_of_pos n (hLpos k)).comp (quasiMeasurePreserving_restrict_volume (cube n 1))
  have hφ_energy_eq : ∀ k,
      supercellEnergy (fSeq k) (L k) ξ (φSeq k) =
        ENNReal.ofReal (∫ y in cube n 1,
          (fSeq k).toFun ((L k : ℝ) • y) (ξ + ((φSeq k).rescaleToUnit (hL k)).gradient y)) := by
    intro k
    rw [supercellEnergy_eq_unit_lintegral (fSeq k) (hL k) ξ (φSeq k)]
    symm
    refine ofReal_integral_eq_lintegral_ofReal (hφ_int k) ?_
    filter_upwards [(hs_Q k).ae (fSeq k).nonneg] with y hy
    exact hy _
  have hφ_int_le_E₀ : ∀ k,
      (∫ y in cube n 1,
        (fSeq k).toFun ((L k : ℝ) • y) (ξ + ((φSeq k).rescaleToUnit (hL k)).gradient y)) ≤ E₀ := by
    intro k
    have hle := hE₀ k
    rw [hφ_energy_eq k] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hE₀_nn).mp hle
  have hΨ_int_le : ∀ k,
      (∫ y in cube n 1, (fSeq k).toFun ((L k : ℝ) • y) (ξ + (Ψ k).gradient y)) ≤ E₀ + ε / 2 :=
    fun k => (hΨ_energy k).trans (add_le_add_left (hφ_int_le_E₀ k) _)

  -- Step 2: Uniform $L^p(Q)$ bound on `q_k` and diagonal cap selection (`diagonal_cap_selection`)
  let q : ℕ → Vec n → ℝ := fun k z =>
    ∑ a : Fin m, ∑ i : Fin n, |fderiv ℝ (fun y => (Ψ k).value y a) z (Pi.single i (1 : ℝ))|
  have hq_eq_grad : ∀ k z, q k z = ∑ a : Fin m, ∑ i : Fin n, |(Ψ k).gradient z a i| := by
    intro k z
    dsimp [q]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hΨ_fderiv k a i z]
    rfl
  have hq_cont : ∀ k, Continuous (q k) := fun k =>
    continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun i _ =>
        ((((hΨ_smooth k a).continuous_fderiv (by simp)).clm_apply continuous_const).abs)
  have hq_nn : ∀ k z, 0 ≤ q k z := fun k z =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hq_per : ∀ k, IsPeriodicOnSupercell 1 (q k) := by
    intro k z j
    simp only [hq_eq_grad]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    have hper := congrFun (congrFun ((Ψ k).periodic_gradient z j) a) i
    rw [hper]
  let a : ℕ → Vec n → ℝ := fun k z => (q k z) ^ p.toReal
  have ha_cont : ∀ k, Continuous (a k) := fun k =>
    (hq_cont k).rpow_const fun _ => Or.inr hp_pos.le
  have ha_meas : ∀ k, Measurable (a k) := fun k => (ha_cont k).measurable
  have ha_nn : ∀ k z, 0 ≤ a k z := fun k z => Real.rpow_nonneg (hq_nn k z) p.toReal
  have ha_int : ∀ k, Integrable (a k) μ := by
    intro k
    obtain ⟨B_k, _, hBk⟩ := exists_abs_le_of_continuous_periodic (ha_cont k)
      (fun z j => by dsimp [a]; rw [hq_per k z j])
    exact (MemLp.of_bound (ha_cont k).aestronglyMeasurable.restrict B_k
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hBk z)).integrable le_rfl
  let M_a : ℝ := (2 : ℝ) ^ p.toReal * ((m : ℝ) * (n : ℝ)) ^ p.toReal *
    ((E₀ + ε / 2 + α₂) / α₁ + frobeniusNorm ξ ^ p.toReal)
  have ha_bound : ∀ k, ∫ z, a k z ∂μ ≤ M_a := by
    intro k
    have heq : a k = fun z => (∑ a : Fin m, ∑ i : Fin n, |(Ψ k).gradient z a i|) ^ p.toReal := by
      funext z; dsimp [a]; rw [hq_eq_grad k z]
    rw [heq]
    exact integral_sum_abs_rpow_le_of_hasPGrowth hp1 hp_top (hL k) (hf k) ξ (Ψ k) (hΨ_int_le k)
  have hMa_nn : 0 ≤ M_a := le_trans (integral_nonneg (ha_nn 0)) (ha_bound 0)
  obtain ⟨ψ, hψ_mono, h_tail⟩ :=
    diagonal_cap_selection μ a hMa_nn ha_meas ha_int ha_nn ha_bound
  -- Step 3: Choose `R ≥ 1` and `N₀ ≥ R` using the three-level weak-type tail bound
  have hα₃_pos : 0 < α₃ := (hf 0).alpha3_pos
  let C_bad : ℝ := α₃ * (1 + (2 : ℝ) ^ p.toReal *
    (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
      ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal))
  have hC_bad_pos : 0 < C_bad := by
    dsimp [C_bad]
    have h1 : 0 ≤ ((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal :=
      Real.rpow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n))
        (frobeniusNorm_nonneg ξ)) _
    have h2 : 0 ≤ ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal :=
      Real.rpow_nonneg (by positivity) _
    positivity
  let η : ℝ := min (ε / (4 * C_bad * (12 : ℝ) ^ n)) (1 / (4 * (12 : ℝ) ^ n))
  have hη_pos : 0 < η := by positivity
  obtain ⟨R, hR_ge_one, hR_tail⟩ := h_tail η hη_pos
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hR_ge_one)
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  -- Since `((2R) / k) ^ ((p - 1) / p) → 0` as `k → ∞`, choose `N₀ ≥ R` so the second term is `≤ (12^n) * η`
  have hexp_pos : 0 < (p.toReal - 1) / p.toReal := div_pos (by linarith) hp_pos
  have hlim_zero : Tendsto (fun k : ℕ =>
      (12 : ℝ) ^ n * ((2 * (R : ℝ)) / (k : ℝ)) ^ ((p.toReal - 1) / p.toReal) * M_a)
      atTop (𝓝 0) := by
    have hdiv_zero : Tendsto (fun k : ℕ => (2 * (R : ℝ)) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrpow_zero : Tendsto (fun k : ℕ =>
        ((2 * (R : ℝ)) / (k : ℝ)) ^ ((p.toReal - 1) / p.toReal)) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hexp_pos.ne'] using
        (hdiv_zero.rpow tendsto_const_nhds (Or.inr hexp_pos))
    simpa using (hrpow_zero.const_mul ((12 : ℝ) ^ n)).mul_const M_a
  have hev_small := (tendsto_order.mp hlim_zero).2 ((12 : ℝ) ^ n * η) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_small
  let N₀ : ℕ := max R N₁
  let τ : ℕ → ℕ := fun k => ψ (k + N₀)
  have hτ_mono : StrictMono τ := hψ_mono.comp (fun k₁ k₂ hlt => Nat.add_lt_add_right hlt N₀)
  -- Step 4: Set `Λ = 4 * (2R) ^ (1 / p.toReal)` and `M = 2 ^ (n + 1) * Λ`
  let Λ : ℝ := 4 * (2 * (R : ℝ)) ^ (1 / p.toReal)
  have hΛ_pos : 0 < Λ := by
    dsimp [Λ]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos h2R_pos _)
  have hΛ_ge_one : 1 ≤ Λ := by
    dsimp [Λ]
    have h1 : 1 ≤ (2 * (R : ℝ)) ^ (1 / p.toReal) :=
      Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR_ge_one]) (by positivity)
    linarith
  let M : ℝ := (2 : ℝ) ^ (n + 1) * Λ
  have hM_pos : 0 < M := by positivity
  -- Prove the bad-set measure bound for every `k : ℕ` at index `K = k + N₀`
  have hbad_vol : ∀ k : ℕ,
      let K := k + N₀
      (2 * (R : ℝ)) *
        (volume {x ∈ cube n 1 | Λ ≤ centeredMaximal (q (ψ K)) x}).toReal ≤
        2 * (12 : ℝ) ^ n * η := by
    intro k K
    have hK_ge_R : R ≤ K := le_trans (le_max_left R N₁) (Nat.le_add_left N₀ k)
    have hK_ge_N₁ : N₁ ≤ K := le_trans (le_max_right R N₁) (Nat.le_add_left N₀ k)
    have hK_ge_one : (1 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (le_trans hR_ge_one hK_ge_R)
    have hR_ge_one_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_one
    have hmeas_bound := measure_centeredMaximal_ge_le (hq_cont (ψ K)) (hq_nn (ψ K))
      (hq_per (ψ K)) hp_real hR_ge_one_real hK_ge_one
    dsimp only at hmeas_bound
    have htail_K := hR_tail K hK_ge_R
    have hset_eq :
        (∫ z in cube n 1 ∩ {z | 2 * (R : ℝ) < min (a (ψ K) z) (K : ℝ)},
          min (a (ψ K) z) (K : ℝ)) =
        ∫ z in {z | 2 * (R : ℝ) < min (a (ψ K) z) (K : ℝ)},
          min (a (ψ K) z) (K : ℝ) ∂μ := by
      rw [Measure.restrict_restrict
        (measurableSet_lt measurable_const ((ha_meas (ψ K)).min measurable_const)),
        Set.inter_comm]
    rw [hset_eq] at hmeas_bound
    have hterm1 : (12 : ℝ) ^ n *
        (∫ z in {z | 2 * (R : ℝ) < min (a (ψ K) z) (K : ℝ)},
          min (a (ψ K) z) (K : ℝ) ∂μ) ≤ (12 : ℝ) ^ n * η :=
      mul_le_mul_of_nonneg_left htail_K (by positivity)
    have hterm2 : (12 : ℝ) ^ n * ((2 * (R : ℝ)) / (K : ℝ)) ^ ((p.toReal - 1) / p.toReal) *
        (∫ z in cube n 1, a (ψ K) z) ≤ (12 : ℝ) ^ n * η := by
      have ha_K : (∫ z in cube n 1, a (ψ K) z) ≤ M_a := ha_bound (ψ K)
      have hle_Ma : (12 : ℝ) ^ n * ((2 * (R : ℝ)) / (K : ℝ)) ^ ((p.toReal - 1) / p.toReal) *
          (∫ z in cube n 1, a (ψ K) z) ≤
          (12 : ℝ) ^ n * ((2 * (R : ℝ)) / (K : ℝ)) ^ ((p.toReal - 1) / p.toReal) * M_a :=
        mul_le_mul_of_nonneg_left ha_K (by positivity)
      exact hle_Ma.trans (le_of_lt (hN₁ K hK_ge_N₁))
    linarith
  -- Step 5: Show `{x | centeredMaximal (q (τ k)) x < Λ}.Nonempty` and construct `Ψ_Λ k`
  have hU_ne : ∀ k : ℕ, {x : Vec n | centeredMaximal (q (τ k)) x < Λ}.Nonempty := by
    intro k
    let E_k : Set (Vec n) := {x ∈ cube n 1 | Λ ≤ centeredMaximal (q (τ k)) x}
    have hvol_Ek : (volume E_k).toReal ≤ 1 / 2 := by
      have hb := hbad_vol k
      dsimp only at hb
      have h2R_ge_2 : (2 : ℝ) ≤ 2 * (R : ℝ) := by
        have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_one
        linarith
      have hη_le : η ≤ 1 / (4 * (12 : ℝ) ^ n) := min_le_right _ _
      have h1 : 2 * (volume E_k).toReal ≤ (2 * (R : ℝ)) * (volume E_k).toReal :=
        mul_le_mul_of_nonneg_right h2R_ge_2 ENNReal.toReal_nonneg
      have h2 : 2 * (12 : ℝ) ^ n * η ≤ 2 * (12 : ℝ) ^ n * (1 / (4 * (12 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left hη_le (by positivity)
      have h3 : 2 * (12 : ℝ) ^ n * (1 / (4 * (12 : ℝ) ^ n)) = 1 / 2 := by
        field_simp
        ring
      linarith
    -- Since `volume (cube n 1) = 1 > 1 / 2`, `cube n 1` cannot be contained in `E_k`
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hcube_sub : cube n 1 ⊆ E_k := by
      intro x hx
      refine ⟨hx, ?_⟩
      by_contra hlt
      push Not at hlt
      have hx_mem : x ∈ {x : Vec n | centeredMaximal (q (τ k)) x < Λ} := hlt
      rw [h_empty] at hx_mem
      exact hx_mem
    have h1_le : (1 : ℝ) ≤ (volume E_k).toReal := by
      have hvol1 : (volume (cube n 1)).toReal = 1 := by
        have h1 : volume (cube n (1 : ℝ)) = 1 := by
          simpa using volume_supercellOpen n (zero_le_one : (0 : ℝ) ≤ 1)
        rw [h1, ENNReal.toReal_one]
      rw [← hvol1]
      exact ENNReal.toReal_mono
        (ne_top_of_le_ne_top (finite_volume_unitCube n) (measure_mono fun x hx => hx.1))
        (measure_mono hcube_sub)
    linarith
  have hex_trunc : ∀ k : ℕ, ∃ Ψ_Λ : PeriodicCorrector m n p 1,
      (∀ x y a, |Ψ_Λ.value x a - Ψ_Λ.value y a| ≤ M * ‖x - y‖) ∧
      (∀ x a i, |Ψ_Λ.gradient x a i| ≤ M) ∧
      Continuous (centeredMaximal (q (τ k))) ∧
      (∀ x, centeredMaximal (q (τ k)) x < Λ → Ψ_Λ.gradient x = (Ψ (τ k)).gradient x) :=
    fun k => exists_truncated_periodic_corrector (Ψ (τ k)) (hΨ_smooth (τ k))
      (hΨ_fderiv (τ k)) hΛ_pos (hU_ne k)
  choose Ψ_Λ hΨ_Λ_lip hΨ_Λ_bound hMq_cont hΨ_Λ_eq using hex_trunc

  -- Step 6: Unscale `Ψ_Λ k` to `φ_tilde k := (Ψ_Λ k).unscaleFromUnit (hL (τ k))` and bound its energy
  let φ_tilde : ∀ k, PeriodicCorrector m n p (L (τ k)) := fun k => (Ψ_Λ k).unscaleFromUnit (hL (τ k))
  have hφ_tilde_lip : ∀ k x y a,
      |(φ_tilde k).value x a - (φ_tilde k).value y a| ≤ M * ‖x - y‖ := by
    intro k x y a
    dsimp [φ_tilde, PeriodicCorrector.unscaleFromUnit, PeriodicCorrector.ofCellMemLp]
    rw [← mul_sub, abs_mul, abs_of_pos (hLpos (τ k))]
    have h1 := hΨ_Λ_lip k ((L (τ k) : ℝ)⁻¹ • x) ((L (τ k) : ℝ)⁻¹ • y) a
    have h2 : ‖(L (τ k) : ℝ)⁻¹ • x - (L (τ k) : ℝ)⁻¹ • y‖ = (L (τ k) : ℝ)⁻¹ * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hLpos (τ k))]
    rw [h2] at h1
    calc
      (L (τ k) : ℝ) * |(Ψ_Λ k).value ((L (τ k) : ℝ)⁻¹ • x) a - (Ψ_Λ k).value ((L (τ k) : ℝ)⁻¹ • y) a| ≤
          (L (τ k) : ℝ) * (M * ((L (τ k) : ℝ)⁻¹ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left h1 (hLpos (τ k)).le
      _ = M * ‖x - y‖ := by
        have hLne : (L (τ k) : ℝ) ≠ 0 := (hLpos (τ k)).ne'
        field_simp
  refine ⟨τ, M, φ_tilde, hτ_mono, hM_pos, hφ_tilde_lip,
    fun k x a i => hΨ_Λ_bound k ((L (τ k) : ℝ)⁻¹ • x) a i, ?_⟩
  intro k
  -- Bound the unit-cube integral of `(fSeq (τ k)).toFun (L • y) (ξ + (Ψ_Λ k).gradient y)`
  let fk := fSeq (τ k)
  have hfk_new_int : IntegrableOn
      (fun y => fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ_Λ k).gradient y)) (cube n 1) volume :=
    fk.integrableOn_comp_of_memLp hp1 hp_top (hf (τ k)).upper
      (quasiMeasurePreserving_smul_of_pos n (hLpos (τ k))) (finite_volume_unitCube n)
      (fun a i => (memLp_const (ξ a i)).add (hcube1 ▸ (Ψ_Λ k).gradient_memLp_cube a i))
  have hfk_old_int : IntegrableOn
      (fun y => fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ (τ k)).gradient y)) (cube n 1) volume :=
    fk.integrableOn_comp_of_memLp hp1 hp_top (hf (τ k)).upper
      (quasiMeasurePreserving_smul_of_pos n (hLpos (τ k))) (finite_volume_unitCube n)
      (fun a i => (memLp_const (ξ a i)).add (hcube1 ▸ (Ψ (τ k)).gradient_memLp_cube a i))
  let E_k : Set (Vec n) := {y ∈ cube n 1 | Λ ≤ centeredMaximal (q (τ k)) y}
  have hEk_meas : MeasurableSet E_k :=
    (measurableSet_supercellOpen n 1).inter
      (measurableSet_le measurable_const (hMq_cont k).measurable)
  -- Pointwise upper bound on `frobeniusNorm (ξ + (Ψ_Λ k).gradient y)`
  have hsum_frob : ∀ y : Vec n,
      frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ≤
        (m : ℝ) * (n : ℝ) * frobeniusNorm ξ + (m : ℝ) * (n : ℝ) * M := by
    intro y
    refine (frobeniusNorm_le_sum_abs _).trans ?_
    have hsplit : (∑ a : Fin m, ∑ i : Fin n, |(ξ + (Ψ_Λ k).gradient y) a i|) ≤
        (∑ a : Fin m, ∑ i : Fin n, |ξ a i|) +
        (∑ a : Fin m, ∑ i : Fin n, |(Ψ_Λ k).gradient y a i|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_add_le (ξ a i) ((Ψ_Λ k).gradient y a i)
    refine hsplit.trans (add_le_add (sum_abs_le_mul_frobeniusNorm ξ) ?_)
    calc
      (∑ a : Fin m, ∑ i : Fin n, |(Ψ_Λ k).gradient y a i|) ≤
          ∑ _a : Fin m, ∑ _i : Fin n, M :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hΨ_Λ_bound k y a i
      _ = (m : ℝ) * (n : ℝ) * M := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have h_rpow_bound : ∀ y : Vec n,
      α₃ * (1 + frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ^ p.toReal) ≤
        C_bad * (2 * (R : ℝ)) := by
    intro y
    have hA_nn : 0 ≤ (m : ℝ) * (n : ℝ) * frobeniusNorm ξ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) (frobeniusNorm_nonneg ξ)
    have hB_nn : 0 ≤ (m : ℝ) * (n : ℝ) * M :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) hM_pos.le
    have hrpow1 : frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ^ p.toReal ≤
        ((m : ℝ) * (n : ℝ) * frobeniusNorm ξ + (m : ℝ) * (n : ℝ) * M) ^ p.toReal :=
      Real.rpow_le_rpow (frobeniusNorm_nonneg _) (hsum_frob y) hp_pos.le
    have hrpow2 : ((m : ℝ) * (n : ℝ) * frobeniusNorm ξ + (m : ℝ) * (n : ℝ) * M) ^ p.toReal ≤
        (2 : ℝ) ^ p.toReal *
          (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
            ((m : ℝ) * (n : ℝ) * M) ^ p.toReal) :=
      add_rpow_le_two_rpow_mul_add hA_nn hB_nn hp_pos.le
    have hM_eq : (m : ℝ) * (n : ℝ) * M =
        ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) * (2 * (R : ℝ)) ^ (1 / p.toReal) := by
      dsimp [M, Λ]
      ring
    have hBM_rpow : ((m : ℝ) * (n : ℝ) * M) ^ p.toReal =
        ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal * (2 * (R : ℝ)) := by
      rw [hM_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg h2R_pos.le _),
        one_div, Real.rpow_inv_rpow h2R_pos.le hp_pos.ne']
    have h2R_ge_one : (1 : ℝ) ≤ 2 * (R : ℝ) := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_one
      linarith
    have hA_rpow_le : ((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal ≤
        ((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal * (2 * (R : ℝ)) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hA_nn _) h2R_ge_one
    have h_inner : 1 + frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ^ p.toReal ≤
        (1 + (2 : ℝ) ^ p.toReal *
          (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
            ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal)) * (2 * (R : ℝ)) := by
      have h2p_nn : 0 ≤ (2 : ℝ) ^ p.toReal := by positivity
      calc
        1 + frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ^ p.toReal ≤
            1 + (2 : ℝ) ^ p.toReal *
              (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
                ((m : ℝ) * (n : ℝ) * M) ^ p.toReal) := by
          linarith [hrpow1.trans hrpow2]
        _ ≤ (2 * (R : ℝ)) + (2 : ℝ) ^ p.toReal *
              (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal * (2 * (R : ℝ)) +
                ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal * (2 * (R : ℝ))) := by
          rw [hBM_rpow]
          exact add_le_add h2R_ge_one (mul_le_mul_of_nonneg_left
            (add_le_add_left hA_rpow_le _) h2p_nn)
        _ = (1 + (2 : ℝ) ^ p.toReal *
              (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
                ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal)) * (2 * (R : ℝ)) := by
          ring
    calc
      α₃ * (1 + frobeniusNorm (ξ + (Ψ_Λ k).gradient y) ^ p.toReal) ≤
          α₃ * ((1 + (2 : ℝ) ^ p.toReal *
            (((m : ℝ) * (n : ℝ) * frobeniusNorm ξ) ^ p.toReal +
              ((m : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n + 3)) ^ p.toReal)) * (2 * (R : ℝ))) :=
        mul_le_mul_of_nonneg_left h_inner hα₃_pos.le
      _ = C_bad * (2 * (R : ℝ)) := by
        dsimp [C_bad]
        ring
  -- Pointwise a.e. inequality on `cube n 1`
  have hae_le : ∀ᵐ y ∂μ,
      fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ_Λ k).gradient y) ≤
        fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ (τ k)).gradient y) +
          E_k.indicator (fun _ => C_bad * (2 * (R : ℝ))) y := by
    have hae_cube : ∀ᵐ y ∂μ, y ∈ cube n 1 := ae_restrict_mem (measurableSet_supercellOpen n 1)
    filter_upwards [hae_cube, (hs_Q (τ k)).ae (hf (τ k)).upper, (hs_Q (τ k)).ae fk.nonneg]
      with y hy_cube hy_up hy_nn
    by_cases hy_bad : Λ ≤ centeredMaximal (q (τ k)) y
    · have hy_Ek : y ∈ E_k := ⟨hy_cube, hy_bad⟩
      rw [Set.indicator_of_mem hy_Ek]
      have h1 : fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ_Λ k).gradient y) ≤ C_bad * (2 * (R : ℝ)) :=
        (hy_up (ξ + (Ψ_Λ k).gradient y)).trans (h_rpow_bound y)
      have h2 : 0 ≤ fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ (τ k)).gradient y) :=
        hy_nn (ξ + (Ψ (τ k)).gradient y)
      linarith
    · have hy_not_Ek : y ∉ E_k := fun h => hy_bad h.2
      rw [Set.indicator_of_notMem hy_not_Ek, add_zero]
      push Not at hy_bad
      rw [hΨ_Λ_eq k y hy_bad]
  have hind_int : Integrable (E_k.indicator (fun _ => C_bad * (2 * (R : ℝ)))) μ :=
    (integrable_const (C_bad * (2 * (R : ℝ)))).indicator hEk_meas
  have hint_le :
      (∫ y in cube n 1, fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ_Λ k).gradient y)) ≤
        (∫ y in cube n 1, fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ (τ k)).gradient y)) +
          C_bad * ((2 * (R : ℝ)) * (volume E_k).toReal) := by
    have h1 : (∫ y, fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ_Λ k).gradient y) ∂μ) ≤
        ∫ y, (fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ (τ k)).gradient y) +
          E_k.indicator (fun _ => C_bad * (2 * (R : ℝ))) y) ∂μ :=
      integral_mono_ae hfk_new_int (hfk_old_int.add hind_int) hae_le
    rw [integral_add hfk_old_int hind_int, integral_indicator hEk_meas,
      setIntegral_const, smul_eq_mul, Measure.real, Measure.restrict_apply hEk_meas,
      Set.inter_eq_self_of_subset_left (fun y hy => hy.1)] at h1
    linarith
  have hbad_energy_le : C_bad * ((2 * (R : ℝ)) * (volume E_k).toReal) ≤ ε / 2 := by
    have hb := hbad_vol k
    dsimp only at hb
    have hη_le : η ≤ ε / (4 * C_bad * (12 : ℝ) ^ n) := min_le_left _ _
    have h1 : C_bad * ((2 * (R : ℝ)) * (volume E_k).toReal) ≤
        C_bad * (2 * (12 : ℝ) ^ n * η) :=
      mul_le_mul_of_nonneg_left hb hC_bad_pos.le
    have h2 : C_bad * (2 * (12 : ℝ) ^ n * η) ≤
        C_bad * (2 * (12 : ℝ) ^ n * (ε / (4 * C_bad * (12 : ℝ) ^ n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_le (by positivity)) hC_bad_pos.le
    have h3 : C_bad * (2 * (12 : ℝ) ^ n * (ε / (4 * C_bad * (12 : ℝ) ^ n))) = ε / 2 := by
      have hC_ne : C_bad ≠ 0 := hC_bad_pos.ne'
      field_simp
      ring
    linarith
  have htotal_int_le :
      (∫ y in cube n 1, fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ_Λ k).gradient y)) ≤
        (∫ y in cube n 1,
          fk.toFun ((L (τ k) : ℝ) • y) (ξ + ((φSeq (τ k)).rescaleToUnit (hL (τ k))).gradient y)) + ε := by
    have hΨ_τ := hΨ_energy (τ k)
    linarith
  -- Convert back to `supercellEnergy` via `supercellEnergy_unscaleFromUnit`
  have h_unscale : supercellEnergy fk (L (τ k)) ξ (φ_tilde k) =
      ENNReal.ofReal (∫ y in cube n 1, fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ_Λ k).gradient y)) := by
    dsimp [φ_tilde]
    rw [supercellEnergy_unscaleFromUnit fk (hL (τ k)) ξ (Ψ_Λ k)]
    symm
    refine ofReal_integral_eq_lintegral_ofReal hfk_new_int ?_
    filter_upwards [(hs_Q (τ k)).ae fk.nonneg] with y hy
    exact hy _
  rw [h_unscale, hφ_energy_eq (τ k)]
  have h_ofReal_le :
      ENNReal.ofReal (∫ y in cube n 1, fk.toFun ((L (τ k) : ℝ) • y) (ξ + (Ψ_Λ k).gradient y)) ≤
        ENNReal.ofReal ((∫ y in cube n 1,
          fk.toFun ((L (τ k) : ℝ) • y) (ξ + ((φSeq (τ k)).rescaleToUnit (hL (τ k))).gradient y)) + ε) :=
    ENNReal.ofReal_le_ofReal htotal_int_le
  have h_old_nn : 0 ≤ ∫ y in cube n 1,
      fk.toFun ((L (τ k) : ℝ) • y) (ξ + ((φSeq (τ k)).rescaleToUnit (hL (τ k))).gradient y) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [(hs_Q (τ k)).ae fk.nonneg] with y hy
    exact hy _
  exact h_ofReal_le.trans (by rw [ENNReal.ofReal_add h_old_nn hε.le])

/-- Sanity check: the fixed-period Lemma 3.1 (`exists_bounded_slope_replacement`) is the special
case `L := fun _ => L₀` of `exists_bounded_slope_replacement_varying`. -/
theorem exists_bounded_slope_replacement_of_varying {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    {fSeq : ℕ → PeriodicDensity m n} {α₁ α₂ α₃ : ℝ}
    (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃)
    (ξ : Mat m n) (φSeq : ℕ → PeriodicCorrector m n p L₀)
    {E₀ : ℝ} (hE₀_nn : 0 ≤ E₀)
    (hE₀ : ∀ k, supercellEnergy (fSeq k) L₀ ξ (φSeq k) ≤ ENNReal.ofReal E₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : ℕ → ℕ) (M : ℝ) (φ_tilde : ℕ → PeriodicCorrector m n p L₀),
      StrictMono τ ∧ 0 < M ∧
      (∀ k x y a, |(φ_tilde k).value x a - (φ_tilde k).value y a| ≤ M * ‖x - y‖) ∧
      (∀ k x a i, |(φ_tilde k).gradient x a i| ≤ M) ∧
      (∀ k, supercellEnergy (fSeq (τ k)) L₀ ξ (φ_tilde k) ≤
        supercellEnergy (fSeq (τ k)) L₀ ξ (φSeq (τ k)) + ENNReal.ofReal ε) :=
  exists_bounded_slope_replacement_varying (L := fun _ => L₀) hp hp_top (fun _ => hL₀) hf ξ φSeq
    hE₀_nn hE₀ hε

end GClosure.Homogenization.Variational
