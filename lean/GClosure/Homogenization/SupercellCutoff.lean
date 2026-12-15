module

public import GClosure.Homogenization.MultiTileGluing
public import GClosure.Homogenization.SmoothBoxCutoff
public import GClosure.Homogenization.PeriodicRescalingAndMollification
public import GClosure.Foundations.LipschitzWeakGradient
public import GClosure.Homogenization.HomogeneousScaling

@[expose] public section

/-!
# Corollary 7.1: transplanting a `j`-periodic Lipschitz corrector into a large supercell

## Statement

Let `n > 0`, `1 ≤ p < ∞`, and let `g` be a periodic density with upper `p`-growth
constant `β₃`. Let `φ` be a corrector of period `j ≥ 1` whose components are
`M`-Lipschitz in the sup norm and whose gradient entries are bounded by `M`.
For every `L ≥ 4j` we prove

`c_L(g, 0) ≤ j⁻ⁿ ∫_{(0,j)ⁿ} g(x, Dφ) + C j / L`,

with `C` depending only on `m, n, p, β₃, M`.

## Proof

1. **Interior cube.** Set `k = ⌊L / j⌋ - 2`. The open cube `B = (j, j + jk)ⁿ`
   contains `kⁿ` whole periods up to null sets. Its points are at distance at least
   `j` from the complement of `(0,L)ⁿ`. The relative volume of the remaining strip
   is at most `3 n j / L`.
2. **Clamping.** Write `K = max M 0`. Each component `u` of `φ` satisfies
   `|u(x) - u(0)| ≤ K j` by periodicity. Clamp it to the interval of centre `u(0)`
   and radius `K` times the distance to the complement of the cell. Both endpoints
   are `K`-Lipschitz, so taking the minimum and maximum preserves this bound.
   The resulting map agrees
   with `u` on `B` and is constant outside `(0,L)ⁿ`.
3. **Periodization.** Extending each clamped component periodically gives a
   `2K`-Lipschitz map. Its line derivatives give a periodic weak gradient with
   entries bounded by `2K`. Uniqueness of weak derivatives on the open cube `B`
   identifies this gradient with `Dφ` almost everywhere there.
4. **Energy.** Periodicity bounds the contribution from `B`, normalized by `Lⁿ`,
   by the mean energy on one period of `φ`. The upper growth bound and the bound
   on gradient entries give a constant `D > 0` for the density almost everywhere
   on the strip. Taking `C = 3 n D` gives the result.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Homogenization.Variational

open GClosure.Foundations

private lemma periodic_oscillation {n j : ℕ} (hj : 1 ≤ j) {K : ℝ≥0}
    {u : Vec n → ℝ} (hper : IsPeriodicOnSupercell j u) (hu : LipschitzWith K u)
    (x : Vec n) : |u x - u 0| ≤ K * (j : ℝ) := by
  have hd : dist (modSupercellN n j x) 0 ≤ (j : ℝ) := by
    refine (dist_pi_le_iff (Nat.cast_nonneg j)).2 fun i => ?_
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    have hi := modPeriod1D_mem_Ico hj (x i)
    exact (abs_of_nonneg hi.1).le.trans hi.2.le
  have he : u (modSupercellN n j x) = u x := periodizeSupercellN_eq_self hper x
  simpa only [Real.dist_eq, he] using hu.dist_le_mul_of_le hd

-- Clamp the value to an interval about u(0) whose radius vanishes at the boundary.
-- Taking min and max preserves the common Lipschitz constant.
private lemma exists_clamped_map {n j L : ℕ} (hj : 1 ≤ j) {K : ℝ≥0}
    {u : Vec n → ℝ} (hper : IsPeriodicOnSupercell j u) (hu : LipschitzWith K u) :
    ∃ v : Vec n → ℝ, LipschitzWith K v ∧ (∀ x ∉ cube n L, v x = u 0) ∧
      ∀ x, (j : ℝ) ≤ Metric.infDist x (cube n L)ᶜ → v x = u x := by
  let r := fun x => (K : ℝ) * Metric.infDist x (cube n L)ᶜ
  have hr : ∀ x y, |r x - r y| ≤ (K : ℝ) * dist x y := by
    intro x y
    have h := (Metric.lipschitz_infDist_pt (cube n L)ᶜ).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
    unfold r
    rw [← mul_sub, abs_mul, abs_of_nonneg K.coe_nonneg]
    exact mul_le_mul_of_nonneg_left h K.coe_nonneg
  have hhi : LipschitzWith K (fun x => u 0 + r x) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq, show u 0 + r x - (u 0 + r y) = r x - r y by ring]
    exact hr x y
  have hlo : LipschitzWith K (fun x => u 0 - r x) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hr x y
  refine ⟨fun x => min (u 0 + r x) (max (u 0 - r x) (u x)), ?_, ?_, ?_⟩
  · simpa only [max_self] using hhi.min (hlo.max hu)
  · intro x hx
    have hz : r x = 0 := by
      unfold r
      rw [Metric.infDist_zero_of_mem (show x ∈ (cube n L)ᶜ from hx), mul_zero]
    change min (u 0 + r x) (max (u 0 - r x) (u x)) = u 0
    rw [hz, add_zero, sub_zero, min_eq_left (le_max_left _ _)]
  · intro x hx
    have h : |u x - u 0| ≤ r x :=
      (periodic_oscillation hj hper hu x).trans (mul_le_mul_of_nonneg_left hx K.coe_nonneg)
    obtain ⟨hl, hh⟩ := abs_le.mp h
    change min (u 0 + r x) (max (u 0 - r x) (u x)) = u x
    rw [max_eq_right (show u 0 - r x ≤ u x by linarith),
      min_eq_right (show u x ≤ u 0 + r x by linarith)]

private lemma lipschitz_periodize {n L : ℕ} (hL : 1 ≤ L) {K : ℝ≥0}
    {v : Vec n → ℝ} (hv : LipschitzWith K v) {c : ℝ} (hc : ∀ x ∉ cube n L, v x = c) :
    LipschitzWith (K + K) (periodizeSupercellN n L v) := by
  let z := fun (x : Vec n) i => ⌊x i / (L : ℝ)⌋
  let s := fun x => intShiftVecN L (z x)
  have hm : ∀ x, modSupercellN n L x = x - s x := by
    intro x
    ext i
    simp [modSupercellN, modPeriod1D, s, z, mul_comm]
  have hout : ∀ x y, s x ≠ s y → y - s x ∉ cube n L := by
    intro x y hne hmem
    have he := (isPeriodicOnSupercell_periodizeSupercellN hL (id : Vec n → Vec n)).add_intShiftVecN
      (y - s x) (z x)
    change periodizeSupercellN n L id (y - s x + s x) = periodizeSupercellN n L id (y - s x) at he
    rw [sub_add_cancel, periodizeSupercellN_eq_on_cube n L id hmem] at he
    change modSupercellN n L y = y - s x at he
    rw [hm, sub_right_inj] at he
    exact hne he.symm
  have hd : ∀ x y, s x ≠ s y → dist (v (x - s x)) c ≤ (K : ℝ) * dist x y := by
    intro x y hne
    have h := hv.dist_le_mul (x - s x) (y - s x)
    rwa [hc _ (hout x y hne), dist_sub_right] at h
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  unfold periodizeSupercellN
  rw [hm, hm, NNReal.coe_add, add_mul]
  by_cases he : s x = s y
  · rw [he]
    have h := hv.dist_le_mul (x - s y) (y - s y)
    rw [dist_sub_right] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hy := hd y x (Ne.symm he)
    rw [dist_comm y x] at hy
    exact (dist_triangle_right _ _ c).trans (add_le_add (hd x y he) hy)

private lemma periodic_lip_corrector {m n L : ℕ} (p : ℝ≥0∞) (hL : 1 ≤ L)
    (u : Vec n → Vec m) (hper : IsPeriodicOnSupercell L u) (K : ℝ≥0)
    (hu : ∀ a, LipschitzWith K (fun x => u x a)) :
    ∃ Ψ : PeriodicCorrector m n p L, Ψ.value = u ∧ ∀ x a i, |Ψ.gradient x a i| ≤ K := by
  let D : Vec n → Mat m n := fun x a i => lineDeriv ℝ (fun y => u y a) x (basisVec i)
  have hdper : IsPeriodicOnSupercell L D := by
    intro x k
    ext a i
    change deriv (fun t : ℝ => u (x + Pi.single k (L : ℝ) + t • basisVec i) a) 0 =
      deriv (fun t : ℝ => u (x + t • basisVec i) a) 0
    congr 1
    funext t
    rw [add_right_comm x, hper (x + t • basisVec i) k]
  have hd : ∀ x a i, |D x a i| ≤ K := fun x a i =>
    abs_lineDeriv_basisVec_le_of_lipschitz (hu a) x i
  let : IsFiniteMeasure (volume.restrict (cube n L)) :=
    isFiniteMeasure_restrict.mpr (finite_volume_cube n L)
  refine ⟨PeriodicCorrector.ofCellMemLp hL u D hper hdper ?_ ?_
    (fun a => hasWeakGradientOn_univ_of_lipschitz (hu a)), rfl, hd⟩
  · intro a
    have hpa : IsPeriodicOnSupercell L (fun x => u x a) :=
      fun x i => congrFun (hper x i) a
    refine MemLp.of_bound (hu a).continuous.aestronglyMeasurable
      ((K : ℝ) * L + |u 0 a|) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans
      (periodic_oscillation hL hpa (hu a) x)))
  · intro a i
    exact MemLp.of_bound (measurable_lineDeriv_basisVec (hu a).continuous i).aestronglyMeasurable K
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hd x a i)

private lemma gradients_agree {m n j L : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hj : 1 ≤ j) (hL : 1 ≤ L) (φ : PeriodicCorrector m n p j)
    (Ψ : PeriodicCorrector m n p L) {B : Set (Vec n)} (hB : IsOpen B)
    (heq : EqOn Ψ.value φ.value B) :
    Ψ.gradient =ᵐ[volume.restrict B] φ.gradient := by
  have hentry : ∀ a i, ∀ᵐ x ∂volume.restrict B, Ψ.gradient x a i = φ.gradient x a i := by
    intro a i
    refine GClosure.Foundations.HasWeakPartialDerivOn.ae_eq hB
      ((Ψ.gradient_locallyIntegrable hL a i).locallyIntegrableOn B)
      ((φ.gradient_locallyIntegrable hj a i).locallyIntegrableOn B)
      (HasWeakPartialDerivOn.restrict hB (subset_univ B) (Ψ.hasWeakGradient a i)) ?_
    intro f hf hc hs
    rw [← HasWeakPartialDerivOn.restrict hB (subset_univ B) (φ.hasWeakGradient a i) f hf hc hs]
    exact setIntegral_congr_fun hB.measurableSet fun x hx => by simp only [heq hx]
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (hentry a)] with x hx
  ext a i
  exact hx a i

private lemma transplant {m n j L : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hj : 1 ≤ j) (hL : 1 ≤ L) (φ : PeriodicCorrector m n p j) {K : ℝ≥0}
    (hu : ∀ a, LipschitzWith K (fun x => φ.value x a)) {B : Set (Vec n)}
    (hB : IsOpen B) (hsub : B ⊆ cube n L)
    (hmargin : ∀ x ∈ B, (j : ℝ) ≤ Metric.infDist x (cube n L)ᶜ) :
    ∃ Ψ : PeriodicCorrector m n p L, Ψ.gradient =ᵐ[volume.restrict B] φ.gradient ∧
      ∀ x a i, |Ψ.gradient x a i| ≤ ((K + K : ℝ≥0) : ℝ) := by
  have hper : ∀ a, IsPeriodicOnSupercell j (fun x => φ.value x a) :=
    fun a x i => congrFun (φ.periodic_value x i) a
  choose v hv hv0 hvi using fun a => exists_clamped_map (L := L) hj (hper a) (hu a)
  let u : Vec n → Vec m := fun x a => periodizeSupercellN n L (v a) x
  have hup : IsPeriodicOnSupercell L u :=
    fun x i => funext fun a => isPeriodicOnSupercell_periodizeSupercellN hL (v a) x i
  obtain ⟨Ψ, hΨ, hd⟩ := periodic_lip_corrector p hL u hup (K + K)
    (fun a => lipschitz_periodize hL (hv a) (hv0 a))
  refine ⟨Ψ, gradients_agree hj hL φ Ψ hB ?_, hd⟩
  rw [hΨ]
  intro x hx
  funext a
  exact (periodizeSupercellN_eq_on_cube n L (v a) (hsub hx)).trans (hvi a x (hmargin x hx))

-- The translated cube consists, up to null sets, of k^n complete periods.
private def cutoffInterior (n j k : ℕ) : Set (Vec n) :=
  translateSet (intShiftVecN j (fun _ => 1)) (cube n ↑(j * k))

private lemma cutoff_geometry {n j k L : ℕ} (hn : 0 < n) (hu : j * k + 2 * j ≤ L) :
    IsOpen (cutoffInterior n j k) ∧ cutoffInterior n j k ⊆ cube n L ∧
    ∀ x ∈ cutoffInterior n j k, (j : ℝ) ≤ Metric.infDist x (cube n L)ᶜ := by
  have hb : (↑(j * k) : ℝ) + 2 * j ≤ L := by exact_mod_cast hu
  have hx : ∀ x ∈ cutoffInterior n j k, ∀ i, (j : ℝ) < x i ∧ x i < (L : ℝ) - j := by
    intro x h i
    have hi := (mem_translateSet_iff_sub_mem.mp h) i
    change x i - ((1 : ℤ) : ℝ) * j ∈ Ioo (0 : ℝ) ↑(j * k) at hi
    rw [Int.cast_one, one_mul] at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [cutoffInterior, ← preimage_addNeg_eq_translateSet]
    exact (isOpen_supercellOpen n ↑(j * k)).preimage (continuous_id.add continuous_const)
  · intro x h i
    obtain ⟨h₁, h₂⟩ := hx x h i
    exact ⟨lt_of_le_of_lt (Nat.cast_nonneg j) h₁, by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  · intro x h
    have hne : (cube n L)ᶜ.Nonempty :=
      ⟨0, fun hzero => (lt_irrefl (0 : ℝ)) (hzero ⟨0, hn⟩).1⟩
    apply (Metric.le_infDist hne).mpr
    intro y hy
    by_contra! hdist
    apply hy
    intro i
    have hxy := (dist_le_pi_dist x y i).trans_lt hdist
    rw [Real.dist_eq, abs_lt] at hxy
    obtain ⟨h₁, h₂⟩ := hx x h i
    exact ⟨by linarith [hxy.2], by linarith [hxy.1]⟩

private lemma cutoff_dimensions {j L : ℕ} (hj : 1 ≤ j) (hL : 4 * j ≤ L) :
    ∃ k : ℕ, 1 ≤ k ∧ j * k + 2 * j ≤ L ∧ L ≤ j * k + 3 * j := by
  have hN : 4 ≤ L / j := (Nat.le_div_iff_mul_le hj).mpr hL
  let k := L / j - 2
  have hk : k + 2 = L / j := by omega
  have ht := Nat.mod_add_div L j
  rw [← hk, Nat.mul_add] at ht
  have hr := Nat.mod_lt L hj
  exact ⟨k, by omega, by omega, by omega⟩

private lemma collar_fraction {n j k L : ℕ} (hL : 1 ≤ L) (hd : L ≤ j * k + 3 * j)
    (hB : MeasurableSet (cutoffInterior n j k)) (hsub : cutoffInterior n j k ⊆ cube n L) :
    (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ * volume (cube n L \ cutoffInterior n j k) ≤
      ENNReal.ofReal (3 * n * (j : ℝ) / L) := by
  have hv : volume (cutoffInterior n j k) = ENNReal.ofReal ((↑(j * k) : ℝ) ^ n) := by
    rw [cutoffInterior, ← preimage_addNeg_eq_translateSet, measure_preimage_add_right,
      volume_supercellOpen n (Nat.cast_nonneg (j * k)), ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  have hf : volume (cutoffInterior n j k) ≠ ⊤ := by rw [hv]; exact ENNReal.ofReal_ne_top
  have hl : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hp := pow_pos hl n
  rw [measure_sdiff hsub hB.nullMeasurableSet hf, hv, volume_supercellOpen n hl.le,
    ← ENNReal.ofReal_pow hl.le, ← ENNReal.ofReal_sub _ (pow_nonneg (Nat.cast_nonneg _) n),
    ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (inv_pos.mpr hp).le]
  apply ENNReal.ofReal_le_ofReal
  let s : ℝ := ↑(j * k)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hs' : (L : ℝ) ≤ s + 3 * j := by unfold s; exact_mod_cast hd
  have hb := one_add_mul_le_pow (a := s / L - 1) (by linarith [div_nonneg hs hl.le]) n
  rw [show 1 + (s / L - 1) = s / L by ring] at hb
  calc
    ((L : ℝ) ^ n)⁻¹ * ((L : ℝ) ^ n - s ^ n) = 1 - (s / L) ^ n := by
      rw [mul_sub, inv_mul_cancel₀ hp.ne', div_pow, div_eq_mul_inv, mul_comm _ (s ^ n)]
    _ ≤ (n : ℝ) * (((L : ℝ) - s) / L) := by
      rw [sub_div, div_self hl.ne']
      linarith
    _ ≤ (n : ℝ) * (3 * j / (L : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hl.le) (Nat.cast_nonneg n)
    _ = _ := by ring

private lemma cutoff_inner_mean {n j k L : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hle : j * k ≤ L) (F : Vec n → ℝ≥0∞)
    (hF : ∀ x (a : Fin n → ℤ), F (x + intShiftVecN j a) = F x) :
    (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ * (∫⁻ x in cutoffInterior n j k, F x) ≤
      (ENNReal.ofReal ((j : ℝ) ^ n))⁻¹ * (∫⁻ x in cube n j, F x) := by
  let b : Fin n → ℤ := fun _ => 1
  have ht : (∫⁻ x in cube n ↑(j * k), F (x + intShiftVecN j b)) =
      (∫⁻ x in cutoffInterior n j k, F x) :=
    (measurePreserving_addRight_restrict_translateSet (intShiftVecN j b)
      (cube n ↑(j * k))).lintegral_comp_emb
        (Homeomorph.addRight (intShiftVecN j b)).measurableEmbedding F
  simp_rw [hF] at ht
  have he := lintegral_unitCube_comp_smul_of_periodic (G := fun y => F ((j : ℝ) • y)) hk
    (by
      intro y a
      have hs : (j : ℝ) • latVec a = intShiftVecN j a := by
        ext i
        simp [mul_comm]
      change F ((j : ℝ) • (y + latVec a)) = F ((j : ℝ) • y)
      rw [smul_add, hs, hF])
  simp only [smul_smul, ← Nat.cast_mul] at he
  rw [lintegral_unitCube_comp_smul (Nat.mul_pos hj hk), lintegral_unitCube_comp_smul hj] at he
  rw [← ht, ← he]
  exact mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) n))) zero_le

private lemma cutoff_inner_energy {m n j k L : ℕ} {p : ℝ≥0∞} (g : PeriodicDensity m n)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hle : j * k ≤ L)
    (φ : PeriodicCorrector m n p j) (Ψ : PeriodicCorrector m n p L)
    (heq : Ψ.gradient =ᵐ[volume.restrict (cutoffInterior n j k)] φ.gradient) :
    (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ * integralEnergy g (cutoffInterior n j k) Ψ.gradient ≤
      supercellEnergy g j 0 φ := by
  have hi : integralEnergy g (cutoffInterior n j k) Ψ.gradient =
      integralEnergy g (cutoffInterior n j k) φ.gradient := by
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    simp only [hx]
  rw [hi]
  simp only [supercellEnergy, zero_add, integralEnergy]
  apply cutoff_inner_mean hj hk hle
  intro x a
  have hφ : IsPeriodicOnSupercell j φ.gradient := φ.periodic_gradient
  have ha : intShiftVecN j a = latVec (fun i => a i * (j : ℤ)) := by
    ext i
    simp
  change ENNReal.ofReal (g.toFun (x + intShiftVecN j a) (φ.gradient (x + intShiftVecN j a))) = _
  rw [hφ.add_intShiftVecN x a, ha, g.apply_add_latVec]

private lemma exists_density_bound (m n : ℕ) {p : ℝ≥0∞}
    (hp : 0 ≤ p.toReal) (β : ℝ) (K : ℝ≥0) :
    ∃ D : ℝ, 0 < D ∧ ∀ g : PeriodicDensity m n, HasUpperPGrowth g p β →
      ∀ (U : Set (Vec n)) (G : Vec n → Mat m n), (∀ x a i, |G x a i| ≤ K) →
        integralEnergy g U G ≤ ENNReal.ofReal D * volume U := by
  let R : ℝ := m * (n * (K : ℝ))
  have hr : 0 ≤ R := by unfold R; positivity
  let D := (|β| + 1) * (1 + R ^ p.toReal)
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro g hg U G hG
  have hnorm : ∀ x, frobeniusNorm (G x) ≤ R := by
    intro x
    calc
      _ ≤ ∑ a : Fin m, ∑ i : Fin n, |G x a i| := frobeniusNorm_le_sum_abs _
      _ ≤ ∑ _a : Fin m, ∑ _i : Fin n, (K : ℝ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hG x a i
      _ = R := by simp [R]
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hg] with x hx
  apply ENNReal.ofReal_le_ofReal
  refine (hx (G x)).trans ?_
  have hβ : β ≤ |β| + 1 := (le_abs_self β).trans (le_add_of_nonneg_right zero_le_one)
  exact mul_le_mul hβ (add_le_add le_rfl (Real.rpow_le_rpow (frobeniusNorm_nonneg _)
    (hnorm x) hp)) (add_nonneg zero_le_one (Real.rpow_nonneg (frobeniusNorm_nonneg _) _))
    (by positivity)

private lemma collar_energy {m n j k L : ℕ} (hL : 1 ≤ L) (hd : L ≤ j * k + 3 * j)
    (hB : MeasurableSet (cutoffInterior n j k)) (hsub : cutoffInterior n j k ⊆ cube n L)
    {g : PeriodicDensity m n} {G : Vec n → Mat m n} {D : ℝ} (hD : 0 < D)
    (hcost : integralEnergy g (cube n L \ cutoffInterior n j k) G ≤
      ENNReal.ofReal D * volume (cube n L \ cutoffInterior n j k)) :
    (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ * integralEnergy g (cube n L \ cutoffInterior n j k) G ≤
      ENNReal.ofReal (D * (3 * n) * j / L) := by
  refine (mul_le_mul_of_nonneg_left hcost zero_le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (collar_fraction hL hd hB hsub) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul hD.le]
  congr 1
  ring

private lemma split_supercell {m n L : ℕ} {p : ℝ≥0∞}
    (g : PeriodicDensity m n) (Ψ : PeriodicCorrector m n p L)
    {B : Set (Vec n)} (hB : MeasurableSet B) (hsub : B ⊆ cube n L) :
    supercellEnergy g L 0 Ψ =
      (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ * integralEnergy g B Ψ.gradient +
      (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ * integralEnergy g (cube n L \ B) Ψ.gradient := by
  simp only [supercellEnergy, zero_add, integralEnergy]
  rw [← lintegral_inter_add_sdiff _ (cube n L) hB, inter_eq_right.mpr hsub, mul_add]

/-- **Cut-off step of Corollary 7.1.** For `n > 0`, `1 ≤ p < ∞` and `j ≥ 1`, transplant a
`j`-periodic corrector with Lipschitz constant and gradient entries bounded by `M` into any
cell of side `L ≥ 4j` at a cost of at most `C j / L` in mean energy. The constant `C` depends
only on the dimensions, the exponent, the upper growth constant and `M`. -/
theorem exists_cutoff_constant {m n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (β₃ M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : PeriodicDensity m n, HasUpperPGrowth g p β₃ →
      ∀ j : ℕ, 1 ≤ j → ∀ φ : PeriodicCorrector m n p j,
        (∀ x y a, |φ.value x a - φ.value y a| ≤ M * ‖x - y‖) →
        (∀ x a i, |φ.gradient x a i| ≤ M) →
        ∀ L : ℕ, 4 * j ≤ L →
          cellEnergy p g L 0 ≤ supercellEnergy g j 0 φ + ENNReal.ofReal (C * j / L) := by
  let K := M.toNNReal
  have hp := (ENNReal.toReal_pos_iff_ne_top p).mpr hp_top
  obtain ⟨D, hD, hbound⟩ := exists_density_bound m n hp.le β₃ (K + K)
  refine ⟨D * (3 * n), by positivity, ?_⟩
  intro g hg j hj φ hφ _hgrad L hL
  have hL' : 1 ≤ L := by omega
  have hlip : ∀ a, LipschitzWith K (fun x => φ.value x a) := by
    intro a
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact (hφ x y a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) (norm_nonneg _))
  obtain ⟨k, hk, hu, hd⟩ := cutoff_dimensions hj hL
  obtain ⟨hB, hsub, hmargin⟩ := cutoff_geometry hn hu
  obtain ⟨Ψ, heq, hΨ⟩ := transplant hj hL' φ hlip hB hsub hmargin
  refine (cellEnergy_le_competitor g L 0 Ψ).trans ?_
  rw [split_supercell g Ψ hB.measurableSet hsub]
  exact add_le_add (cutoff_inner_energy g hj hk (by omega) φ Ψ heq)
    (collar_energy hL' hd hB.measurableSet hsub hD (hbound g hg _ Ψ.gradient hΨ))

end GClosure.Homogenization.Variational
