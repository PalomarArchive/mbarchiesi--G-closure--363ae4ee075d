module

public import GClosure.Example.EdgeEstimate
public import GClosure.Example.TriangleRigidity
public import GClosure.Example.GeometricRigidity
public import GClosure.Example.Density

@[expose] public section

/-!
# Section 8: the chain argument (Lemma 8.3 and the non-existence part of Lemma 8.1)

## Inputs (all in imported files)

* `exists_triangleClose_of_triangleRigidity` (K1, `TriangleRigidity.lean`): from
  `TriangleRigidity K`, on every triangle a unit `ρ` with
  `TriangleClose G k h s ρ (ENNReal.ofReal (4 * matNorm (twoPhaseP s) ^ 2) * K * triEnergy k h s G)`.
* `exists_edge_constant` (K2, `EdgeEstimate.lean`): `|ρ - σ|² ≤ C_e (ε + η)` across a
  diagonal edge (`(k,h)+T_-` to `(k,h)+T_+`) and across a vertical edge (`(k,h)+T_+` to
  `(k+1,h)+T_-`).
* `norm_one_sub_zC_pow_sq_le_telescope` (K4, `Arithmetic.lean`): unit `ρ_0, …, ρ_{2L}` with
  `ρ_{2L} = ρ_0 (z^L)⁻¹` satisfy `|1 - z^L|² ≤ 2L Σ_{i<2L} |ρ_{i+1} - ρ_i|²`.
* `triangleRigidity_top`, `exists_triangleRigidity_of_geometricRigidity` (K0,
  `ExactRigidity.lean`); `isPeriodicGradientField_of_corrector` (`TriangleRigidity.lean`);
  `sixteen_mul_sq_mul_twoPhaseRate_le`, `zC_pow_ne_one`, `disjoint_triangle`,
  `measurableSet_triangle`, `triangle_subset_supercellOpen`, `mem_triangle_add_int`
  (`Arithmetic.lean`); `twoPhaseDensity_eq_of_mem_triangle` (`Density.lean`).

## Proof routes

* **K3 (shift).** `x ∈ triangle (k + L) h s ↔ x - L e₁ ∈ triangle k h s`
  (`mem_triangle_add_int`), `G (x + L e₁) = G x`, and Lebesgue measure is translation
  invariant; lower Lebesgue integrals need no measurability for this. For `TriangleClose`:
  `ρ (z^L)⁻¹ z^(k+L+h) = ρ z^(k+h)` since `z ≠ 0`.
* **K5.** The `2L²` triangles with `0 ≤ k, h < L` are pairwise disjoint measurable subsets
  of `(0,L)²`, and on `triangle k h s` the density is `twoPhaseW s`.
* **K6.** Fix a row `h < L`. Chain: `T_{2j} = (j,h) + T_-`, `T_{2j+1} = (j,h) + T_+` for
  `j < L`, and `T_{2L} = (L,h) + T_-`. Take `ρ_i` from K1 for `i < 2L` with
  `ε_i = c K E_{T_i}`, `c = ENNReal.ofReal (4 max_s |P_s|²)`, and `ρ_{2L} = ρ_0 (z^L)⁻¹`, which
  is admissible on `T_{2L}` with the same `ε_0` by K3. K2 gives
  `|ρ_{i+1} - ρ_i|² ≤ C_e (ε_i + ε_{i+1})` (diagonal for even `i`, vertical for odd `i`), K4
  gives `|1 - z^L|² ≤ 2L C_e Σ_{i<2L} (ε_i + ε_{i+1}) = 4L C_e c K Σ_{T in row h} E_T`.
  Summing over the `L` rows and using K5: `L |1 - z^L|² ≤ 4L C_e c K ∫_{(0,L)²} f(x,G)`;
  cancel `L` (finite and nonzero). All of this is in `ℝ≥0∞` and is monotone, so no case
  distinction on `K = ⊤` is needed (`⊤ * 0 = 0`).
* **R8.3.** `GeometricRigidity` gives `TriangleRigidity (ENNReal.ofReal K₀)`; K6 and
  `16 L² a_L ≤ |1 - z^L|²` give the bound with `c = 16 / (C₁ K₀)`.
* **Z8.1.** `TriangleRigidity ⊤` holds with no assumed result; if the energy were `0`, K6
  would give `|1 - z^L|² ≤ C₁ * ⊤ * 0 = 0`, against `z^L ≠ 1`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

private lemma lintegral_triangle_add_period {L : ℕ} {G : Vec 2 → Mat 2 2}
    (hper : IsPeriodicOnSupercell L G) (k h : ℤ) (s : Fin 2) (F : Mat 2 2 → ℝ≥0∞) :
    ∫⁻ x in triangle (k + L) h s, F (G x) = ∫⁻ x in triangle k h s, F (G x) := by
  let v : Vec 2 := Pi.single 0 (L : ℝ)
  have hv : v = ![(L : ℝ), 0] := by
    funext i
    fin_cases i <;> simp [v]
  have hpre : (fun x => x + v) ⁻¹' triangle (k + L) h s = triangle k h s := by
    ext x
    rw [Set.mem_preimage, hv]
    simpa using (mem_triangle_add_int (x := x) (k := k) (h := h) (s := s) L 0)
  rw [← (measurePreserving_add_right volume v).setLIntegral_comp_preimage_emb
    (Homeomorph.addRight v).measurableEmbedding (fun x => F (G x)) _,
    hpre]
  exact lintegral_congr fun x => congrArg F (hper x 0)

/-- **K3.** The energy of a triangle is invariant under the horizontal shift by the
period. -/
theorem triEnergy_add_period {L : ℕ} {G : Vec 2 → Mat 2 2} (hper : IsPeriodicOnSupercell L G)
    (k h : ℤ) (s : Fin 2) : triEnergy (k + L) h s G = triEnergy k h s G := by
  exact lintegral_triangle_add_period hper k h s (fun A => ENNReal.ofReal (twoPhaseW s A))

/-- **K3.** If `ρ` is admissible on `(k,h) + T_s` with error `ε`, then `ρ z^{-L}` is
admissible on the shifted triangle `(k+L,h) + T_s` with the same error. -/
theorem TriangleClose.add_period {L : ℕ} {G : Vec 2 → Mat 2 2}
    (hper : IsPeriodicOnSupercell L G) {k h : ℤ} {s : Fin 2} {ρ : ℂ} {ε : ℝ≥0∞}
    (hc : TriangleClose G k h s ρ ε) : TriangleClose G (k + L) h s (ρ * (zC ^ L)⁻¹) ε := by
  refine ⟨by rw [norm_mul, norm_inv, norm_pow, zC_norm, one_pow, inv_one, mul_one, hc.1], ?_⟩
  have hz : zC ≠ 0 := norm_ne_zero_iff.mp (by rw [zC_norm]; exact one_ne_zero)
  have hrot : ρ * (zC ^ L)⁻¹ * zC ^ (k + L + h) = ρ * zC ^ (k + h) := by
    rw [show k + (L : ℤ) + h = L + (k + h) by omega, zpow_add₀ hz, zpow_natCast,
      mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero L hz)]
  rw [hrot, lintegral_triangle_add_period hper k h s
    (fun A => ENNReal.ofReal (matNorm (A - rotC (ρ * zC ^ (k + h)) * twoPhaseP s) ^ 2))]
  exact hc.2

/-- **K5.** The energies of the `2L²` triangles of `(0,L)²` add up to at most the energy on
`(0,L)²`. -/
theorem sum_triEnergy_le (L : ℕ) (G : Vec 2 → Mat 2 2) :
    ∑ k ∈ Finset.range L, ∑ h ∈ Finset.range L, ∑ s : Fin 2,
        triEnergy (k : ℤ) (h : ℤ) s G ≤
      integralFunctional twoPhaseDensity (supercellOpen 2 L) G := by
  let I := Finset.range L ×ˢ Finset.range L ×ˢ (Finset.univ : Finset (Fin 2))
  let T : ℕ × ℕ × Fin 2 → Set (Vec 2) := fun i => triangle i.1 i.2.1 i.2.2
  have hd : Set.PairwiseDisjoint (↑I) T := by
    rintro ⟨k, h, s⟩ _ ⟨k', h', s'⟩ _ hne
    change Disjoint (triangle k h s) (triangle k' h' s')
    apply disjoint_triangle
    simpa using hne
  have hm : ∀ i ∈ I, MeasurableSet (T i) := fun i _ => measurableSet_triangle _ _ _
  have he (k h : ℤ) (s : Fin 2) : triEnergy k h s G =
      ∫⁻ x in triangle k h s, ENNReal.ofReal (twoPhaseDensity x (G x)) := by
    apply setLIntegral_congr_fun (measurableSet_triangle k h s)
    intro x hx
    exact congrArg ENNReal.ofReal (twoPhaseDensity_eq_of_mem_triangle hx (G x)).symm
  calc
    _ = ∫⁻ x in ⋃ i ∈ I, T i, ENNReal.ofReal (twoPhaseDensity x (G x)) := by
      rw [lintegral_biUnion_finset hd hm]
      simp only [I, Finset.sum_product, T, he]
    _ ≤ _ := by
      apply lintegral_mono_set
      apply iUnion₂_subset
      rintro ⟨k, h, s⟩ hi
      simp only [I, Finset.mem_product, Finset.mem_range] at hi
      apply triangle_subset_supercellOpen (k := (k : ℤ)) (h := (h : ℤ)) <;> omega

private lemma sum_range_pairs (f : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i =
      ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ f,
      Finset.sum_range_succ f, ih, Finset.sum_range_succ _ n, add_assoc]

private lemma sum_range_shift {n : ℕ} (f : ℕ → ℝ≥0∞) (hf : f n = f 0) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.range n, f j := by
  cases n with
  | zero => simp
  | succ n => rw [Finset.sum_range_succ _ n, Finset.sum_range_succ' f n, hf]

-- Interleave the two phases so each pair of successive edges consists of a diagonal
-- and a vertical edge. The shifted sum counts the first triangle again at the end.
private lemma row_telescope (L : ℕ) (a b : ℕ → ℂ) (ha : ∀ j, ‖a j‖ = 1)
    (hb : ∀ j, ‖b j‖ = 1) (hend : a L = a 0 * (zC ^ L)⁻¹)
    (E : ℕ → Fin 2 → ℝ≥0∞) (C D : ℝ≥0∞) (hE : E L 1 = E 0 1)
    (hdiag : ∀ j, ENNReal.ofReal (‖a j - b j‖ ^ 2) ≤ C * (D * E j 1 + D * E j 0))
    (hvert : ∀ j, ENNReal.ofReal (‖b j - a (j + 1)‖ ^ 2) ≤
      C * (D * E j 0 + D * E (j + 1) 1)) :
    ENNReal.ofReal (‖1 - zC ^ L‖ ^ 2) ≤
      (L : ℝ≥0∞) * (4 * C * D) * ∑ j ∈ Finset.range L, ∑ s, E j s := by
  let ρ : ℕ → ℂ := fun i => if i % 2 = 0 then a (i / 2) else b (i / 2)
  have heven (j : ℕ) : ρ (2 * j) = a j := by
    unfold ρ
    rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]
  have hodd (j : ℕ) : ρ (2 * j + 1) = b j := by
    unfold ρ
    rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
  have hu (i : ℕ) : ‖ρ i‖ = 1 := by
    unfold ρ
    split
    · exact ha _
    · exact hb _
  have he : ρ (2 * L) = ρ 0 * (zC ^ L)⁻¹ := by
    rw [heven, hend, show ρ 0 = a 0 from heven 0]
  have ht := ENNReal.ofReal_le_ofReal (norm_one_sub_zC_pow_sq_le_telescope L ρ hu he)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), sum_range_pairs] at ht
  refine ht.trans ?_
  calc
    _ ≤ 2 * L * ∑ j ∈ Finset.range L,
        (C * (D * E j 1 + D * E j 0) + C * (D * E j 0 + D * E (j + 1) 1)) := by
      apply mul_le_mul_right
      refine Finset.sum_le_sum fun j _ => ?_
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, heven, heven, hodd,
        norm_sub_rev (b j) (a j), norm_sub_rev (a (j + 1)) (b j)]
      exact add_le_add (hdiag j) (hvert j)
    _ = _ := by
      simp only [Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_range_shift (fun j => E j 1) hE]
      ring

private lemma exists_row_constant :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ K : ℝ≥0∞, TriangleRigidity K → ∀ L : ℕ, 1 ≤ L →
      ∀ (u : Vec 2 → Vec 2) (G : Vec 2 → Mat 2 2), IsPeriodicGradientField L u G → ∀ h : ℤ,
        ENNReal.ofReal (‖1 - zC ^ L‖ ^ 2) ≤
          (L : ℝ≥0∞) * (ENNReal.ofReal C₁ * K) *
            ∑ j ∈ Finset.range L, ∑ s : Fin 2, triEnergy j h s G := by
  obtain ⟨C, hC, hedge⟩ := exists_edge_constant
  let B := 1 + 4 * matNorm (twoPhaseP 0) ^ 2 + 4 * matNorm (twoPhaseP 1) ^ 2
  have hB : 0 < B := by unfold B; positivity
  have hbound (s : Fin 2) : 4 * matNorm (twoPhaseP s) ^ 2 ≤ B := by
    fin_cases s
    · change 4 * matNorm (twoPhaseP 0) ^ 2 ≤ B
      unfold B
      linarith [sq_nonneg (matNorm (twoPhaseP 1))]
    · change 4 * matNorm (twoPhaseP 1) ^ 2 ≤ B
      unfold B
      linarith [sq_nonneg (matNorm (twoPhaseP 0))]
  refine ⟨4 * C * B, by positivity, ?_⟩
  intro K hK L hL u G hG h
  let D := ENNReal.ofReal B * K
  have hclose (j : ℕ) (s : Fin 2) :
      ∃ ρ : ℂ, TriangleClose G j h s ρ (D * triEnergy j h s G) := by
    obtain ⟨ρ, hc⟩ := exists_triangleClose_of_triangleRigidity hK hG j h s
    exact ⟨ρ, hc.1, hc.2.trans (mul_le_mul_left
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbound s)) K) _)⟩
  choose r hr using hclose
  -- At the far end of the row use the translate of the initial rotation.
  let a : ℕ → ℂ := fun j => if j = L then r 0 1 * (zC ^ L)⁻¹ else r j 1
  have hE : triEnergy L h 1 G = triEnergy 0 h 1 G := by
    simpa using triEnergy_add_period hG.periodic 0 h 1
  have ha (j : ℕ) : TriangleClose G j h 1 (a j) (D * triEnergy j h 1 G) := by
    by_cases hj : j = L
    · subst j
      rw [hE]
      simpa [a] using (hr 0 1).add_period hG.periodic
    · simpa only [a, ite_eq_right hj] using hr j 1
  have hend : a L = a 0 * (zC ^ L)⁻¹ := by simp [a, show 0 ≠ L by omega]
  have hscale : ENNReal.ofReal (4 * C * B) * K = 4 * ENNReal.ofReal C * D := by
    unfold D
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, mul_assoc (4 * ENNReal.ofReal C)]
  rw [hscale]
  refine row_telescope L a (fun j => r j 0) (fun j => (ha j).1) (fun j => (hr j 0).1)
    hend (fun j s => triEnergy j h s G) (ENNReal.ofReal C) D hE ?_ ?_
  · intro j
    exact (hedge L u G hG j h _ _ _ _).1 (ha j) (hr j 0)
  · intro j
    have hnext := ha (j + 1)
    simp only [Nat.cast_add_one] at hnext ⊢
    exact (hedge L u G hG j h _ _ _ _).2 (hr j 0) hnext

/-- **K6.** Rigidity on the reference triangle with constant `K ∈ [0,∞]` gives
`|1 - z^L|² ≤ C₁ K ∫_{(0,L)²} f(x, G)` for every `L`-periodic gradient field, with `C₁`
independent of `K`, `L` and the field. -/
theorem exists_chain_constant :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ K : ℝ≥0∞, TriangleRigidity K → ∀ L : ℕ, 1 ≤ L →
      ∀ (u : Vec 2 → Vec 2) (G : Vec 2 → Mat 2 2), IsPeriodicGradientField L u G →
        ENNReal.ofReal (‖1 - zC ^ L‖ ^ 2) ≤
          ENNReal.ofReal C₁ * K * integralFunctional twoPhaseDensity (supercellOpen 2 L) G := by
  obtain ⟨C, hC, hrow⟩ := exists_row_constant
  refine ⟨C, hC, ?_⟩
  intro K hK L hL u G hG
  have hsum := Finset.sum_le_sum (s := Finset.range L) fun h _ => hrow K hK L hL u G hG h
  have hL0 : (L : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_comm, mul_assoc (L : ℝ≥0∞) (ENNReal.ofReal C * K),
    ENNReal.mul_le_mul_iff_right hL0 (ENNReal.natCast_ne_top L)] at hsum
  exact hsum.trans (mul_le_mul_right (sum_triEnergy_le L G) _)

/-- **Lemma 8.3.** The mean energy of every competitor on
`LQ` is at least `c dist(√2 L, ℤ)² / L²`. -/
theorem exists_competitor_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L → ∀ (ξ : Mat 2 2) (φ : PeriodicSobolevCorrector 2 2 4 L),
      ENNReal.ofReal (c * twoPhaseRate L) ≤ (ENNReal.ofReal ((L : ℝ) ^ 2))⁻¹ *
        integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ + φ.val.2 x) := by
  obtain ⟨K, hK, hr⟩ := exists_triangleRigidity_of_geometricRigidity geometricRigidity
  obtain ⟨C, hC, hc⟩ := exists_chain_constant
  refine ⟨16 / (C * K), by positivity, ?_⟩
  intro L hL ξ φ
  have h := hc _ hr L hL _ _ (isPeriodicGradientField_of_corrector ξ φ)
  rw [← ENNReal.ofReal_mul hC.le] at h
  have hCK := mul_pos hC hK
  have hsq : 0 < (L : ℝ) ^ 2 := pow_pos (by exact_mod_cast hL) 2
  have h0 := (ENNReal.ofReal_pos.mpr hsq).ne'
  apply (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).mp
  rw [ENNReal.mul_inv_cancel_left h0 ENNReal.ofReal_ne_top]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hCK).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hsq.le, ← ENNReal.ofReal_mul hCK.le,
    mul_left_comm (C * K), ← mul_assoc (C * K), mul_div_cancel₀ _ hCK.ne',
    ← mul_assoc, mul_comm ((L : ℝ) ^ 2) (16 : ℝ)]
  exact (ENNReal.ofReal_le_ofReal (sixteen_mul_sq_mul_twoPhaseRate_le hL)).trans h

/-- **The lower bound in (1.3).** -/
theorem exists_twoPhaseGap_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L → ENNReal.ofReal (c * twoPhaseRate L) ≤ twoPhaseGap L := by
  obtain ⟨c, hc, h⟩ := exists_competitor_lower_bound
  refine ⟨c, hc, ?_⟩
  intro L hL
  unfold twoPhaseGap cellEnergy
  exact le_iInf fun ξ => le_iInf fun φ => h L hL ξ φ

/-- **Lemma 8.1, non-existence of zero-energy competitors**, with no assumed result: no
affine-periodic map on `LQ` has zero energy. -/
theorem integralFunctional_twoPhaseDensity_ne_zero {L : ℕ} (hL : 1 ≤ L) (ξ : Mat 2 2)
    (φ : PeriodicSobolevCorrector 2 2 4 L) :
    integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ + φ.val.2 x) ≠ 0 := by
  intro h0
  obtain ⟨C, _, hc⟩ := exists_chain_constant
  have h := hc ⊤ triangleRigidity_top L hL _ _ (isPeriodicGradientField_of_corrector ξ φ)
  rw [h0, mul_zero] at h
  exact (not_lt_of_ge h) (ENNReal.ofReal_pos.mpr
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (zC_pow_ne_one hL).symm)) 2))

end GClosure.Example
