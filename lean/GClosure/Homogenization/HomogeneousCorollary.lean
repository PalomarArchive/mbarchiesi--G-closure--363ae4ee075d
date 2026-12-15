module

public import GClosure.Homogenization.HomogeneousScaling
public import GClosure.Homogenization.WeakConvergenceCriterion

@[expose] public section

/-!
# Corollary 2.2: homogeneous effective density

If, under the hypotheses of Theorem 2.1, the Γ-limit density is independent of `x`,
`f(x, A) = W(A)`, then `(fSeq k)_hom(ξ) → W(ξ)` (`cor:homogeneous` in `G_closure.tex`).

* `functional_le_of_tendsto_of_forall_functional_le`: the Γ-limit functional is lower
  semicontinuous along strongly `Lᵖ`-convergent sequences of bounded energy (diagonal argument
  with Lemma 5.2 and the weak convergence criterion).
* `cellEnergy_eq_of_homogeneous`, `homogenizedEnergy_eq_of_homogeneous`: for a homogeneous
  Γ-limit, `c_L(f, ξ) = f_hom(ξ) = W(ξ)`.
* `homogenization_continuity_homogeneous`: Corollary 2.2.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Homogenization.Variational

/-! ## 1. Auxiliary estimates -/

lemma abs_entry_le_frobeniusNorm {m n : ℕ} (A : Mat m n) (a : Fin m) (i : Fin n) :
    |A a i| ≤ frobeniusNorm A := by
  unfold frobeniusNorm
  rw [← Real.sqrt_sq (abs_nonneg (A a i)), sq_abs]
  apply Real.sqrt_le_sqrt
  have h1 : (A a i) ^ 2 ≤ ∑ j : Fin n, (A a j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact h1.trans (Finset.single_le_sum (fun b _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a))

/-- Coercivity gives a uniform `Lᵖ` bound on every gradient entry in terms of the energy. -/
lemma integral_abs_grad_rpow_le_of_functional_le {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {g : PeriodicDensity m n} {α₁ α₂ α₃ : ℝ} (hg : HasPGrowth g p α₁ α₂ α₃)
    (v : SobolevMap m n (cube n 1) p) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hvB : functional g (cube n 1) v ≤ B) (a : Fin m) (i : Fin n) :
    ∫ x in cube n 1, |(v a).grad x i| ^ p.toReal ≤ (B.toReal + α₂) / α₁ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hP : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hα₁ := hg.alpha1_pos
  have hα₂ := hg.alpha2_pos
  have hint : Integrable (fun x => |(v a).grad x i| ^ p.toReal) (volume.restrict (cube n 1)) := by
    simpa [Real.norm_eq_abs] using ((v a).gradMemLp i).integrable_norm_rpow hp0 hp_top
  set I := ∫ x in cube n 1, |(v a).grad x i| ^ p.toReal with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hkey : ENNReal.ofReal (α₁ * I) ≤ ENNReal.ofReal (B.toReal + α₂) := by
    rw [hI, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul α₁)
      (ae_of_all _ fun x => mul_nonneg hα₁.le (Real.rpow_nonneg (abs_nonneg _) _))]
    calc ∫⁻ x in cube n 1, ENNReal.ofReal (α₁ * |(v a).grad x i| ^ p.toReal)
        ≤ ∫⁻ x in cube n 1, (ENNReal.ofReal (g.toFun x (v.gradient x)) + ENNReal.ofReal α₂) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae hg.lower] with x hx
          refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
          have h1 : |(v a).grad x i| ^ p.toReal ≤ frobeniusNorm (v.gradient x) ^ p.toReal :=
            Real.rpow_le_rpow (abs_nonneg _)
              (abs_entry_le_frobeniusNorm (v.gradient x) a i) hP
          have h2 := hx (v.gradient x)
          nlinarith
      _ = functional g (cube n 1) v + ENNReal.ofReal α₂ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const,
            volume_unitCube_eq_one, mul_one]
          rfl
      _ ≤ B + ENNReal.ofReal α₂ := by gcongr
      _ = ENNReal.ofReal (B.toReal + α₂) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hα₂.le, ENNReal.ofReal_toReal hB]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hkey
  rw [le_div_iff₀ hα₁]
  linarith

/-- The triangle inequality for `∫_Q |·|^p`, with constant `2^p`. -/
lemma integral_abs_sub_rpow_le_add {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (w v u : W1pFunction (cube n 1) p) :
    ∫ x in cube n 1, |w.toFun x - u.toFun x| ^ p.toReal ≤
      (2 : ℝ) ^ p.toReal * ((∫ x in cube n 1, |w.toFun x - v.toFun x| ^ p.toReal) +
        ∫ x in cube n 1, |v.toFun x - u.toFun x| ^ p.toReal) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hP : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hi : ∀ g h : W1pFunction (cube n 1) p,
      Integrable (fun x => |g.toFun x - h.toFun x| ^ p.toReal) (volume.restrict (cube n 1)) :=
    fun g h => by
      simpa [Real.norm_eq_abs] using (g.memLp.sub h.memLp).integrable_norm_rpow hp0 hp_top
  rw [← integral_add (hi w v) (hi v u), ← integral_const_mul]
  refine integral_mono (hi w u) (((hi w v).add (hi v u)).const_mul _) fun x => ?_
  have htri : |w.toFun x - u.toFun x| ≤ |w.toFun x - v.toFun x| + |v.toFun x - u.toFun x| :=
    abs_sub_le _ _ _
  exact (Real.rpow_le_rpow (abs_nonneg _) htri hP).trans
    (add_rpow_le_two_rpow_mul_add (abs_nonneg _) (abs_nonneg _) hP)

/-! ## 2. Lower semicontinuity of the Γ-limit along strongly convergent sequences -/

/-- **Lower semicontinuity of the Γ-limit under strong `Lᵖ` convergence.** If `uSeq N → u`
strongly in `Lᵖ(Q)` and `F(uSeq N) ≤ E` for all `N`, then `F(u) ≤ E`, where `F` is the
Γ-limit of the functionals of densities in the growth class `𝓕(α, p, Q)`.
(Diagonal argument: Lemma 5.2 gives recovery sequences of `uSeq N` converging strongly; a
diagonal subsequence has bounded energy, hence converges weakly to `u`, and the Γ-liminf
inequality concludes.) -/
theorem functional_le_of_tendsto_of_forall_functional_le {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {α₁ α₂ α₃ : ℝ}
    (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) (hΓ : SequentialGammaConverges p fSeq f)
    {u : SobolevMap m n (cube n 1) p} {uSeq : ℕ → SobolevMap m n (cube n 1) p}
    (hconv : ∀ a, Tendsto (fun N => ∫ x in cube n 1,
      |(uSeq N a).toFun x - (u a).toFun x| ^ p.toReal) atTop (𝓝 0))
    {E : ℝ≥0∞} (hE : ∀ N, functional f (cube n 1) (uSeq N) ≤ E) :
    functional f (cube n 1) u ≤ E := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hEtop => ?_
  have hε' : (0 : ℝ) < ε := hε
  rw [← ENNReal.ofReal_coe_nnreal]
  set B := E + ENNReal.ofReal (ε : ℝ) with hBdef
  have hB : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hEtop.ne, ENNReal.ofReal_ne_top⟩
  -- Lemma 5.2 applied to every `uSeq N`
  have hrec := fun N => exists_boundary_modified_recovery_strong hp_top hf hΓ (uSeq N) hε'
  choose δ _ _ w _ _ hw_en hw_conv using hrec
  -- diagonal extraction
  have hev : ∀ N, ∀ᶠ k in atTop, functional (fSeq k) (cube n 1) (w N k) ≤ B ∧
      ∀ a, ∫ x in cube n 1, |(w N k a).toFun x - (uSeq N a).toFun x| ^ p.toReal ≤
        1 / ((N : ℝ) + 1) := by
    intro N
    refine (hw_en N).mono (fun k hk => hk.trans (add_le_add_left (hE N) _)) |>.and ?_
    rw [Filter.eventually_all]
    intro a
    exact ((hw_conv N a).eventually (ge_mem_nhds (by positivity)))
  obtain ⟨κ, hκ, hκP⟩ := Filter.extraction_forall_of_eventually hev
  set v : ℕ → SobolevMap m n (cube n 1) p := fun N => w N (κ N) with hvdef
  -- strong convergence of the diagonal sequence
  have hvconv : ∀ a, Tendsto (fun N => ∫ x in cube n 1,
      |(v N a).toFun x - (u a).toFun x| ^ p.toReal) atTop (𝓝 0) := by
    intro a
    have hupper : Tendsto (fun N : ℕ => (2 : ℝ) ^ p.toReal * (1 / ((N : ℝ) + 1) +
        ∫ x in cube n 1, |(uSeq N a).toFun x - (u a).toFun x| ^ p.toReal)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat.add (hconv a)).const_mul
        ((2 : ℝ) ^ p.toReal)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun N => integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) fun N => ?_
    refine (integral_abs_sub_rpow_le_add hp_top (v N a) (uSeq N a) (u a)).trans ?_
    gcongr
    exact (hκP N).2 a
  -- bounded gradients, hence weak convergence
  have hgrad : ∀ N a i, ∫ x in cube n 1, |(v N a).grad x i| ^ p.toReal ≤
      (B.toReal + α₂) / α₁ := fun N a i =>
    integral_abs_grad_rpow_le_of_functional_le hp_top (hf (κ N)) (v N) hB (hκP N).1 a i
  have hweak : WeaklyConverges v u :=
    weaklyConverges_of_tendsto_value_of_bounded_grad hp hp_top hvconv hgrad
  calc functional f (cube n 1) u
      ≤ Filter.liminf (fun N => functional (fSeq (κ N)) (cube n 1) (v N)) atTop :=
        hΓ.liminf u v κ hκ hweak
    _ ≤ B := Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun N => (hκP N).1)

/-! ## 3. Cell and homogenized energies of a homogeneous Γ-limit -/

/-- For a homogeneous Γ-limit `f(x, A) = W(A)` of densities in `𝓕(α, p, Q)`, every
supercell energy equals `W(ξ)`: `c_L(f, ξ) = W(ξ)` for `L ≥ 1`. -/
theorem cellEnergy_eq_of_homogeneous {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {α₁ α₂ α₃ : ℝ}
    (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) (hΓ : SequentialGammaConverges p fSeq f)
    {W : Mat m n → ℝ} (hW : ∀ x A, f.toFun x A = W A)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) : cellEnergy p f L ξ = ENNReal.ofReal (W ξ) := by
  apply le_antisymm
  · have hV : ENNReal.ofReal ((L : ℝ) ^ n) ≠ 0 := by
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      exact pow_pos (Nat.cast_pos.mpr (by omega)) n
    refine (cellEnergy_le_zero_corrector p f L ξ).trans (le_of_eq ?_)
    unfold integralEnergy
    simp only [hW]
    rw [setLIntegral_const, GClosure.Foundations.volume_supercellOpen n (Nat.cast_nonneg L),
      ← ENNReal.ofReal_pow (Nat.cast_nonneg L), mul_left_comm,
      ENNReal.inv_mul_cancel hV ENNReal.ofReal_ne_top, mul_one]
  · refine le_iInf fun φ => ?_
    obtain ⟨uN, hen, hconv⟩ := exists_rescaled_competitors' hp_top f hW hL ξ φ
    rw [← functional_affineSobolevMap p f hW ξ]
    exact functional_le_of_tendsto_of_forall_functional_le hp hp_top hf hΓ hconv
      (fun N => (hen N).le)

/-- For a homogeneous Γ-limit `f(x, A) = W(A)` of densities in `𝓕(α, p, Q)`,
`f_hom(ξ) = W(ξ)`. -/
theorem homogenizedEnergy_eq_of_homogeneous {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {α₁ α₂ α₃ : ℝ}
    (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) (hΓ : SequentialGammaConverges p fSeq f)
    {W : Mat m n → ℝ} (hW : ∀ x A, f.toFun x A = W A) (ξ : Mat m n) :
    homogenizedEnergy p f ξ = ENNReal.ofReal (W ξ) := by
  apply le_antisymm
  · exact (homogenizedEnergy_le_cellEnergy f le_rfl ξ).trans
      (cellEnergy_eq_of_homogeneous hp hp_top hf hΓ hW le_rfl ξ).le
  · exact le_iInf fun L => (cellEnergy_eq_of_homogeneous hp hp_top hf hΓ hW L.2 ξ).ge

/-! ## 4. Corollary 2.2 -/

/-- **Corollary 2.2 (`cor:homogeneous`, homogeneous effective density).** Under the hypotheses
of Theorem 2.1, if the Γ-limit density is independent of `x`, `f(x, A) = W(A)`, then
`(fSeq k)_hom(ξ) → W(ξ)` for every `ξ`, and `c_L(fSeq k, ξ) → W(ξ)` for every `L ≥ 1`. -/
theorem homogenization_continuity_homogeneous {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n}
    {α₁ α₂ α₃ C_f : ℝ} (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃)
    (hf_up : HasUpperPGrowth f p C_f)
    (hΓ : SequentialGammaConverges p fSeq f) {W : Mat m n → ℝ} (hW : ∀ x A, f.toFun x A = W A)
    (ξ : Mat m n) :
    Tendsto (fun k => homogenizedEnergy p (fSeq k) ξ) atTop (𝓝 (ENNReal.ofReal (W ξ))) ∧
      ∀ L : ℕ, 1 ≤ L →
        Tendsto (fun k => cellEnergy p (fSeq k) L ξ) atTop (𝓝 (ENNReal.ofReal (W ξ))) := by
  have key := tendsto_energies_of_comparisons hf_up
    (lowerComparison_of_gammaConverges hp hp_top hf hf_up hΓ ξ)
    (upperComparison_of_gammaConverges hp hp_top hf hf_up hΓ ξ)
  refine ⟨?_, fun L hL => ?_⟩
  · rw [← homogenizedEnergy_eq_of_homogeneous hp hp_top hf hΓ hW ξ]
    exact key.1
  · rw [← cellEnergy_eq_of_homogeneous hp hp_top hf hΓ hW hL ξ]
    exact key.2 L hL

end GClosure.Homogenization.Variational
