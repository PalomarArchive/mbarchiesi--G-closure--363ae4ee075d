module

public import GClosure.LocalClosure.Definitions

@[expose] public section

/-!
# Stability of periodic homogenization under small changes of the phase map

For constituents `W : Fin N → Mat m n → ℝ` in the growth class `𝓕(α, p)` and `Q`-periodic
measurable phase maps `χ`, the mixture `mixtureDensity W χ` is an admissible periodic
Carathéodory density in `𝓕(α, p, Q)` (`isPeriodicCaratheodoryDensity_mixtureDensity`,
`hasPGrowth_mixtureDensity`).

Main result (`eventually_homogenizedEnergy_mixture_le`, `tendsto_homogenizedEnergy_mixture_sub`):
if two sequences of phase maps differ on sets whose measure in the unit cube tends to `0`,
their homogenized energies have vanishing difference. The proof uses the bounded-slope
replacement with varying periods (Lemma 3.1): on bounded slopes the two mixtures differ by at
most `α₃ (1 + B^p)` times the indicator of the (periodic) set where the phase maps differ.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization

/-! ## 1. Mixtures are admissible densities -/

/-- A mixture of constituents in `𝓕(α, p)` with a measurable `Q`-periodic phase map is a
nonnegative `Q`-periodic Carathéodory density. -/
theorem isPeriodicCaratheodoryDensity_mixtureDensity {m n N : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    {χ : Vec n → Fin N} (hχ : Measurable χ) (hper : IsPeriodicOnSupercell 1 χ) :
    IsPeriodicCaratheodoryDensity (mixtureDensity W χ) := by
  refine ⟨Eventually.of_forall fun x A => ((hW (χ x)).2.2.2.2 A).1,
    fun A => ((measurable_of_countable (fun i => W i A)).comp hχ).aemeasurable,
    Eventually.of_forall fun x => (hW (χ x)).2.2.2.1, fun A x i => ?_⟩
  have h := hper x i
  simp only [Nat.cast_one] at h
  simp only [mixtureDensity, h]

/-- A mixture of constituents in `𝓕(α, p)` lies in the growth class `𝓕(α, p, Q)`. -/
theorem hasPGrowth_mixtureDensity {m n N : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) (hN : 0 < N)
    (χ : Vec n → Fin N) :
    HasPGrowth (mixtureDensity W χ) p α₁ α₂ α₃ := by
  have hi := hW ⟨0, hN⟩
  exact ⟨hi.1, hi.2.1, hi.2.2.1,
    Eventually.of_forall fun x A => ((hW (χ x)).2.2.2.2 A).2.1,
    Eventually.of_forall fun x A => ((hW (χ x)).2.2.2.2 A).2.2⟩

/-! ## 2. Tiling a periodic set -/

/-- The integral over the supercell `(0,L)^n` of a `1`-periodic function is `L^n` times its
integral over the unit cube. -/
theorem lintegral_cube_eq_of_periodic {n L : ℕ} {F : Vec n → ℝ≥0∞}
    (hF : IsPeriodicOnSupercell 1 F) :
    ∫⁻ x in Variational.cube n L, F x =
      ENNReal.ofReal ((L : ℝ) ^ n) * ∫⁻ y in Variational.cube n 1, F y := by
  rw [Variational.lintegral_cube_eq_sum_tiles]
  have hshift : ∀ z : Fin n → Fin L,
      ∫⁻ y in Variational.cube n 1, F (y + Variational.latVec (Variational.natVec z)) =
        ∫⁻ y in Variational.cube n 1, F y := by
    intro z
    refine lintegral_congr fun y => ?_
    rw [← Variational.intShiftVecN_one_eq_latVec]
    exact hF.add_intShiftVecN y _
  simp only [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg L), ENNReal.ofReal_natCast]
  push_cast
  rfl

/-- The normalized measure of a `1`-periodic set in the supercell `(0,L)^n` is its measure in
the unit cube. -/
theorem lintegral_cube_indicator_of_periodic {n L : ℕ} {S : Set (Vec n)} (hS : MeasurableSet S)
    (hper : IsPeriodicOnSupercell 1 (S.indicator (1 : Vec n → ℝ≥0∞))) :
    ∫⁻ x in Variational.cube n L, S.indicator (1 : Vec n → ℝ≥0∞) x =
      ENNReal.ofReal ((L : ℝ) ^ n) * volume (supercellOpen n 1 ∩ S) := by
  rw [lintegral_cube_eq_of_periodic hper, lintegral_indicator_one hS,
    Measure.restrict_apply hS, inter_comm]

/-! ## 3. Supercell energies of two densities differing on a periodic set -/

/-- If `g' ≤ g + C 𝟙_S` along `ξ + ∇φ` for a `1`-periodic set `S`, then the mean energy
of `g'` is at most that of `g` plus `C · |Q ∩ S|` for the same corrector. -/
theorem supercellEnergy_le_add_of_le_indicator {m n : ℕ} {p : ℝ≥0∞}
    (g g' : Variational.PeriodicDensity m n) {S : Set (Vec n)} (hS : MeasurableSet S)
    (hper : IsPeriodicOnSupercell 1 (S.indicator (1 : Vec n → ℝ≥0∞))) (C : ℝ≥0∞)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) (φ : Variational.PeriodicCorrector m n p L)
    (hpt : ∀ x, ENNReal.ofReal (g'.toFun x (ξ + φ.gradient x)) ≤
      ENNReal.ofReal (g.toFun x (ξ + φ.gradient x)) + C * S.indicator 1 x) :
    Variational.supercellEnergy g' L ξ φ ≤
      Variational.supercellEnergy g L ξ φ + C * volume (supercellOpen n 1 ∩ S) := by
  set V : ℝ≥0∞ := ENNReal.ofReal ((L : ℝ) ^ n) with hV
  have hV0 : V ≠ 0 := by
    rw [hV]
    exact (ENNReal.ofReal_pos.mpr (pow_pos (Nat.cast_pos.mpr (by omega)) n)).ne'
  have hVtop : V ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : Measurable (S.indicator (1 : Vec n → ℝ≥0∞)) := measurable_one.indicator hS
  have hI : Variational.integralEnergy g' (Variational.cube n L) (fun x => ξ + φ.gradient x) ≤
      Variational.integralEnergy g (Variational.cube n L) (fun x => ξ + φ.gradient x) +
        C * (V * volume (supercellOpen n 1 ∩ S)) := by
    unfold Variational.integralEnergy
    calc
      ∫⁻ x in Variational.cube n L, ENNReal.ofReal (g'.toFun x (ξ + φ.gradient x))
          ≤ ∫⁻ x in Variational.cube n L,
              (ENNReal.ofReal (g.toFun x (ξ + φ.gradient x)) + C * S.indicator 1 x) :=
            lintegral_mono hpt
      _ = (∫⁻ x in Variational.cube n L, ENNReal.ofReal (g.toFun x (ξ + φ.gradient x))) +
            ∫⁻ x in Variational.cube n L, C * S.indicator 1 x :=
            lintegral_add_right _ (hmeas.const_mul C)
      _ = (∫⁻ x in Variational.cube n L, ENNReal.ofReal (g.toFun x (ξ + φ.gradient x))) +
            C * (V * volume (supercellOpen n 1 ∩ S)) := by
            rw [lintegral_const_mul C hmeas, lintegral_cube_indicator_of_periodic hS hper]
  unfold Variational.supercellEnergy
  rw [← hV]
  calc
    V⁻¹ * Variational.integralEnergy g' (Variational.cube n L) (fun x => ξ + φ.gradient x)
        ≤ V⁻¹ * (Variational.integralEnergy g (Variational.cube n L)
            (fun x => ξ + φ.gradient x) + C * (V * volume (supercellOpen n 1 ∩ S))) :=
          mul_le_mul_of_nonneg_left hI zero_le
    _ = V⁻¹ * Variational.integralEnergy g (Variational.cube n L) (fun x => ξ + φ.gradient x) +
          C * volume (supercellOpen n 1 ∩ S) := by
          rw [mul_add, mul_left_comm, ← mul_assoc V⁻¹ V, ENNReal.inv_mul_cancel hV0 hVtop,
            one_mul]

/-! ## 4. Stability in the bundled model -/

/-- A bound on the gradient entries gives a bound on the Frobenius norm of `ξ + ∇φ`. -/
theorem frobeniusNorm_add_le_of_abs_le {m n : ℕ} (ξ G : Mat m n) {M : ℝ}
    (hG : ∀ a i, |G a i| ≤ M) :
    Variational.frobeniusNorm (ξ + G) ≤ ∑ a : Fin m, ∑ i : Fin n, (|ξ a i| + M) := by
  refine (Variational.frobeniusNorm_le_sum_abs (ξ + G)).trans ?_
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (hG a i))

/-- **Stability of the homogenized energy (bundled form).** Let `g k`, `g' k` be periodic
densities, the `g k` in a common growth class, such that on bounded slopes `g' k` exceeds
`g k` at most by a constant times the indicator of a measurable `1`-periodic set `S k`, with
`|Q ∩ S k| → 0`. Then eventually `(g' k)_hom(ξ) ≤ (g k)_hom(ξ) + ε`. -/
theorem eventually_homogenizedEnergy_le_of_le_indicator {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {α₁ α₂ α₃ : ℝ}
    (g g' : ℕ → Variational.PeriodicDensity m n)
    (hg : ∀ k, Variational.HasPGrowth (g k) p α₁ α₂ α₃)
    (S : ℕ → Set (Vec n)) (hS : ∀ k, MeasurableSet (S k))
    (hSper : ∀ k, IsPeriodicOnSupercell 1 ((S k).indicator (1 : Vec n → ℝ≥0∞)))
    (hpt : ∀ B : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k x A, Variational.frobeniusNorm A ≤ B →
      ENNReal.ofReal ((g' k).toFun x A) ≤
        ENNReal.ofReal ((g k).toFun x A) + C * (S k).indicator 1 x)
    (hsmall : Tendsto (fun k => volume (supercellOpen n 1 ∩ S k)) atTop (𝓝 0))
    (ξ : Mat m n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      Variational.homogenizedEnergy p (g' k) ξ ≤
        Variational.homogenizedEnergy p (g k) ξ + ENNReal.ofReal ε := by
  by_contra hnot
  obtain ⟨σ, hσ, hfail⟩ := Variational.exists_strictMono_of_not_eventually hnot
  have hε4 : 0 < ε / 4 := by linarith
  have hε4' : ENNReal.ofReal (ε / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr hε4).ne'
  -- nearly optimal periods and correctors for `g (σ k)`
  have hexL : ∀ k, ∃ L : {L : ℕ // 1 ≤ L},
      Variational.cellEnergy p (g (σ k)) L.val ξ <
        Variational.homogenizedEnergy p (g (σ k)) ξ + ENNReal.ofReal (ε / 4) := by
    intro k
    exact iInf_lt_iff.mp (ENNReal.lt_add_right
      (Variational.homogenizedEnergy_ne_top_of_upper_growth p _ (hg (σ k)).upper ξ) hε4')
  choose Lsel hLsel using hexL
  have hexφ : ∀ k, ∃ φ : Variational.PeriodicCorrector m n p (Lsel k).val,
      Variational.supercellEnergy (g (σ k)) (Lsel k).val ξ φ <
        Variational.cellEnergy p (g (σ k)) (Lsel k).val ξ + ENNReal.ofReal (ε / 4) := by
    intro k
    exact iInf_lt_iff.mp (ENNReal.lt_add_right
      (Variational.cellEnergy_ne_top_of_upper_growth p _ (hg (σ k)).upper (Lsel k).property ξ)
      hε4')
  choose φ hφ using hexφ
  have hφ_le : ∀ k, Variational.supercellEnergy (g (σ k)) (Lsel k).val ξ (φ k) ≤
      Variational.homogenizedEnergy p (g (σ k)) ξ + ENNReal.ofReal (ε / 4) +
        ENNReal.ofReal (ε / 4) :=
    fun k => (hφ k).le.trans (add_le_add (hLsel k).le le_rfl)
  -- a uniform bound on these energies
  set E₀ : ℝ := α₃ * (1 + Variational.frobeniusNorm ξ ^ p.toReal) + ε / 4 + ε / 4 with hE₀
  have hα₃ : 0 < α₃ := (hg 0).alpha3_pos
  have hE₀_nn : 0 ≤ E₀ := by
    have : 0 ≤ Variational.frobeniusNorm ξ ^ p.toReal :=
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have : 0 ≤ α₃ * (1 + Variational.frobeniusNorm ξ ^ p.toReal) := by positivity
    linarith
  have hE₀ : ∀ k, Variational.supercellEnergy (g (σ k)) (Lsel k).val ξ (φ k) ≤
      ENNReal.ofReal E₀ := by
    intro k
    refine (hφ_le k).trans ?_
    have hhom : Variational.homogenizedEnergy p (g (σ k)) ξ ≤
        ENNReal.ofReal (α₃ * (1 + Variational.frobeniusNorm ξ ^ p.toReal)) :=
      (Variational.homogenizedEnergy_le_cellEnergy _ (le_refl 1) ξ).trans
        (Variational.cellEnergy_le_of_upper_growth p _ (hg (σ k)).upper (le_refl 1) ξ)
    have h0 : 0 ≤ α₃ * (1 + Variational.frobeniusNorm ξ ^ p.toReal) := by
      have : 0 ≤ Variational.frobeniusNorm ξ ^ p.toReal :=
        Real.rpow_nonneg (Real.sqrt_nonneg _) _
      positivity
    rw [hE₀, ENNReal.ofReal_add (by linarith) hε4.le, ENNReal.ofReal_add h0 hε4.le]
    exact add_le_add (add_le_add hhom le_rfl) le_rfl
  -- bounded-slope replacement
  obtain ⟨τ, M, φt, hτ, _hM, _hLip, hgrad, hφt⟩ :=
    Variational.exists_bounded_slope_replacement_varying hp hp_top
      (L := fun k => (Lsel k).val) (fun k => (Lsel k).property)
      (fSeq := fun k => g (σ k)) (fun k => hg (σ k)) ξ φ hE₀_nn hE₀ hε4
  set B : ℝ := ∑ a : Fin m, ∑ i : Fin n, (|ξ a i| + M) with hB
  obtain ⟨C, hCtop, hC⟩ := hpt B
  -- the measure of the bad set tends to zero along `σ ∘ τ`
  have hlim : Tendsto (fun k => C * volume (supercellOpen n 1 ∩ S (σ (τ k)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => volume (supercellOpen n 1 ∩ S (σ (τ k)))) atTop (𝓝 0) :=
      hsmall.comp ((hσ.comp hτ).tendsto_atTop)
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hCtop)
    simpa using h2
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 _ (ENNReal.ofReal_pos.mpr hε4)).exists
  refine hfail (τ k) ?_
  have hpt_k : ∀ x, ENNReal.ofReal ((g' (σ (τ k))).toFun x (ξ + (φt k).gradient x)) ≤
      ENNReal.ofReal ((g (σ (τ k))).toFun x (ξ + (φt k).gradient x)) +
        C * (S (σ (τ k))).indicator 1 x := fun x =>
    hC _ x _ (frobeniusNorm_add_le_of_abs_le ξ _ (fun a i => hgrad k x a i))
  calc
    Variational.homogenizedEnergy p (g' (σ (τ k))) ξ
        ≤ Variational.cellEnergy p (g' (σ (τ k))) (Lsel (τ k)).val ξ :=
          Variational.homogenizedEnergy_le_cellEnergy _ (Lsel (τ k)).property ξ
    _ ≤ Variational.supercellEnergy (g' (σ (τ k))) (Lsel (τ k)).val ξ (φt k) :=
          Variational.cellEnergy_le_competitor _ _ ξ _
    _ ≤ Variational.supercellEnergy (g (σ (τ k))) (Lsel (τ k)).val ξ (φt k) +
          C * volume (supercellOpen n 1 ∩ S (σ (τ k))) :=
          supercellEnergy_le_add_of_le_indicator _ _ (hS _) (hSper _) C
            (Lsel (τ k)).property ξ (φt k) hpt_k
    _ ≤ Variational.supercellEnergy (g (σ (τ k))) (Lsel (τ k)).val ξ (φ (τ k)) +
          ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          add_le_add (hφt k) hk.le
    _ ≤ Variational.homogenizedEnergy p (g (σ (τ k))) ξ + ENNReal.ofReal (ε / 4) +
          ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          add_le_add (add_le_add (hφ_le (τ k)) le_rfl) le_rfl
    _ = Variational.homogenizedEnergy p (g (σ (τ k))) ξ + ENNReal.ofReal ε := by
          rw [add_assoc, add_assoc, add_assoc, ← ENNReal.ofReal_add hε4.le hε4.le,
            ← ENNReal.ofReal_add hε4.le (by linarith), ← ENNReal.ofReal_add hε4.le (by linarith)]
          congr 2
          ring

/-! ## 5. Stability of mixtures under small changes of the phase map -/

/-- Pointwise comparison of two mixtures: they agree where the phase maps agree, and on bounded
slopes the difference is controlled by the upper growth of the constituents elsewhere. -/
theorem ofReal_mixtureDensity_le {m n N : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {W : Fin N → Mat m n → ℝ} (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    (χ χ' : Vec n → Fin N) {B : ℝ} (x : Vec n) (A : Mat m n) (hA : matNorm A ≤ B) :
    ENNReal.ofReal (mixtureDensity W χ' x A) ≤
      ENNReal.ofReal (mixtureDensity W χ x A) +
        ENNReal.ofReal (α₃ * (1 + B ^ p.toReal)) *
          {x | χ' x ≠ χ x}.indicator (1 : Vec n → ℝ≥0∞) x := by
  by_cases h : χ' x = χ x
  · rw [Set.indicator_of_notMem (by simpa using h), mul_zero, add_zero]
    simp only [mixtureDensity, h, le_rfl]
  · rw [Set.indicator_of_mem (by simpa using h), Pi.one_apply, mul_one]
    refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    have hi := hW (χ' x)
    refine (hi.2.2.2.2 A).2.2.trans ?_
    have hn : 0 ≤ matNorm A := Real.sqrt_nonneg _
    have := Real.rpow_le_rpow hn hA (ENNReal.toReal_nonneg (a := p))
    nlinarith [hi.2.2.1]

/-- **Stability of homogenization of mixtures.** If two sequences of measurable `Q`-periodic
phase maps differ on subsets of the unit cube of vanishing measure, then eventually the
homogenized energy of the second mixture exceeds that of the first by at most `ε`. -/
theorem eventually_homogenizedEnergy_mixture_le {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {α₁ α₂ α₃ : ℝ} {W : Fin N → Mat m n → ℝ}
    (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    (χ χ' : ℕ → Vec n → Fin N) (hχ : ∀ k, Measurable (χ k)) (hχ' : ∀ k, Measurable (χ' k))
    (hper : ∀ k, IsPeriodicOnSupercell 1 (χ k)) (hper' : ∀ k, IsPeriodicOnSupercell 1 (χ' k))
    (hsmall : Tendsto (fun k => volume (supercellOpen n 1 ∩ {x | χ' k x ≠ χ k x})) atTop (𝓝 0))
    (ξ : Mat m n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      homogenizedEnergy p (mixtureDensity W (χ' k)) ξ ≤
        homogenizedEnergy p (mixtureDensity W (χ k)) ξ + ENNReal.ofReal ε := by
  have hN : 0 < N := (χ 0 0).pos
  have hf := fun k => isPeriodicCaratheodoryDensity_mixtureDensity hW (hχ k) (hper k)
  have hf' := fun k => isPeriodicCaratheodoryDensity_mixtureDensity hW (hχ' k) (hper' k)
  have hgrowth : ∀ k, Variational.HasPGrowth (toPeriodicDensity _ (hf k)) p α₁ α₂ α₃ :=
    fun k => (hasPGrowth_mixtureDensity hW hN (χ k)).toVariational
  have hS : ∀ k, MeasurableSet {x | χ' k x ≠ χ k x} :=
    fun k => (measurableSet_eq_fun (hχ' k) (hχ k)).compl
  have hSper : ∀ k, IsPeriodicOnSupercell 1
      ({x | χ' k x ≠ χ k x}.indicator (1 : Vec n → ℝ≥0∞)) := by
    intro k x i
    simp only [Set.indicator, Set.mem_ofPred_eq, hper' k x i, hper k x i, Pi.one_apply]
  have key := eventually_homogenizedEnergy_le_of_le_indicator hp hp_top
    (fun k => toPeriodicDensity _ (hf k)) (fun k => toPeriodicDensity _ (hf' k)) hgrowth
    (fun k => {x | χ' k x ≠ χ k x}) hS hSper
    (fun B => ⟨ENNReal.ofReal (α₃ * (1 + B ^ p.toReal)), ENNReal.ofReal_ne_top,
      fun k x A hA => ofReal_mixtureDensity_le hW (χ k) (χ' k) x A hA⟩)
    hsmall ξ hε
  filter_upwards [key] with k hk
  rw [homogenizedEnergy_eq p _ (hf k), homogenizedEnergy_eq p _ (hf' k)]
  exact hk

/-- **Stability of homogenization of mixtures, symmetric form.** If two sequences of measurable
`Q`-periodic phase maps differ on subsets of the unit cube of vanishing measure, the difference
of the (finite) homogenized energies of the mixtures tends to `0`. -/
theorem tendsto_homogenizedEnergy_mixture_sub {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {α₁ α₂ α₃ : ℝ} {W : Fin N → Mat m n → ℝ}
    (hW : ∀ i, InGrowthClass p α₁ α₂ α₃ (W i))
    (χ χ' : ℕ → Vec n → Fin N) (hχ : ∀ k, Measurable (χ k)) (hχ' : ∀ k, Measurable (χ' k))
    (hper : ∀ k, IsPeriodicOnSupercell 1 (χ k)) (hper' : ∀ k, IsPeriodicOnSupercell 1 (χ' k))
    (hsmall : Tendsto (fun k => volume (supercellOpen n 1 ∩ {x | χ' k x ≠ χ k x})) atTop (𝓝 0))
    (ξ : Mat m n) :
    Tendsto (fun k => (homogenizedEnergy p (mixtureDensity W (χ' k)) ξ).toReal -
      (homogenizedEnergy p (mixtureDensity W (χ k)) ξ).toReal) atTop (𝓝 0) := by
  have hN : 0 < N := (χ 0 0).pos
  have hfin : ∀ χ₀ : Vec n → Fin N, Measurable χ₀ → IsPeriodicOnSupercell 1 χ₀ →
      homogenizedEnergy p (mixtureDensity W χ₀) ξ ≠ ⊤ := by
    intro χ₀ hm hpe
    have hf := isPeriodicCaratheodoryDensity_mixtureDensity hW hm hpe
    rw [homogenizedEnergy_eq p _ hf]
    exact Variational.homogenizedEnergy_ne_top_of_upper_growth p _
      (HasUpperPGrowth.toVariational (hf := hf) (hasPGrowth_mixtureDensity hW hN χ₀).2.2.2.2) ξ
  have hsmall' : Tendsto (fun k => volume (supercellOpen n 1 ∩ {x | χ k x ≠ χ' k x}))
      atTop (𝓝 0) := by
    simpa only [ne_comm] using hsmall
  have hreal : ∀ (a b : ℝ≥0∞) (δ : ℝ), 0 < δ → a ≠ ⊤ → b ≤ a + ENNReal.ofReal δ →
      b.toReal ≤ a.toReal + δ := by
    intro a b δ hδ ha hb
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, ENNReal.ofReal_ne_top⟩) hb
    rwa [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at this
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((eventually_homogenizedEnergy_mixture_le hp hp_top hW χ χ' hχ hχ' hper hper' hsmall ξ
      hδ2).and
    (eventually_homogenizedEnergy_mixture_le hp hp_top hW χ' χ hχ' hχ hper' hper hsmall' ξ hδ2))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hK k hk
  have e1 := hreal _ _ _ hδ2 (hfin _ (hχ k) (hper k)) h1
  have e2 := hreal _ _ _ hδ2 (hfin _ (hχ' k) (hper' k)) h2
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

end GClosure.Registry
