module

public import GClosure.LocalClosure.ExactFractions
public import GClosure.LocalClosure.PhaseStability

@[expose] public section

/-!
# Theorem 1.1: the inclusion `𝒢_θ(Q) ⊆ G_θ`

Let `W* ∈ 𝒢_θ(Q)` be realized by phase maps `χ_k` with `χ_k ⇀* θ` on the unit cube `Q`
whose mixture functionals `Γ`-converge on `Q` to `∫_Q W*(∇u)`. We
1. periodize `χ_k` (composition with the componentwise fractional part), which does not change
   the functionals on `Q`;
2. apply Corollary 2.2 (`homogeneous_effective_density`) to get
   `(W_{χ_k})_hom(ξ) → W*(ξ)`;
3. correct the volume fractions to be exactly `θ` (`exists_exact_fraction_correction'`) on a set of
   vanishing measure, and use the stability of homogenization under such changes
   (`tendsto_homogenizedEnergy_mixture_sub`).

Main result: `localizedGClass_subset_periodicClosure : LocalizedGClassSubsetPeriodicClosure`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 1. Periodization of a phase map -/

/-- The componentwise fractional part `x ↦ (x_i - ⌊x_i⌋)_i`. -/
noncomputable def fractVec {n : ℕ} (x : Vec n) : Vec n := fun i => Int.fract (x i)

theorem measurable_fractVec {n : ℕ} : Measurable (fractVec (n := n)) :=
  Measurable.of_eval fun i => measurable_fract.comp (measurable_pi_apply i)

theorem fractVec_add_single {n : ℕ} (x : Vec n) (j : Fin n) :
    fractVec (x + Pi.single j ((1 : ℕ) : ℝ)) = fractVec x := by
  funext i
  simp only [fractVec, Pi.add_apply, Nat.cast_one]
  by_cases h : i = j
  · subst h; simp [Int.fract_add_one]
  · simp [h]

theorem fractVec_eq_of_mem {n : ℕ} {x : Vec n} (hx : x ∈ supercellOpen n 1) : fractVec x = x := by
  funext i
  exact Int.fract_eq_self.2 ⟨(hx i).1.le, (hx i).2⟩

/-- The `Q`-periodic extension of a phase map from the unit cube. -/
noncomputable def periodizePhase {n N : ℕ} (χ : Vec n → Fin N) : Vec n → Fin N :=
  fun x => χ (fractVec x)

theorem measurable_periodizePhase {n N : ℕ} {χ : Vec n → Fin N} (hχ : Measurable χ) :
    Measurable (periodizePhase χ) :=
  hχ.comp measurable_fractVec

theorem isPeriodicOnSupercell_periodizePhase {n N : ℕ} (χ : Vec n → Fin N) :
    IsPeriodicOnSupercell 1 (periodizePhase χ) := by
  intro x i
  simp only [periodizePhase, fractVec_add_single]

theorem periodizePhase_eq_of_mem {n N : ℕ} (χ : Vec n → Fin N) {x : Vec n}
    (hx : x ∈ supercellOpen n 1) : periodizePhase χ x = χ x := by
  simp only [periodizePhase, fractVec_eq_of_mem hx]

/-- Two phase maps agreeing on the unit cube have the same volume fractions. -/
theorem phaseFraction_congr {n N : ℕ} {χ χ' : Vec n → Fin N}
    (h : ∀ x ∈ supercellOpen n 1, χ' x = χ x) (i : Fin N) :
    phaseFraction χ' i = phaseFraction χ i := by
  unfold phaseFraction
  congr 2
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hi⟩; exact ⟨hx, (h x hx) ▸ hi⟩
  · rintro ⟨hx, hi⟩; exact ⟨hx, (h x hx).symm ▸ hi⟩

theorem phaseFraction_periodizePhase {n N : ℕ} (χ : Vec n → Fin N) (i : Fin N) :
    phaseFraction (periodizePhase χ) i = phaseFraction χ i :=
  phaseFraction_congr (fun _ hx => periodizePhase_eq_of_mem χ hx) i

/-- Mixture functionals on the unit cube only see the phase map on the cube. -/
theorem integralFunctional_mixture_congr {m n N : ℕ} (W : Fin N → Mat m n → ℝ)
    {χ χ' : Vec n → Fin N} (h : ∀ x ∈ supercellOpen n 1, χ' x = χ x) (G : Vec n → Mat m n) :
    integralFunctional (mixtureDensity W χ') (supercellOpen n 1) G =
      integralFunctional (mixtureDensity W χ) (supercellOpen n 1) G := by
  unfold integralFunctional
  refine setLIntegral_congr_fun (measurableSet_supercellOpen n 1) fun x hx => ?_
  simp only [mixtureDensity, h x hx]

/-- `Γ`-convergence on `U` only depends on the functionals on `U`. -/
theorem GammaConvergesOn.congr {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec n)}
    {f g : ℕ → Vec n → Mat m n → ℝ} {F : Vec n → Mat m n → ℝ}
    (hfg : ∀ k G, integralFunctional (g k) U G = integralFunctional (f k) U G)
    (h : GammaConvergesOn p U f F) : GammaConvergesOn p U g F := by
  refine ⟨fun u v σ hσ hv => ?_, fun u => ?_⟩
  · simpa only [hfg] using h.1 u v σ hσ hv
  · obtain ⟨v, hv, hle⟩ := h.2 u
    exact ⟨v, hv, by simpa only [hfg] using hle⟩

/-- `Γ`-convergence on the unit cube is `Γ`-convergence on `supercellOpen n 1`. -/
theorem gammaConvergesOnUnitCube_iff {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → Vec n → Mat m n → ℝ} {F : Vec n → Mat m n → ℝ} :
    GammaConvergesOnUnitCube p f F ↔ GammaConvergesOn p (supercellOpen n 1) f F :=
  Iff.rfl

/-! ## 2. Convergence of the volume fractions -/

/-- Weak-star convergence to a constant fraction vector on the unit cube implies convergence of
the volume fractions. -/
theorem tendsto_phaseFraction_of_phaseWeakStarConverges {n N : ℕ} {χ : ℕ → Vec n → Fin N}
    {θ : Fin N → ℝ} (h : PhaseWeakStarConverges (supercellOpen n 1) χ (fun _ => θ)) (i : Fin N) :
    Tendsto (fun k => phaseFraction (χ k) i) atTop (𝓝 (θ i)) := by
  have hQ : volume (supercellOpen n 1) = 1 := by
    rw [volume_supercellOpen n zero_le_one]; simp
  have hint : IntegrableOn (fun _ : Vec n => (1 : ℝ)) (supercellOpen n 1) volume :=
    integrableOn_const (by rw [hQ]; exact ENNReal.one_ne_top)
  have := h i (fun _ => 1) hint
  simp only [setIntegral_const, mul_one, smul_eq_mul] at this
  have hQr : volume.real (supercellOpen n 1) = 1 := by
    simp [Measure.real, hQ]
  rw [hQr, one_mul] at this
  exact this

/-! ## 3. The inclusion -/

/-- Exact-fraction correction of a sequence of periodic phase maps whose fractions converge to
`θ`: periodic measurable phase maps with fractions exactly `θ`, differing from the given ones on
subsets of the unit cube of vanishing measure. -/
theorem exists_periodic_exact_correction {n N : ℕ} (hn : 0 < n) {θ : Fin N → ℝ}
    (hθ : IsFractionVector θ) (χp : ℕ → Vec n → Fin N) (hχpm : ∀ k, Measurable (χp k))
    (hfrac : ∀ i, Tendsto (fun k => phaseFraction (χp k) i) atTop (𝓝 (θ i))) :
    ∃ χe : ℕ → Vec n → Fin N, (∀ k, Measurable (χe k)) ∧
      (∀ k, IsPeriodicOnSupercell 1 (χe k)) ∧ (∀ k i, phaseFraction (χe k) i = θ i) ∧
      Tendsto (fun k => volume (supercellOpen n 1 ∩ {x | χe k x ≠ χp k x})) atTop (𝓝 0) := by
  have hcorr := fun k => exists_exact_fraction_correction' hn (χp k) (hχpm k) θ hθ
  choose χc hχcm hχcfrac hχcvol _ using hcorr
  refine ⟨fun k => periodizePhase (χc k), fun k => measurable_periodizePhase (hχcm k),
    fun k => isPeriodicOnSupercell_periodizePhase (χc k),
    fun k i => by rw [phaseFraction_periodizePhase, hχcfrac], ?_⟩
  have hset : ∀ k, supercellOpen n 1 ∩ {x | periodizePhase (χc k) x ≠ χp k x} =
      supercellOpen n 1 ∩ {x | χc k x ≠ χp k x} := by
    intro k; ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, by rwa [periodizePhase_eq_of_mem _ hx] at h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, by rwa [periodizePhase_eq_of_mem _ hx]⟩
  have hQvol : volume (supercellOpen n 1) = 1 := by
    rw [volume_supercellOpen n zero_le_one]; simp
  have hfin : ∀ k, volume (supercellOpen n 1 ∩ {x | periodizePhase (χc k) x ≠ χp k x}) ≠ ⊤ :=
    fun k => ne_top_of_le_ne_top (by rw [hQvol]; exact ENNReal.one_ne_top)
      (measure_mono inter_subset_left)
  have hbound : Tendsto (fun k => ∑ i, |phaseFraction (χp k) i - θ i|) atTop (𝓝 0) := by
    have : Tendsto (fun k => ∑ i, |phaseFraction (χp k) i - θ i|) atTop
        (𝓝 (∑ i : Fin N, |θ i - θ i|)) :=
      tendsto_finsetSum _ fun i _ => ((hfrac i).sub tendsto_const_nhds).abs
    simpa using this
  have hreal : Tendsto (fun k =>
      (volume (supercellOpen n 1 ∩ {x | periodizePhase (χc k) x ≠ χp k x})).toReal)
      atTop (𝓝 0) :=
    squeeze_zero (fun k => ENNReal.toReal_nonneg)
      (fun k => by rw [hset k]; exact hχcvol k) hbound
  have := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at this
  exact this.congr fun k => ENNReal.ofReal_toReal (hfin k)

/-- The constant density `W*` of a growth-class element is a periodic Carathéodory density. -/
theorem isPeriodicCaratheodoryDensity_const {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {Wstar : Mat m n → ℝ} (h : InGrowthClass p α₁ α₂ α₃ Wstar) :
    IsPeriodicCaratheodoryDensity (fun _ : Vec n => Wstar) :=
  ⟨Eventually.of_forall fun _ A => (h.2.2.2.2 A).1,
    fun _ => aemeasurable_const, Eventually.of_forall fun _ => h.2.2.2.1,
    fun _ _ _ => rfl⟩

/-- **Theorem 1.1, inclusion `𝒢_θ(Q) ⊆ G_θ`.** Every localized effective density on the unit cube
of mixtures with `χ_k ⇀* θ` is a pointwise limit of periodic homogenized mixture densities with
volume fractions exactly `θ`. -/
theorem localizedGClass_subset_periodicClosure : LocalizedGClassSubsetPeriodicClosure := by
  intro m n N p _ hn hp hp_top α₁ α₂ α₃ W θ hW hθ Wstar hWstar
  obtain ⟨hgrowth, χ, hχm, hweak, hΓ⟩ := hWstar
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; have := hθ.2; simp at this
    · exact h
  -- periodization
  have hχpm : ∀ k, Measurable (periodizePhase (χ k)) :=
    fun k => measurable_periodizePhase (hχm k)
  have hχpper : ∀ k, IsPeriodicOnSupercell 1 (periodizePhase (χ k)) :=
    fun k => isPeriodicOnSupercell_periodizePhase (χ k)
  have hΓp : GammaConvergesOnUnitCube p (fun k => mixtureDensity W (periodizePhase (χ k)))
      (fun _ => Wstar) :=
    gammaConvergesOnUnitCube_iff.2 (GammaConvergesOn.congr
      (f := fun k => mixtureDensity W (χ k)) (g := fun k => mixtureDensity W (periodizePhase (χ k)))
      (fun k G => integralFunctional_mixture_congr W
        (fun _ hx => periodizePhase_eq_of_mem (χ k) hx) G)
      (hΓ (supercellOpen n 1) (isOpen_supercellOpen n 1) subset_rfl))
  -- convergence of the fractions
  have hfrac : ∀ i, Tendsto (fun k => phaseFraction (periodizePhase (χ k)) i) atTop
      (𝓝 (θ i)) := fun i => by
    simpa only [phaseFraction_periodizePhase] using
      tendsto_phaseFraction_of_phaseWeakStarConverges hweak i
  -- exact correction
  obtain ⟨χe, hχem, hχeper, hχefrac, hsmall⟩ :=
    exists_periodic_exact_correction hn hθ (fun k => periodizePhase (χ k)) hχpm hfrac
  -- Corollary 2.2
  have hlim : ∀ ξ, Tendsto
      (fun k => (homogenizedEnergy p (mixtureDensity W (periodizePhase (χ k))) ξ).toReal)
      atTop (𝓝 (Wstar ξ)) := by
    intro ξ
    have h := (homogeneous_effective_density m n p hp hp_top
      (fun k => mixtureDensity W (periodizePhase (χ k))) Wstar α₁ α₂ α₃ α₃
      (fun k => isPeriodicCaratheodoryDensity_mixtureDensity hW (hχpm k) (hχpper k))
      (isPeriodicCaratheodoryDensity_const hgrowth)
      (fun k => hasPGrowth_mixtureDensity hW hN (periodizePhase (χ k)))
      (Eventually.of_forall fun _ A => (hgrowth.2.2.2.2 A).2.2) hΓp ξ).1
    have h' := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
    rwa [ENNReal.toReal_ofReal (hgrowth.2.2.2.2 ξ).1] at h'
  -- stability and conclusion
  refine ⟨hgrowth, fun k ξ => (homogenizedEnergy p (mixtureDensity W (χe k)) ξ).toReal,
    fun k => ⟨χe k, hχem k, hχeper k, hχefrac k, fun ξ => rfl⟩, fun ξ => ?_⟩
  have hsub := tendsto_homogenizedEnergy_mixture_sub hp hp_top.ne hW
    (fun k => periodizePhase (χ k)) χe hχpm hχem hχpper hχeper hsmall ξ
  have := hsub.add (hlim ξ)
  simp only [zero_add, sub_add_cancel] at this
  exact this

end GClosure.Registry
