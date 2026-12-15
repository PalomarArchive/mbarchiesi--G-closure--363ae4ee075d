module

public import GClosure.LocalClosure.FrozenComparison
public import GClosure.LocalClosure.UniformFreezingPoints

@[expose] public section

/-!
# Homogeneity from comparison on cubes

At two freezing points, compare cubes whose radii approach zero and whose ratio
approaches one. The rescaled integrals converge to the corresponding values of
the density on the unit cube.
-/

open GClosure.Foundations MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

private def HasCubeDensityLimit {m n : ℕ} (Ω : Set (Vec n))
    (g : Vec n → Mat m n → ℝ) (x : Vec n) : Prop :=
  ∀ (ρ : ℕ → ℝ), (∀ k, 0 < ρ k) → Tendsto ρ atTop (𝓝 0) →
    (∀ k, affMap (ρ k) x '' supercellOpen n 1 ⊆ Ω) → ∀ ξ : Mat m n,
      Tendsto (fun k => ∫⁻ z in supercellOpen n 1, ENNReal.ofReal (g (affMap (ρ k) x z) ξ))
        atTop (𝓝 (ENNReal.ofReal (g x ξ)))

private theorem ae_hasCubeDensityLimit {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {g : Vec n → Mat m n → ℝ} (hg : InGrowthClassOn p α₁ α₂ α₃ Ω g) :
    ∀ᵐ x ∂volume.restrict Ω, HasCubeDensityLimit Ω g x := by
  filter_upwards [ae_uniform_freezing hΩ hΩb hg] with x hx ρ hρ hlim hsub ξ
  obtain ⟨R, hR⟩ := exists_nat_ge (∑ i : Fin m × Fin n, |ξ i.1 i.2|)
  have hξ (a : Fin m) (i : Fin n) : |ξ a i| ≤ (R : ℝ) :=
    (Finset.single_le_sum (f := fun j : Fin m × Fin n => |ξ j.1 j.2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, i))).trans hR
  obtain ⟨e, he, herr, helim⟩ := hx R ρ hρ hlim hsub
  let Q := supercellOpen n 1
  let F (k : ℕ) (z : Vec n) := g (affMap (ρ k) x z)
  let G : Vec n → Mat m n := fun _ => ξ
  let A (k : ℕ) := integralFunctional (F k) Q G
  let E (k : ℕ) := ∫⁻ z in Q, e k z
  let c := ENNReal.ofReal (g x ξ)
  have hc : integralFunctional (fun _ => g x) Q G = c := by
    change (∫⁻ _ in Q, c) = c
    rw [setLIntegral_const, show volume Q = 1 from volume_supercellOpen_one n, mul_one]
  have hupper (k : ℕ) : A k ≤ c + E k := by
    rw [← hc]
    exact integralFunctional_le_add_error (he k) (herr k) (fun _ => hξ)
  have hlower (k : ℕ) : c - E k ≤ A k := by
    have hrev : ∀ᵐ z ∂volume.restrict Q, ∀ η : Mat m n, (∀ a i, |η a i| ≤ (R : ℝ)) →
        ENNReal.ofReal |g x η - F k z η| ≤ e k z := by
      filter_upwards [herr k] with z hz η hη
      rw [abs_sub_comm]
      exact hz η hη
    apply tsub_le_iff_right.mpr
    rw [← hc]
    exact integralFunctional_le_add_error (he k) hrev (fun _ => hξ)
  change Tendsto A atTop (𝓝 c)
  have hbelow := ENNReal.Tendsto.sub (tendsto_const_nhds (x := c)) helim
    (Or.inr ENNReal.zero_ne_top)
  have habove := (tendsto_const_nhds (x := c)).add helim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [tsub_zero] using hbelow) (by simpa only [add_zero] using habove) hlower hupper

/-- If the integrals of a density on any two cubes are ordered by their radii, the
density agrees almost everywhere with one quasiconvex density in the same growth class. -/
theorem exists_constant_of_cube_comparison {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {g : Vec n → Mat m n → ℝ} (hg : InGrowthClassOn p α₁ α₂ α₃ Ω g)
    (hq : ∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (g x))
    (hcmp : ∀ (x y : Vec n) (r s : ℝ), 0 < r → r < s →
      affMap r x '' supercellOpen n 1 ⊆ Ω → affMap s y '' supercellOpen n 1 ⊆ Ω →
      ∀ ξ : Mat m n, (∫⁻ z in affMap r x '' supercellOpen n 1, ENNReal.ofReal (g z ξ)) ≤
        ∫⁻ z in affMap s y '' supercellOpen n 1, ENNReal.ofReal (g z ξ)) :
    ∃ W : Mat m n → ℝ, InGrowthClass p α₁ α₂ α₃ W ∧ IsQuasiconvex W ∧
      ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, g x ξ = W ξ := by
  have hle {x y : Vec n} (hx : x ∈ Ω) (hy : y ∈ Ω)
      (hlx : HasCubeDensityLimit Ω g x) (hly : HasCubeDensityLimit Ω g y)
      (ξ : Mat m n) (hyξ : 0 ≤ g y ξ) : g x ξ ≤ g y ξ := by
    let ρ (k : ℕ) := 1 / ((k : ℝ) + 1)
    let σ (k : ℕ) := ρ k * (1 + ρ k)
    have hρ (k : ℕ) : 0 < ρ k := by dsimp [ρ]; positivity
    have hσ (k : ℕ) : 0 < σ k := mul_pos (hρ k) (by linarith [hρ k])
    have hρlim : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hσlim : Tendsto σ atTop (𝓝 0) := by
      simpa only [σ, add_zero, zero_mul] using hρlim.mul (hρlim.const_add 1)
    obtain ⟨r, hr, hre, hrsub⟩ := exists_scales_in_domain hΩ hx hρ hρlim
    obtain ⟨s, hs, hse, hssub⟩ := exists_scales_in_domain hΩ hy hσ hσlim
    have hxr := hlx r hr (hρlim.congr' hre) hrsub ξ
    have hys := hly s hs (hσlim.congr' hse) hssub ξ
    have hratio : Tendsto (fun k => ENNReal.ofReal ((1 + ρ k) ^ n)) atTop (𝓝 1) := by
      have h : Tendsto (fun k => (1 + ρ k) ^ n) atTop (𝓝 (1 : ℝ)) := by
        simpa only [add_zero, one_pow] using (hρlim.const_add 1).pow n
      simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal h
    apply (ENNReal.ofReal_le_ofReal_iff hyξ).mp
    rw [← one_mul (ENNReal.ofReal (g y ξ))]
    refine le_of_tendsto_of_tendsto hxr
      (ENNReal.Tendsto.mul hratio (Or.inl one_ne_zero) hys (Or.inr ENNReal.one_ne_top)) ?_
    filter_upwards [hre, hse] with k hkr hks
    have hrs : r k < s k := by
      rw [← hkr, ← hks]
      exact lt_mul_of_one_lt_right (hρ k) (by linarith [hρ k])
    have hc := hcmp x y (r k) (s k) (hr k) hrs (hrsub k) (hssub k) ξ
    rw [lintegral_image_affMap (hr k) x _ (fun z => ENNReal.ofReal (g z ξ)),
      lintegral_image_affMap (hs k) y _ (fun z => ENNReal.ofReal (g z ξ))] at hc
    have hmul : ENNReal.ofReal (s k ^ n) =
        ENNReal.ofReal (r k ^ n) * ENNReal.ofReal ((1 + ρ k) ^ n) := by
      have hscale : s k = r k * (1 + ρ k) := by rw [← hks, ← hkr]
      rw [hscale, mul_pow, ENNReal.ofReal_mul (pow_nonneg (hr k).le _)]
    rw [hmul, mul_assoc] at hc
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos (hr k) n)).ne'
      ENNReal.ofReal_ne_top).mp hc
  have hgood : ∀ᵐ x ∂volume.restrict Ω,
      x ∈ Ω ∧ InGrowthClass p α₁ α₂ α₃ (g x) ∧ IsQuasiconvex (g x) ∧
        HasCubeDensityLimit Ω g x := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hg.2, hq, ae_hasCubeDensityLimit hΩ hΩb hg]
      with x hx hgx hqx hlx using ⟨hx, hgx, hqx, hlx⟩
  have : (ae (volume.restrict Ω)).NeBot :=
    ae_neBot.2 (mt Measure.restrict_eq_zero.mp (hΩ.measure_ne_zero volume hΩne))
  obtain ⟨y, hy, hgy, hqy, hly⟩ := hgood.exists
  refine ⟨g y, hgy, hqy, ?_⟩
  filter_upwards [hgood] with x hx ξ
  obtain ⟨hx, hgx, _, hlx⟩ := hx
  exact le_antisymm (hle hx hy hlx hly ξ (hgy.2.2.2.2 ξ).1)
    (hle hy hx hly hlx ξ (hgx.2.2.2.2 ξ).1)

end GClosure.Registry
