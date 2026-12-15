module

public import GClosure.LocalClosure.LatticeCubes
public import GClosure.LocalClosure.MovingCube
public import GClosure.LocalClosure.StrongRecovery

@[expose] public section

/-!
# Comparing affine energies of a localized periodic limit

Translate the smaller cube by microscopic periods. Pull a strong recovery
sequence on the larger cube back along these translations to a fixed unit
cube. The weak lower bound there gives the desired comparison.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations

variable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma isOpen_image_unit_cube {r : ℝ} (hr : 0 < r) (x : Vec n) :
    IsOpen (affMap r x '' supercellOpen n 1) := by
  rw [← coe_affHomeomorph r hr.ne' x]
  exact (affHomeomorph r hr.ne' x).isOpenMap _ (isOpen_supercellOpen n 1)

/-- The integral of the limit at a fixed matrix on a smaller cube is bounded
by its integral on any larger cube, regardless of the two locations. -/
theorem periodic_limit_cube_comparison (hp : 1 < p) (hpt : p ≠ ⊤)
    {f : Vec n → Mat m n → ℝ} (hf : IsPeriodicCaratheodoryDensity f)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {Ω : Set (Vec n)} (hΩb : Bornology.IsBounded Ω) {g : Vec n → Mat m n → ℝ}
    (hΓ : ∀ A, IsOpen A → A ⊆ Ω →
      GammaConvergesOn p A (fun k x => f ((j k : ℝ) • x)) g ∧
      StrongRecovery p A (fun k x => f ((j k : ℝ) • x)) g)
    (x y : Vec n) (r s : ℝ) (hr : 0 < r) (hrs : r < s)
    (hx : affMap r x '' supercellOpen n 1 ⊆ Ω) (hy : affMap s y '' supercellOpen n 1 ⊆ Ω)
    (ξ : Mat m n) :
    (∫⁻ t in affMap r x '' supercellOpen n 1, ENNReal.ofReal (g t ξ)) ≤
      ∫⁻ t in affMap s y '' supercellOpen n 1, ENNReal.ofReal (g t ξ) := by
  let Q := supercellOpen n 1
  let U := affMap s y '' Q
  obtain ⟨z, hz, heq⟩ := exists_periodic_cube_translations hf hj x y hr hrs
  obtain ⟨v, hv, hs, hle⟩ := (hΓ U (isOpen_image_unit_cube (hr.trans hrs) y) hy).2
    (affinePair p (hΩb.subset hy) ξ)
  obtain ⟨w, hw, hwg⟩ := exists_weak_moving_cube hp hpt hv hs (ξ := ξ) (fun _ => rfl) hr z hz
  have hsmall := (hΓ _ (isOpen_image_unit_cube hr x) hx).1.pull (A := Q) hpt hr x rfl
  have hlow := hsmall.1 _ w id strictMono_id hw
  let E (k : ℕ) := ∫⁻ t in Q,
    ENNReal.ofReal (f ((j k : ℝ) • affMap r x t) ((w k).val.2 t))
  let D (k : ℕ) := ∫⁻ t in U, ENNReal.ofReal (f ((j k : ℝ) • t) ((v k).val.2 t))
  let c := ENNReal.ofReal (r ^ n)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne'
  have hcmp : ∀ᶠ k in atTop, c * E k ≤ D k := by
    filter_upwards [heq] with k hk
    refine le_trans (b := ∫⁻ t in affMap r (z k) '' Q,
      ENNReal.ofReal (f ((j k : ℝ) • t) ((v k).val.2 t))) ?_ (lintegral_mono_set (hz k))
    rw [lintegral_image_affMap hr]
    refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
    filter_upwards with t
    rw [hk t, hwg k t]
  rw [lintegral_image_affMap hr]
  change c * (∫⁻ t in Q, ENNReal.ofReal (g (affMap r x t) ξ)) ≤ _
  refine (mul_le_mul_of_nonneg_left hlow zero_le).trans ?_
  change c * liminf E atTop ≤ _
  rw [← ENNReal.liminf_const_mul_of_ne_zero_of_ne_top hc ENNReal.ofReal_ne_top]
  exact (liminf_le_liminf hcmp).trans ((liminf_le_limsup (f := atTop) (u := D)).trans hle)

end GClosure.Registry
