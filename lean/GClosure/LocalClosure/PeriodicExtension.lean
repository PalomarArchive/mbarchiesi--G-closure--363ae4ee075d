module

public import GClosure.LocalClosure.Inclusion
public import GClosure.LocalClosure.GammaBasics

@[expose] public section

/-!
# Periodic extension of densities on the unit cube

The fractional part map takes almost every point of space to a good point of
the open cube. Use one translate for each integer lattice vector.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization.Variational (supercellHalfOpenN supercellHalfOpenN_ae_eq_cube
  measurableSet_supercellHalfOpenN cube PeriodicDensity)

theorem ae_fractVec {n : ℕ} {P : Vec n → Prop}
    (h : ∀ᵐ y ∂volume.restrict (supercellOpen n 1), P y) :
    ∀ᵐ x ∂volume, P (fractVec x) := by
  have hh : ∀ᵐ y ∂volume.restrict (supercellHalfOpenN n 1), P y := by
    rw [Measure.restrict_congr_set (supercellHalfOpenN_ae_eq_cube n 1)]
    simpa only [cube, Nat.cast_one] using h
  have hh' := (ae_restrict_iff' (measurableSet_supercellHalfOpenN n 1)).mp hh
  have ht (a : Fin n → ℤ) : ∀ᵐ x ∂volume,
      x - (fun i => (a i : ℝ)) ∈ supercellHalfOpenN n 1 →
      P (x - (fun i => (a i : ℝ))) :=
    (measurePreserving_sub_right volume (fun i => (a i : ℝ))).quasiMeasurePreserving.ae hh'
  filter_upwards [ae_all_iff.mpr ht] with x hx
  apply hx (fun i => ⌊x i⌋)
  intro i _
  exact ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one (x i)⟩

/-- On the open cube the periodic extension agrees with the original density
at every point. The same growth constants work globally. -/
theorem exists_periodic_extension {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    {f : Vec n → Mat m n → ℝ} (hf : InGrowthClassOn p α₁ α₂ α₃ (supercellOpen n 1) f) :
    ∃ F : PeriodicDensity m n, GClosure.Homogenization.Variational.HasPGrowth F p α₁ α₂ α₃ ∧
      ∀ y ∈ supercellOpen n 1, ∀ A, F.toFun y A = f y A := by
  have ha := ae_fractVec hf.2
  have hm (A : Mat m n) : AEMeasurable (fun x => f (fractVec x) A) volume := by
    refine ⟨fun x => (hf.1 A).mk _ (fractVec x),
      (hf.1 A).measurable_mk.comp measurable_fractVec, ?_⟩
    exact ae_fractVec (P := fun y => f y A = (hf.1 A).mk _ y) (hf.1 A).ae_eq_mk
  let F : PeriodicDensity m n := {
    toFun := fun x => f (fractVec x)
    nonneg := ha.mono fun _ h A => (h.2.2.2.2 A).1
    measurable_space := hm
    continuous_matrix := ha.mono fun _ h => h.2.2.2.1
    periodic := fun A x i => by
      have h := fractVec_add_single x i
      rw [Nat.cast_one] at h
      rw [h] }
  obtain ⟨_, hx⟩ := ha.exists
  exact ⟨F, ⟨hx.1, hx.2.1, hx.2.2.1,
    ha.mono fun _ h A => (h.2.2.2.2 A).2.1, ha.mono fun _ h A => (h.2.2.2.2 A).2.2⟩,
    fun y hy A => congrArg (fun z => f z A) (fractVec_eq_of_mem hy)⟩

end GClosure.Registry
