module

public import GClosure.Analysis.Compactness.EllipticPdes.Spectrum.RellichGeneral
public import GClosure.Analysis.Compactness.EllipticPdes.Sobolev.GraphLattice

/-!
# Compactness for genuine weak gradients

The analytic engine is a minimal port of Alejandro Soto Franco's Apache-2.0
EllipticPDE proof, commit ec784093f30308ef770ff855ce624725adf6f870.
See `PROVENANCE.md` for the extraction boundaries.

The bridge below takes distributional weak derivatives, rather than assuming
membership in a closure of classical graphs. Mollification proves that membership.
No boundary regularity is required: compact support in the open domain suffices.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology
open EllipticPdes

namespace GClosure.Compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Set E}

/-- A bounded sequence of Dirichlet Sobolev graphs has an `L²` convergent subsequence. -/
theorem exists_L2_subsequence (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (U : ℕ → H1Graph.H01 (volume : Measure E) Ω)
    (hU : Bornology.IsBounded (Set.range U)) :
    ∃ u : Lp ℝ 2 (volume.restrict Ω), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => H1Graph.embL2 volume Ω (U (φ n))) atTop (𝓝 u) := by
  have hc := (H1Graph.embL2_isCompact hΩm hΩb).isCompact_closure_image_of_bounded hU
  obtain ⟨u, -, φ, hφ, ht⟩ := hc.tendsto_subseq (x := fun n => H1Graph.embL2 volume Ω (U n))
    (fun n => subset_closure ⟨U n, Set.mem_range_self n, rfl⟩)
  exact ⟨u, φ, hφ, ht⟩

/-- Genuine weak-gradient functions with compact support in a bounded open set,
whose restricted `H¹` graphs are bounded, have an `L²` convergent subsequence.
The supports need not stay a uniform positive distance from the boundary. -/
theorem exists_L2_subsequence_of_weakGradient
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (w : ℕ → E → ℝ) (g : ℕ → E → E)
    (hw : ∀ n, MemLp (w n) 2 volume) (hg : ∀ n, MemLp (g n) 2 volume)
    (hwg : ∀ n, HasWeakFDerivOn ⊤ (w n) (fun x => innerSL ℝ (g n x)) volume)
    (hcs : ∀ n, HasCompactSupport (w n)) (hsupp : ∀ n, tsupport (w n) ⊆ Ω)
    (hb : Bornology.IsBounded (Set.range (fun n => H1Graph.mk
      (((hw n).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w n))
      (((hg n).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (g n))))) :
    ∃ u : Lp ℝ 2 (volume.restrict Ω), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ((hw (φ n)).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w (φ n)))
        atTop (𝓝 u) := by
  let U : ℕ → H1Graph.H01 (volume : Measure E) Ω := fun n =>
    ⟨H1Graph.mk (((hw n).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w n))
      (((hg n).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (g n)),
      H1Graph.mem_H01_of_hasCompactSupport hΩo (hwg n) (hw n) (hg n) (hcs n) (hsupp n)⟩
  have hUb : Bornology.IsBounded (Set.range U) := by
    exact (isometry_subtype_coe.antilipschitzWith.isBounded_preimage hb).subset
      (by rintro _ ⟨n, rfl⟩; exact ⟨n, rfl⟩)
  obtain ⟨u, φ, hφ, ht⟩ := exists_L2_subsequence hΩo.measurableSet hΩb U hUb
  exact ⟨u, φ, hφ, ht⟩

/-- A directly usable version with a uniform bound on the sum of squared
`L²` function and gradient norms. -/
theorem exists_L2_subsequence_of_weakGradient_energy
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (w : ℕ → E → ℝ) (g : ℕ → E → E)
    (hw : ∀ n, MemLp (w n) 2 volume) (hg : ∀ n, MemLp (g n) 2 volume)
    (hwg : ∀ n, HasWeakFDerivOn ⊤ (w n) (fun x => innerSL ℝ (g n x)) volume)
    (hcs : ∀ n, HasCompactSupport (w n)) (hsupp : ∀ n, tsupport (w n) ⊆ Ω)
    (C : ℝ) (hC : ∀ n,
      ‖((hw n).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w n)‖ ^ 2 +
      ‖((hg n).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (g n)‖ ^ 2 ≤ C) :
    ∃ u : Lp ℝ 2 (volume.restrict Ω), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ((hw (φ n)).mono_measure (Measure.restrict_le_self (s := Ω))).toLp (w (φ n)))
        atTop (𝓝 u) := by
  apply exists_L2_subsequence_of_weakGradient hΩo hΩb w g hw hg hwg hcs hsupp
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨Real.sqrt C, ?_⟩
  rintro _ ⟨n, rfl⟩
  apply Real.le_sqrt_of_sq_le
  simpa only [H1Graph.norm_sq_eq, H1Graph.fnL_mk, H1Graph.gradL_mk] using hC n

end GClosure.Compactness
