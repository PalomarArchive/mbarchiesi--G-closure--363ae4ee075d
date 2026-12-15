module

public import GClosure.Homogenization.SobolevGluing
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-!
# A variational model for periodic homogenization

This file supplies the concrete objects (Sobolev maps, weak convergence, periodic
densities, correctors, cell and homogenized energies, sequential Γ-convergence) of
the bundled model in which Theorem 2.1 is proved. The proof, in registry form, is
`Registry.homogenization_continuity` in `RegistryStatement.lean`, through
`LowerComparison.lean` (periodic truncation and gluing) and `UpperComparison.lean`
(boundary recovery).

The energies take values in `ℝ≥0∞`. Thus a divergent integral is infinite,
rather than the default value zero of a nonintegrable real Bochner integral.
Correctors have global distributional derivatives and local `Lᵖ` integrability;
pointwise periodicity alone is not used as a substitute for matching traces.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Homogenization.Variational

abbrev Vec := GClosure.Foundations.Vec
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev cube := GClosure.Foundations.supercellOpen

/-- A vector-valued Sobolev map, with genuine weak derivatives in each row. -/
abbrev SobolevMap (m n : ℕ) (U : Set (Vec n)) (p : ℝ≥0∞) :=
  Fin m → W1pFunction U p

def SobolevMap.value {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (u : SobolevMap m n U p) (x : Vec n) : Vec m := fun a => (u a).toFun x

def SobolevMap.gradient {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (u : SobolevMap m n U p) (x : Vec n) : Mat m n := fun a i => (u a).grad x i

/-- The finite product of `Lᵖ` spaces containing a map and all its derivatives. -/
abbrev SobolevData (m n : ℕ) (U : Set (Vec n)) (p : ℝ≥0∞) :=
  (Fin m → Lp ℝ p (volume.restrict U)) ×
    (Fin m → Fin n → Lp ℝ p (volume.restrict U))

noncomputable def SobolevMap.lpData {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (u : SobolevMap m n U p) : SobolevData m n U p :=
  (fun a => (u a).memLp.toLp (u a).toFun,
    fun a i => ((u a).gradMemLp i).toLp (fun x => (u a).grad x i))

/-- Weak convergence in the actual mathlib weak topology of the Sobolev data
product. Representatives that agree a.e. have the same `lpData`. -/
def WeaklyConverges {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : ℕ → SobolevMap m n U p) (u : SobolevMap m n U p) : Prop :=
  Tendsto (fun k => toWeakSpace ℝ (SobolevData m n U p) (v k).lpData)
    atTop (𝓝 (toWeakSpace ℝ (SobolevData m n U p) u.lpData))

theorem weaklyConverges_const {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : SobolevMap m n U p) :
    WeaklyConverges (fun _ => u) u := tendsto_const_nhds

theorem WeaklyConverges.subsequence {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {v : ℕ → SobolevMap m n U p} {u : SobolevMap m n U p}
    (h : WeaklyConverges v u) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    WeaklyConverges (v ∘ σ) u := h.comp hσ.tendsto_atTop

/-- A finite, nonnegative, periodic Carathéodory density. Nonnegativity and
continuity in the matrix variable hold outside common null sets in space. -/
structure PeriodicDensity (m n : ℕ) where
  toFun : Vec n → Mat m n → ℝ
  nonneg : ∀ᵐ x ∂volume, ∀ A, 0 ≤ toFun x A
  measurable_space : ∀ A, AEMeasurable (fun x => toFun x A) volume
  continuous_matrix : ∀ᵐ x ∂volume, Continuous (toFun x)
  periodic : ∀ A x (i : Fin n),
    toFun (x + Pi.single i 1) A = toFun x A

/-- The Euclidean matrix norm used in the paper's growth assumptions. -/
noncomputable def frobeniusNorm {m n : ℕ} (A : Mat m n) : ℝ :=
  Real.sqrt (∑ a : Fin m, ∑ i : Fin n, (A a i) ^ 2)

def HasUpperPGrowth {m n : ℕ} (f : PeriodicDensity m n) (p : ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ᵐ x ∂volume, ∀ A, f.toFun x A ≤ C * (1 + frobeniusNorm A ^ p.toReal)

/-- The common coercivity and upper growth hypotheses `𝓕(α,p,Q)` from the
paper. Positivity of `α₁,α₂,α₃` is part of this structure. -/
structure HasPGrowth {m n : ℕ} (f : PeriodicDensity m n) (p : ℝ≥0∞)
    (α₁ α₂ α₃ : ℝ) : Prop where
  alpha1_pos : 0 < α₁
  alpha2_pos : 0 < α₂
  alpha3_pos : 0 < α₃
  lower : ∀ᵐ x ∂volume, ∀ A, α₁ * frobeniusNorm A ^ p.toReal - α₂ ≤ f.toFun x A
  upper : HasUpperPGrowth f p α₃

/-- The nonnegative extended integral associated to a density and a matrix
field. It is meaningful even before integrability has been established. -/
noncomputable def integralEnergy {m n : ℕ} (f : PeriodicDensity m n)
    (U : Set (Vec n)) (G : Vec n → Mat m n) : ℝ≥0∞ :=
  ∫⁻ x in U, ENNReal.ofReal (f.toFun x (G x))

noncomputable def functional {m n : ℕ} {p : ℝ≥0∞}
    (f : PeriodicDensity m n) (U : Set (Vec n))
    (u : SobolevMap m n U p) : ℝ≥0∞ := integralEnergy f U u.gradient

/-- Under integrability the extended energy agrees with the usual real
integral. This hypothesis cannot be discarded for a Bochner energy. -/
theorem integralEnergy_eq_ofReal_integral {m n : ℕ} (f : PeriodicDensity m n)
    (U : Set (Vec n)) (G : Vec n → Mat m n)
    (h : IntegrableOn (fun x => f.toFun x (G x)) U volume) :
    integralEnergy f U G = ENNReal.ofReal (∫ x in U, f.toFun x (G x)) := by
  symm
  apply ofReal_integral_eq_lintegral_ofReal h
  filter_upwards [ae_restrict_of_ae f.nonneg] with x hx
  exact hx (G x)

theorem integralEnergy_ne_top {m n : ℕ} (f : PeriodicDensity m n)
    (U : Set (Vec n)) (G : Vec n → Mat m n)
    (h : IntegrableOn (fun x => f.toFun x (G x)) U volume) :
    integralEnergy f U G ≠ ⊤ := by
  rw [integralEnergy_eq_ofReal_integral f U G h]
  exact ENNReal.ofReal_ne_top

def symmetricCube (n : ℕ) (R : ℝ) : Set (Vec n) :=
  {x | ∀ i, x i ∈ Ioo (-R) R}

/-- A genuine periodic Sobolev corrector on the whole space. Local `Lᵖ`
membership and the global distributional identity enforce trace matching
across the period faces. -/
structure PeriodicCorrector (m n : ℕ) (p : ℝ≥0∞) (L : ℕ) where
  value : Vec n → Vec m
  gradient : Vec n → Mat m n
  periodic_value : ∀ x (i : Fin n), value (x + Pi.single i (L : ℝ)) = value x
  periodic_gradient : ∀ x (i : Fin n), gradient (x + Pi.single i (L : ℝ)) = gradient x
  value_memLp_loc : ∀ R > 0, ∀ a, MemLpOn (symmetricCube n R) p (fun x => value x a)
  gradient_memLp_loc : ∀ R > 0, ∀ a i,
    MemLpOn (symmetricCube n R) p (fun x => gradient x a i)
  hasWeakGradient : ∀ a, GClosure.Foundations.HasWeakGradientOn univ
    (fun x => value x a) (fun x i => gradient x a i)

noncomputable def PeriodicCorrector.zero (m n : ℕ) (p : ℝ≥0∞) (L : ℕ) :
    PeriodicCorrector m n p L where
  value := fun _ => 0
  gradient := fun _ => 0
  periodic_value := by intros; rfl
  periodic_gradient := by intros; rfl
  value_memLp_loc := by intros; exact MemLp.zero
  gradient_memLp_loc := by intros; exact MemLp.zero
  hasWeakGradient := by intros a i φ hφ hc hs; simp

/-- Restricting the global corrector gives a vector Sobolev map on the actual
cell, with exactly the supplied weak gradient. -/
noncomputable def PeriodicCorrector.toSobolevMap {m n : ℕ} {p : ℝ≥0∞} {L : ℕ}
    (φ : PeriodicCorrector m n p L) : SobolevMap m n (cube n L) p := by
  have hR : 0 < (L : ℝ) + 1 := by positivity
  have hsub : cube n (L : ℝ) ⊆ symmetricCube n ((L : ℝ) + 1) := by
    intro x hx i
    have hxi := hx i
    constructor <;> linarith [hxi.1, hxi.2]
  intro a
  exact {
    toFun := fun x => φ.value x a
    grad := fun x i => φ.gradient x a i
    memLp := memLpOn_mono hsub (φ.value_memLp_loc _ hR a)
    gradMemLp := fun i => memLpOn_mono hsub (φ.gradient_memLp_loc _ hR a i)
    hasWeakGradient := HasWeakGradientOn.restrict
      (GClosure.Foundations.isOpen_supercellOpen n L) (subset_univ _) (φ.hasWeakGradient a) }

@[simp] theorem PeriodicCorrector.toSobolevMap_gradient {m n : ℕ} {p : ℝ≥0∞} {L : ℕ}
    (φ : PeriodicCorrector m n p L) (x : Vec n) :
    φ.toSobolevMap.gradient x = φ.gradient x := rfl

/-- Normalized integral on the supercell, evaluated on a genuine Sobolev
corrector. Positive periods are selected in `homogenizedEnergy`. -/
noncomputable def supercellEnergy {m n : ℕ} {p : ℝ≥0∞}
    (f : PeriodicDensity m n) (L : ℕ) (ξ : Mat m n)
    (φ : PeriodicCorrector m n p L) : ℝ≥0∞ :=
  (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ * integralEnergy f (cube n L) (fun x => ξ + φ.gradient x)

noncomputable def cellEnergy {m n : ℕ} (p : ℝ≥0∞)
    (f : PeriodicDensity m n) (L : ℕ) (ξ : Mat m n) : ℝ≥0∞ :=
  ⨅ φ : PeriodicCorrector m n p L, supercellEnergy f L ξ φ

noncomputable def homogenizedEnergy {m n : ℕ} (p : ℝ≥0∞)
    (f : PeriodicDensity m n) (ξ : Mat m n) : ℝ≥0∞ :=
  ⨅ L : {L : ℕ // 1 ≤ L}, cellEnergy p f L.val ξ

theorem cellEnergy_le_competitor {m n : ℕ} {p : ℝ≥0∞}
    (f : PeriodicDensity m n) (L : ℕ) (ξ : Mat m n)
    (φ : PeriodicCorrector m n p L) :
    cellEnergy p f L ξ ≤ supercellEnergy f L ξ φ := iInf_le _ φ

theorem homogenizedEnergy_le_cellEnergy {m n : ℕ} {p : ℝ≥0∞}
    (f : PeriodicDensity m n) {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) :
    homogenizedEnergy p f ξ ≤ cellEnergy p f L ξ := by
  exact iInf_le (fun j : {j : ℕ // 1 ≤ j} => cellEnergy p f j.val ξ) ⟨L, hL⟩

theorem cellEnergy_le_zero_corrector {m n : ℕ} (p : ℝ≥0∞)
    (f : PeriodicDensity m n) (L : ℕ) (ξ : Mat m n) :
    cellEnergy p f L ξ ≤
      (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ * integralEnergy f (cube n L) (fun _ => ξ) := by
  simpa [supercellEnergy, PeriodicCorrector.zero] using
    cellEnergy_le_competitor f L ξ (PeriodicCorrector.zero m n p L)

private theorem volume_cube_nat (n L : ℕ) :
    volume (cube n L) = ENNReal.ofReal ((L : ℝ) ^ n) := by
  have hc : cube n (L : ℝ) = pi univ (fun _ : Fin n => Ioo (0 : ℝ) L) := by
    ext x
    simp [cube, GClosure.Foundations.supercellOpen]
  rw [hc]
  change Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
    (pi univ (fun _ : Fin n => Ioo (0 : ℝ) L)) = _
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo, ENNReal.ofReal_pow (Nat.cast_nonneg L)]

/-- The genuine cell infimum has the expected uniform finite bound from
the zero corrector and upper growth. No integrability of arbitrary
competitors, and no default value for divergent integrals, is used. -/
theorem cellEnergy_le_of_upper_growth {m n : ℕ} (p : ℝ≥0∞)
    (f : PeriodicDensity m n) {C : ℝ} (h : HasUpperPGrowth f p C)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) :
    cellEnergy p f L ξ ≤ ENNReal.ofReal (C * (1 + frobeniusNorm ξ ^ p.toReal)) := by
  let B := ENNReal.ofReal (C * (1 + frobeniusNorm ξ ^ p.toReal))
  let V := ENNReal.ofReal ((L : ℝ) ^ n)
  have hInt : integralEnergy f (cube n L) (fun _ => ξ) ≤ B * V := by
    calc
      integralEnergy f (cube n L) (fun _ => ξ) ≤ ∫⁻ _x in cube n L, B := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae h] with x hx
        exact ENNReal.ofReal_le_ofReal (hx ξ)
      _ = B * V := by rw [setLIntegral_const, volume_cube_nat]
  have hV : V ≠ 0 := by
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    exact pow_pos (Nat.cast_pos.mpr (by omega)) n
  calc
    cellEnergy p f L ξ ≤ V⁻¹ * integralEnergy f (cube n L) (fun _ => ξ) :=
      cellEnergy_le_zero_corrector p f L ξ
    _ ≤ V⁻¹ * (B * V) := mul_le_mul_of_nonneg_left hInt zero_le
    _ = B := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel hV ENNReal.ofReal_ne_top, mul_one]

theorem cellEnergy_ne_top_of_upper_growth {m n : ℕ} (p : ℝ≥0∞)
    (f : PeriodicDensity m n) {C : ℝ} (h : HasUpperPGrowth f p C)
    {L : ℕ} (hL : 1 ≤ L) (ξ : Mat m n) : cellEnergy p f L ξ ≠ ⊤ :=
  ne_of_lt ((cellEnergy_le_of_upper_growth p f h hL ξ).trans_lt ENNReal.ofReal_lt_top)

theorem homogenizedEnergy_ne_top_of_upper_growth {m n : ℕ} (p : ℝ≥0∞)
    (f : PeriodicDensity m n) {C : ℝ} (h : HasUpperPGrowth f p C)
    (ξ : Mat m n) : homogenizedEnergy p f ξ ≠ ⊤ :=
  ne_of_lt ((homogenizedEnergy_le_cellEnergy f (le_refl 1) ξ).trans_lt
    ((cellEnergy_le_of_upper_growth p f h (le_refl 1) ξ).trans_lt ENNReal.ofReal_lt_top))

/-- Sequential Γ-convergence for the genuine integral functionals on the
unit cube, in the weak topology of Sobolev data. The lower bound is explicitly
stable under subsequences, as required by compactness arguments. -/
structure SequentialGammaConverges {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (fSeq : ℕ → PeriodicDensity m n) (f : PeriodicDensity m n) : Prop where
  liminf : ∀ (u : SobolevMap m n (cube n 1) p)
    (v : ℕ → SobolevMap m n (cube n 1) p) (σ : ℕ → ℕ), StrictMono σ →
    WeaklyConverges v u →
    functional f (cube n 1) u ≤
      Filter.liminf (fun k => functional (fSeq (σ k)) (cube n 1) (v k)) atTop
  recovery : ∀ u : SobolevMap m n (cube n 1) p,
    ∃ v : ℕ → SobolevMap m n (cube n 1) p, WeaklyConverges v u ∧
      Filter.limsup (fun k => functional (fSeq k) (cube n 1) (v k)) atTop ≤
        functional f (cube n 1) u

/-- The two halves of Γ-convergence give an actual recovery sequence with
convergent extended energy. No existence or energy estimate is assumed beyond
the defining Γ-convergence hypotheses. -/
theorem SequentialGammaConverges.exists_recovery_energy_tendsto {m n : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {fSeq : ℕ → PeriodicDensity m n}
    {f : PeriodicDensity m n} (h : SequentialGammaConverges p fSeq f)
    (u : SobolevMap m n (cube n 1) p) :
    ∃ v : ℕ → SobolevMap m n (cube n 1) p, WeaklyConverges v u ∧
      Tendsto (fun k => functional (fSeq k) (cube n 1) (v k)) atTop
        (𝓝 (functional f (cube n 1) u)) := by
  obtain ⟨v, hv, he⟩ := h.recovery u
  refine ⟨v, hv, tendsto_of_le_liminf_of_limsup_le ?_ he⟩
  exact h.liminf u v id strictMono_id hv

end GClosure.Homogenization.Variational
