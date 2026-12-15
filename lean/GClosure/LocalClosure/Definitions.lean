module

public import GClosure.Homogenization.RegistryCorollary

@[expose] public section

/-!
# Sections 6–7: definitions and registered statements

Structure-free definitions (in the vocabulary of `Homogenization/RegistryStatement.lean`) for
the local `G`-closure of Section 6 and the uniform finite-supercell approximation of Section 7.
The definitions for local G-closure are repeated in `Statements.lean`.

Proved elsewhere in `GClosure/LocalClosure/`: `LocalizedGClassSubsetPeriodicClosure`
(the inclusion `𝒢_θ ⊆ G_θ` of Theorem 1.1 for realizations on the unit cube) and
`UniformFiniteSupercellApproximation` (the claim (7.2), `eq:finite-family`, in the proof of
Corollary 7.1).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 5. Local $G$-closure (Section 6) and uniform finite-supercell approximation (Section 7) -/

/-- The class $\mathcal{F}(\alpha, p)$ of continuous $x$-independent densities
$W : \mathbb{R}^{m\times n} \to [0, \infty)$ with $\alpha_1 |A|^p - \alpha_2 \le W(A) \le
\alpha_3 (1 + |A|^p)$. -/
def InGrowthClass {m n : ℕ} (p : ℝ≥0∞) (α₁ α₂ α₃ : ℝ) (W : Mat m n → ℝ) : Prop :=
  0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ Continuous W ∧
  ∀ A, 0 ≤ W A ∧ α₁ * matNorm A ^ p.toReal - α₂ ≤ W A ∧ W A ≤ α₃ * (1 + matNorm A ^ p.toReal)

/-- The mixture density $W_\chi(x, \xi) = W^{(\chi(x))}(\xi)$ of the constituents
$W^{(1)}, \dots, W^{(N)}$ for a phase map $\chi : \mathbb{R}^n \to \{1, \dots, N\}$ (the phase
partition is $\chi^{(i)} = \mathbf{1}_{\{\chi = i\}}$). -/
def mixtureDensity {m n N : ℕ} (W : Fin N → Mat m n → ℝ) (χ : Vec n → Fin N) :
    Vec n → Mat m n → ℝ :=
  fun x A => W (χ x) A

/-- The volume fraction $\int_Q \chi^{(i)}\,dx$ of phase $i$ in the unit cube $Q = (0,1)^n$. -/
noncomputable def phaseFraction {n N : ℕ} (χ : Vec n → Fin N) (i : Fin N) : ℝ :=
  (MeasureTheory.volume (supercellOpen n 1 ∩ χ ⁻¹' {i})).toReal

/-- A fraction vector $\theta \in [0,1]^N$ with $\sum_i \theta^{(i)} = 1$. -/
def IsFractionVector {N : ℕ} (θ : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1

/-- Sequential $\Gamma$-convergence, in the weak topology of $W^{1,p}(U; \mathbb{R}^m)$ on an open
set $U$, of $u \mapsto \int_U f_k(x, \nabla u)\,dx$ to $u \mapsto \int_U f(x, \nabla u)\,dx$. -/
def GammaConvergesOn {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : Set (Vec n))
    (fSeq : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ) : Prop :=
  (∀ (u : SobolevPair m n U p) (v : ℕ → SobolevPair m n U p) (σ : ℕ → ℕ), StrictMono σ →
      SobolevWeaklyConverges v u →
      integralFunctional f U u.val.2 ≤
        Filter.liminf (fun k => integralFunctional (fSeq (σ k)) U (v k).val.2) Filter.atTop) ∧
  (∀ u : SobolevPair m n U p,
    ∃ v : ℕ → SobolevPair m n U p, SobolevWeaklyConverges v u ∧
      Filter.limsup (fun k => integralFunctional (fSeq k) U (v k).val.2) Filter.atTop ≤
        integralFunctional f U u.val.2)

/-- Weak-star convergence in $L^\infty(\Omega)$ of the phase indicators $\chi_k^{(i)}$ to
$\theta^{(i)}$: convergence against every $\psi \in L^1(\Omega)$. -/
def PhaseWeakStarConverges {n N : ℕ} (Ω : Set (Vec n)) (χ : ℕ → Vec n → Fin N)
    (θ : Vec n → Fin N → ℝ) : Prop :=
  ∀ (i : Fin N) (ψ : Vec n → ℝ), MeasureTheory.IntegrableOn ψ Ω MeasureTheory.volume →
    Filter.Tendsto (fun k => ∫ x in Ω ∩ χ k ⁻¹' {i}, ψ x ∂MeasureTheory.volume) Filter.atTop
      (nhds (∫ x in Ω, θ x i * ψ x ∂MeasureTheory.volume))

/-- The class $\mathcal{G}_\theta(\Omega)$: densities $W^* \in \mathcal{F}(\alpha, p)$ for which
there are phase maps $\chi_k$ on $\Omega$ with $\chi_k \overset{*}{\rightharpoonup} \theta$ whose
mixture functionals $\Gamma$-converge to $u \mapsto \int_A W^*(\nabla u)\,dx$ on every open
$A \subseteq \Omega$ (localized effective density). -/
def LocalizedGClass {m n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ)
    (W : Fin N → Mat m n → ℝ) (Ω : Set (Vec n)) (θ : Fin N → ℝ) : Set (Mat m n → ℝ) :=
  {Wstar | InGrowthClass p α₁ α₂ α₃ Wstar ∧
    ∃ χ : ℕ → Vec n → Fin N, (∀ k, Measurable (χ k)) ∧
      PhaseWeakStarConverges Ω χ (fun _ => θ) ∧
      ∀ A : Set (Vec n), IsOpen A → A ⊆ Ω →
        GammaConvergesOn p A (fun k => mixtureDensity W (χ k)) (fun _ => Wstar)}

/-- The class $P_\theta$ of periodic homogenized densities $(W_\chi)_{\mathrm{hom}}$ of
$Q$-periodic phase maps $\chi$ with volume fractions exactly $\theta$. -/
def PeriodicHomogenizedClass {m n N : ℕ} (p : ℝ≥0∞) (W : Fin N → Mat m n → ℝ)
    (θ : Fin N → ℝ) : Set (Mat m n → ℝ) :=
  {V | ∃ χ : Vec n → Fin N, Measurable χ ∧ IsPeriodicOnSupercell 1 χ ∧
    (∀ i, phaseFraction χ i = θ i) ∧
    ∀ ξ, V ξ = (homogenizedEnergy p (mixtureDensity W χ) ξ).toReal}

/-- The class $G_\theta$: pointwise limits in $\mathcal{F}(\alpha, p)$ of sequences in
$P_\theta$. -/
def PeriodicClosureClass {m n N : ℕ} (p : ℝ≥0∞) (α₁ α₂ α₃ : ℝ)
    (W : Fin N → Mat m n → ℝ) (θ : Fin N → ℝ) : Set (Mat m n → ℝ) :=
  {V | InGrowthClass p α₁ α₂ α₃ V ∧
    ∃ Vk : ℕ → Mat m n → ℝ, (∀ k, Vk k ∈ PeriodicHomogenizedClass p W θ) ∧
      ∀ ξ, Filter.Tendsto (fun k => Vk k ξ) Filter.atTop (nhds (V ξ))}

/-- **Theorem 1.1, inclusion $\mathcal{G}_\theta \subseteq G_\theta$** (a consequence of
Theorem 2.1), for realizations on the unit cube: every density that is the localized effective
density on $Q$ of mixtures with $\chi_k \overset{*}{\rightharpoonup} \theta$ is a pointwise
limit of periodic homogenized densities with volume fractions exactly $\theta$. -/
def LocalizedGClassSubsetPeriodicClosure : Prop :=
  ∀ (m n N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < n → 1 < p → p < ⊤ →
    ∀ (α₁ α₂ α₃ : ℝ) (W : Fin N → Mat m n → ℝ) (θ : Fin N → ℝ),
      (∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) → IsFractionVector θ →
      LocalizedGClass p α₁ α₂ α₃ W (supercellOpen n 1) θ ⊆ PeriodicClosureClass p α₁ α₂ α₃ W θ

/-- **Claim (7.2), `eq:finite-family`, in the proof of Corollary 7.1 (qualitative uniform
finite-supercell approximation)**.
For every $\xi$ and $\tau > 0$ there is $J$ such that
$\min_{1 \le j \le J} c_j(f, \xi) \le f_{\mathrm{hom}}(\xi) + \tau$ for every
$f \in \mathcal{F}(\alpha, p, Q)$. (The inequality $f_{\mathrm{hom}} \le c_j$ holds by
definition.) -/
def UniformFiniteSupercellApproximation : Prop :=
  ∀ (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ (α₁ α₂ α₃ : ℝ),
    ∀ (ξ : Mat m n) (τ : ℝ), 0 < τ → ∃ J : ℕ, 1 ≤ J ∧
      ∀ f : Vec n → Mat m n → ℝ, IsPeriodicCaratheodoryDensity f → HasPGrowth f p α₁ α₂ α₃ →
        (⨅ j : {j : ℕ // 1 ≤ j ∧ j ≤ J}, cellEnergy p f j.val ξ) ≤
          homogenizedEnergy p f ξ + ENNReal.ofReal τ

end GClosure.Registry
