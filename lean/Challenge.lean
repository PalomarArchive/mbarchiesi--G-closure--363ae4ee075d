module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-!
# Challenge

The statement file for the comparator check of Palomar. It imports only Mathlib.
Everything from the line `open MeasureTheory Set Filter Topology` to
`end GClosureStatements` is a verbatim copy of `Statements.lean`, so the
definitions in the namespace `GClosureStatements` are the ones used by
`Main.lean`. The namespace `GClosureChallenge` at the end states each of the
eighteen propositions of `MainGoal`, and `MainGoal` itself, as a theorem whose
proof is a deliberate `sorry`. `Solution.lean` proves the same theorems from the
library. The documentation of `Statements.lean` follows.
-/

/-!
# Statements

The statements of the Lean formalisation of

  M. Barchiesi, *The local character of G-closure for nonconvex integral functionals*
  (`G_closure.tex`, version of 13 December 2026).

This file imports only Mathlib. It defines the eighteen propositions listed below,
the mathematical hypotheses used in their statements, and their conjunction `MainGoal`.
Fifteen propositions are independent of all the listed hypotheses. The other three
take localized compactness as an explicit premise. The file `Main.lean` proves
`main_goal : MainGoal`.

Numbers of theorems and equations are those of `G_closure.aux`.

| Paper | Statement here | Relative to |
|---|---|---|
| Theorem 2.1 | `Theorem_2_1` | - |
| Corollary 2.2 | `Corollary_2_2` | - |
| Section 6, after (6.2) | `DomainIndependence` | - |
| Theorem 1.1, `𝒢_θ ⊆ G_θ` | `Theorem_1_1_inclusion` | - |
| Theorem 1.1, `𝒢_θ = G_θ` (6.6) | `Theorem_1_1_identity` | H1 |
| Theorem 1.1, (i) ⇔ (ii) | `Theorem_1_1_local` | H1 |
| Corollary 6.3 | `Corollary_6_3_closure`, `Corollary_6_3` | -, H1 |
| Corollary 7.1 | `Corollary_7_1` | - |
| Corollary 7.2 | `Corollary_7_2` | - |
| Theorem 1.2 | `Theorem_1_2_constituents`, `_hom_zero`, `_attained`, `_upper`, `_positive`, `_envelope` | - |
| Theorem 1.2, lower bound in (1.3) | `Theorem_1_2_lower` | - |
| Corollary 8.4, finite-family error | `Corollary_8_4` | - |

The sole literature assumption is H1 `LocalizedGammaCompactnessStrong`.
The theorem `GClosureMain.geometricRigidity` proves H9 for every domain specified below.
In namespace `GClosureMain`, `periodicHomogenization_of_compactness` derives H2 from H1.
The theorems
`quasiconvexStability`, `gammaDiagonalProperty`, `freezingLemma`, `effectiveDensityQuasiconvex`
and `quasiconvexLocallyLipschitz` prove H3 through H7 in their original forms.
Section 7 uses
a finite cover of bounded-slope maps and their energies, so H8 is no longer needed.

**Exponent range.** H1 and its consequence H2 depend on the
dimensions, the exponent `p` and the growth constants. Each of them begins
with the hypotheses `1 < p` and `p < ⊤`, so it asserts nothing unless `1 < p < ∞`. Two
audits of this file, made before that restriction was added, sketched counterexamples to
the propositions without it, for suitable dimensions and growth constants: to H1, H2, H4
at `p = 1` and to H1, H2, H4, H6 at `p = ∞`. The sketches are not formalised. Every
statement of this file that uses these hypotheses takes them at its own
exponent, which satisfies `1 < p < ∞`.

**Conventions that matter when reading the definitions.** Energies are lower Lebesgue
integrals of `ENNReal.ofReal (f x (G x))` with values in `[0, ∞]`. The predicates
`phaseFraction` and `PhaseWeakStarConverges` have their usual meaning for measurable phase
maps and for measurable bounded targets; every statement that uses them has measurable
phase maps (as a hypothesis, or for the explicit phase map of Section 8 as a conclusion)
and a target that is constant or measurable with values in the simplex.
The real supremum that defines `quasiconvexEnvelope` is `0` when there is no quasiconvex
minorant; in this file the envelope is applied only to nonnegative functions, for which
the constant `0` is a minorant.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix Pointwise

namespace GClosureStatements

/-! ## 1. Vectors, matrices, weak gradients -/

abbrev Vec (d : ℕ) := Fin d → ℝ

/-- The $i$-th standard basis vector $e_i \in \mathbb{R}^d$. -/
noncomputable def basisVec {d : ℕ} (i : Fin d) : Vec d :=
  Pi.single i (1 : ℝ)

/-- Matrix space $\mathbb{R}^{m\times n}$, represented as `Matrix (Fin m) (Fin n) ℝ`. -/
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- Euclidean norm $|v| = \bigl(\sum_{i=1}^m |v_i|^2\bigr)^{1/2}$ on $\mathbb{R}^m$. -/
noncomputable def vecNorm {m : ℕ} (v : Vec m) : ℝ :=
  Real.sqrt (∑ i : Fin m, (v i) ^ 2)

/-- Euclidean (Frobenius) norm $|\xi| = \bigl(\sum_{i,j} |\xi_{ij}|^2\bigr)^{1/2}$ on $\mathbb{R}^{m\times n}$. -/
noncomputable def matNorm {m n : ℕ} (ξ : Mat m n) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (ξ i j) ^ 2)

/-- Action of a matrix $\xi \in \mathbb{R}^{m\times n}$ on a vector $x \in \mathbb{R}^n$. -/
def matVecMul {m n : ℕ} (ξ : Mat m n) (x : Vec n) : Vec m :=
  fun i => ∑ j : Fin n, ξ i j * x j

/-- The $j$-th column of a matrix $A \in \mathbb{R}^{m\times n}$ as a vector in $\mathbb{R}^m$. -/
def matCol {m n : ℕ} (A : Mat m n) (j : Fin n) : Vec m :=
  fun i => A i j

/-- The open cube $(0, L)^d \subset \mathbb{R}^d$ of side length $L \in \mathbb{R}$. -/
def supercellOpen (d : ℕ) (L : ℝ) : Set (Vec d) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) L}

/-- `gi` is the distributional weak $i$-th partial derivative of `u` on an open set $U \subset \mathbb{R}^d$. -/
def HasWeakPartialDerivOn {d : ℕ} (U : Set (Vec d)) (i : Fin d)
    (u gi : Vec d → ℝ) : Prop :=
  ∀ φ : Vec d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ U →
    ∫ x in U, u x * (fderiv ℝ φ x) (basisVec i) ∂MeasureTheory.volume =
      -∫ x in U, gi x * φ x ∂MeasureTheory.volume

/-- `Du` is the distributional weak gradient of `u` on $U \subset \mathbb{R}^d$. -/
def HasWeakGradientOn {d : ℕ} (U : Set (Vec d)) (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, HasWeakPartialDerivOn U i u (fun x => Du x i)

/-- Periodicity of $g : \mathbb{R}^n \to \alpha$ with integer period $j$ in every coordinate direction. -/
def IsPeriodicOnSupercell {n : ℕ} {α : Type*} (j : ℕ) (g : Vec n → α) : Prop :=
  ∀ (x : Vec n) (i : Fin n), g (x + Pi.single i (j : ℝ)) = g x

/-! ## 2. Polyconvexity, $\mathrm{SO}(2)$ and the quasiconvex envelope -/

/-- A $2\times 2$ matrix density $g : \mathbb{R}^{2\times 2} \to \mathbb{R}$ is polyconvex if there
exists a convex function $\Phi : \mathbb{R}^{2\times 2} \times \mathbb{R} \to \mathbb{R}$ such that
$g(A) = \Phi(A, \det A)$ for all $A \in \mathbb{R}^{2\times 2}$. -/
def IsPolyconvex2D (g : Mat 2 2 → ℝ) : Prop :=
  ∃ Φ : (Mat 2 2 × ℝ) → ℝ, ConvexOn ℝ Set.univ Φ ∧ ∀ A : Mat 2 2, g A = Φ (A, Matrix.det A)

/-- Membership in the special orthogonal group $\mathrm{SO}(2)$: $R^T R = I$ and $\det R = 1$. -/
def IsSO2 (R : Mat 2 2) : Prop :=
  R.transpose * R = 1 ∧ Matrix.det R = 1

/-- Classical Fréchet gradient matrix $\nabla u(x) \in \mathbb{R}^{m\times n}$ of a map
$u : \mathbb{R}^n \to \mathbb{R}^m$ at $x \in \mathbb{R}^n$. -/
noncomputable def gradMatrix {m n : ℕ} (u : Vec n → Vec m) (x : Vec n) : Mat m n :=
  fun a b => (fderiv ℝ (fun y => u y a) x) (Pi.single b 1)

/-- Compactly supported Lipschitz test maps $\varphi : \mathbb{R}^n \to \mathbb{R}^m$ vanishing
outside $Q = (0,1)^n$ ($W^{1,\infty}_0(Q;\mathbb{R}^m)$). -/
def ZeroBoundaryLipschitz (m n : ℕ) : Type :=
  {φ : Vec n → Vec m //
    (∃ K : ℝ≥0, LipschitzWith K φ) ∧ (∀ x ∉ supercellOpen n 1, φ x = 0)}

/-- A function $g : \mathbb{R}^{m\times n} \to \mathbb{R}$ is quasiconvex if for every matrix
$\xi \in \mathbb{R}^{m\times n}$ and every test map $\varphi \in W^{1,\infty}_0(Q;\mathbb{R}^m)$
(a Lipschitz map vanishing outside $Q$) for which $x \mapsto g(\xi + \nabla\varphi(x))$ is integrable
on $Q$, $g(\xi) \le \int_Q g(\xi + \nabla\varphi(x))\,dx$. (For a continuous $g$ the integrability
condition always holds.) -/
def IsQuasiconvex {m n : ℕ} (g : Mat m n → ℝ) : Prop :=
  ∀ (ξ : Mat m n) (φ : ZeroBoundaryLipschitz m n),
    IntegrableOn (fun x => g (ξ + gradMatrix φ.val x)) (supercellOpen n 1) volume →
    g ξ ≤ ∫ x in supercellOpen n 1, g (ξ + gradMatrix φ.val x)

/-- The quasiconvex envelope $\mathcal{Q}h(\xi)$ of $h : \mathbb{R}^{m\times n} \to \mathbb{R}$,
defined as the supremum of all quasiconvex minorants $g \le h$. If $h$ has no quasiconvex
minorant the value is $0$ (the real supremum of the empty set); this cannot happen for $h \ge 0$. -/
noncomputable def quasiconvexEnvelope {m n : ℕ} (h : Mat m n → ℝ) (ξ : Mat m n) : ℝ :=
  sSup {val : ℝ | ∃ g : Mat m n → ℝ, IsQuasiconvex g ∧ (∀ A, g A ≤ h A) ∧ val = g ξ}
/-! ## 3. Continuity of periodic homogenization (Theorem 2.1, Corollary 2.2) -/

/-- A pair $(u, Du)$ is a vector-valued Sobolev map in $W^{1,p}(U; \mathbb{R}^m)$: every component
of $u$ and every entry of $Du$ lies in $L^p(U)$, and each row of $Du$ is the distributional
gradient on $U$ of the corresponding component of $u$. -/
def IsSobolevPair {m n : ℕ} (U : Set (Vec n)) (p : ℝ≥0∞)
    (u : Vec n → Vec m) (Du : Vec n → Mat m n) : Prop :=
  (∀ a : Fin m, MeasureTheory.MemLp (fun x => u x a) p (MeasureTheory.volume.restrict U)) ∧
  (∀ (a : Fin m) (i : Fin n),
    MeasureTheory.MemLp (fun x => Du x a i) p (MeasureTheory.volume.restrict U)) ∧
  (∀ a : Fin m, HasWeakGradientOn U (fun x => u x a) (fun x i => Du x a i))

/-- Sobolev maps $W^{1,p}(U; \mathbb{R}^m)$, as pairs (map, weak gradient). -/
def SobolevPair (m n : ℕ) (U : Set (Vec n)) (p : ℝ≥0∞) : Type :=
  {q : (Vec n → Vec m) × (Vec n → Mat m n) // IsSobolevPair U p q.1 q.2}

/-- The finite product of $L^p(U)$ spaces containing a map and all its partial derivatives. -/
abbrev SobolevLpData (m n : ℕ) (U : Set (Vec n)) (p : ℝ≥0∞) : Type :=
  (Fin m → MeasureTheory.Lp ℝ p (MeasureTheory.volume.restrict U)) ×
    (Fin m → Fin n → MeasureTheory.Lp ℝ p (MeasureTheory.volume.restrict U))

/-- The $L^p$ classes of the components of a Sobolev map and of the entries of its gradient. -/
noncomputable def SobolevPair.lpData {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (u : SobolevPair m n U p) : SobolevLpData m n U p :=
  (fun a => (u.property.1 a).toLp (fun x => u.val.1 x a),
    fun a i => (u.property.2.1 a i).toLp (fun x => u.val.2 x a i))

/-- Weak convergence $v_k \rightharpoonup u$ in $W^{1,p}(U; \mathbb{R}^m)$: convergence of the maps
and of all partial derivatives in the weak topology of the product of $L^p(U)$ spaces. -/
def SobolevWeaklyConverges {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : ℕ → SobolevPair m n U p) (u : SobolevPair m n U p) : Prop :=
  Filter.Tendsto (fun k => toWeakSpace ℝ (SobolevLpData m n U p) (v k).lpData)
    Filter.atTop (nhds (toWeakSpace ℝ (SobolevLpData m n U p) u.lpData))

/-- A nonnegative $Q$-periodic Carathéodory density $f : \mathbb{R}^n \times \mathbb{R}^{m\times n}
\to \mathbb{R}$: nonnegative and continuous in the matrix variable for a.e. $x$, measurable in $x$,
and exactly $1$-periodic in $x$. -/
def IsPeriodicCaratheodoryDensity {m n : ℕ} (f : Vec n → Mat m n → ℝ) : Prop :=
  (∀ᵐ x ∂MeasureTheory.volume, ∀ A, 0 ≤ f x A) ∧
  (∀ A, AEMeasurable (fun x => f x A) MeasureTheory.volume) ∧
  (∀ᵐ x ∂MeasureTheory.volume, Continuous (f x)) ∧
  (∀ A x (i : Fin n), f (x + Pi.single i 1) A = f x A)

/-- Upper $p$-growth $f(x, A) \le C (1 + |A|^p)$ for a.e. $x$ and every $A$. -/
def HasUpperPGrowth {m n : ℕ} (f : Vec n → Mat m n → ℝ) (p : ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ᵐ x ∂MeasureTheory.volume, ∀ A, f x A ≤ C * (1 + matNorm A ^ p.toReal)

/-- The growth class $\mathcal{F}(\alpha, p, Q)$: $\alpha_1 |A|^p - \alpha_2 \le f(x, A) \le
\alpha_3 (1 + |A|^p)$ for a.e. $x$ and every $A$, with $\alpha_1, \alpha_2, \alpha_3 > 0$. -/
def HasPGrowth {m n : ℕ} (f : Vec n → Mat m n → ℝ) (p : ℝ≥0∞) (α₁ α₂ α₃ : ℝ) : Prop :=
  0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧
  (∀ᵐ x ∂MeasureTheory.volume, ∀ A, α₁ * matNorm A ^ p.toReal - α₂ ≤ f x A) ∧
  HasUpperPGrowth f p α₃

/-- The extended-real energy $\int_U f(x, G(x))\,dx \in [0, \infty]$ of a matrix field $G$. -/
noncomputable def integralFunctional {m n : ℕ} (f : Vec n → Mat m n → ℝ)
    (U : Set (Vec n)) (G : Vec n → Mat m n) : ℝ≥0∞ :=
  ∫⁻ x in U, ENNReal.ofReal (f x (G x)) ∂MeasureTheory.volume

/-- Sequential $\Gamma$-convergence, in the weak topology of $W^{1,p}(Q; \mathbb{R}^m)$ on the unit
cube $Q = (0,1)^n$, of $u \mapsto \int_Q f_k(x, \nabla u)\,dx$ to $u \mapsto \int_Q f(x, \nabla u)\,dx$:
the liminf inequality along every weakly convergent sequence (and every subsequence of the
densities), and existence of a weakly convergent recovery sequence. -/
def GammaConvergesOnUnitCube {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (fSeq : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ) : Prop :=
  (∀ (u : SobolevPair m n (supercellOpen n 1) p)
      (v : ℕ → SobolevPair m n (supercellOpen n 1) p) (σ : ℕ → ℕ), StrictMono σ →
      SobolevWeaklyConverges v u →
      integralFunctional f (supercellOpen n 1) u.val.2 ≤
        Filter.liminf (fun k => integralFunctional (fSeq (σ k)) (supercellOpen n 1) (v k).val.2)
          Filter.atTop) ∧
  (∀ u : SobolevPair m n (supercellOpen n 1) p,
    ∃ v : ℕ → SobolevPair m n (supercellOpen n 1) p, SobolevWeaklyConverges v u ∧
      Filter.limsup (fun k => integralFunctional (fSeq k) (supercellOpen n 1) (v k).val.2)
        Filter.atTop ≤ integralFunctional f (supercellOpen n 1) u.val.2)

/-- Admissible correctors $W^{1,p}_{\mathrm{per}}(LQ; \mathbb{R}^m)$: $L$-periodic pairs
$(\varphi, D\varphi)$ on $\mathbb{R}^n$, locally in $L^p$, with $D\varphi$ the distributional gradient
of $\varphi$ on all of $\mathbb{R}^n$. -/
def IsPeriodicSobolevCorrector {m n : ℕ} (p : ℝ≥0∞) (L : ℕ)
    (φ : Vec n → Vec m) (Dφ : Vec n → Mat m n) : Prop :=
  IsPeriodicOnSupercell L φ ∧
  IsPeriodicOnSupercell L Dφ ∧
  (∀ R > 0, ∀ a : Fin m, MeasureTheory.MemLp (fun x => φ x a) p
    (MeasureTheory.volume.restrict {x : Vec n | ∀ i, x i ∈ Set.Ioo (-R) R})) ∧
  (∀ R > 0, ∀ (a : Fin m) (i : Fin n), MeasureTheory.MemLp (fun x => Dφ x a i) p
    (MeasureTheory.volume.restrict {x : Vec n | ∀ i, x i ∈ Set.Ioo (-R) R})) ∧
  (∀ a : Fin m, HasWeakGradientOn Set.univ (fun x => φ x a) (fun x i => Dφ x a i))

def PeriodicSobolevCorrector (m n : ℕ) (p : ℝ≥0∞) (L : ℕ) : Type :=
  {q : (Vec n → Vec m) × (Vec n → Mat m n) // IsPeriodicSobolevCorrector p L q.1 q.2}

/-- The supercell formula $c_L(f, \xi) = \inf_{\varphi \in W^{1,p}_{\mathrm{per}}(LQ)}
L^{-n} \int_{(0,L)^n} f(x, \xi + \nabla\varphi(x))\,dx$, with values in $[0, \infty]$. -/
noncomputable def cellEnergy {m n : ℕ} (p : ℝ≥0∞) (f : Vec n → Mat m n → ℝ)
    (L : ℕ) (ξ : Mat m n) : ℝ≥0∞ :=
  ⨅ φ : PeriodicSobolevCorrector m n p L,
    (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ *
      integralFunctional f (supercellOpen n L) (fun x => ξ + φ.val.2 x)

/-- The homogenized density $f_{\mathrm{hom}}(\xi) = \inf_{L \ge 1} c_L(f, \xi)$. -/
noncomputable def homogenizedEnergy {m n : ℕ} (p : ℝ≥0∞) (f : Vec n → Mat m n → ℝ)
    (ξ : Mat m n) : ℝ≥0∞ :=
  ⨅ L : {L : ℕ // 1 ≤ L}, cellEnergy p f L.val ξ

/-- **Theorem 2.1 (continuity of periodic homogenization).** For $1 < p < \infty$, densities
$f_k \in \mathcal{F}(\alpha, p, Q)$ and a nonnegative periodic Carathéodory density $f$ with upper
$p$-growth: if $\int_Q f_k(x, \nabla u)\,dx$ $\Gamma$-converges to $\int_Q f(x, \nabla u)\,dx$ weakly in
$W^{1,p}(Q; \mathbb{R}^m)$, then $(f_k)_{\mathrm{hom}}(\xi) \to f_{\mathrm{hom}}(\xi)$ and
$c_L(f_k, \xi) \to c_L(f, \xi)$ for every $\xi$ and every $L \ge 1$. -/
def Theorem_2_1 : Prop :=
  ∀ (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ (fSeq : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ) (α₁ α₂ α₃ C_f : ℝ),
      (∀ k, IsPeriodicCaratheodoryDensity (fSeq k)) → IsPeriodicCaratheodoryDensity f →
      (∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) → HasUpperPGrowth f p C_f →
      GammaConvergesOnUnitCube p fSeq f →
      ∀ ξ : Mat m n,
        Filter.Tendsto (fun k => homogenizedEnergy p (fSeq k) ξ) Filter.atTop
          (nhds (homogenizedEnergy p f ξ)) ∧
        ∀ L : ℕ, 1 ≤ L →
          Filter.Tendsto (fun k => cellEnergy p (fSeq k) L ξ) Filter.atTop
            (nhds (cellEnergy p f L ξ))

/-- **Corollary 2.2 (homogeneous effective density).** Under the hypotheses of Theorem 2.1, if
the $\Gamma$-limit density is independent of $x$, $f(x, \xi) = W^*(\xi)$, then
$(f_k)_{\mathrm{hom}}(\xi) \to W^*(\xi)$ for every $\xi$; moreover $c_L(f_k, \xi) \to W^*(\xi)$ for
every fixed $L \ge 1$. -/
def Corollary_2_2 : Prop :=
  ∀ (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ (fSeq : ℕ → Vec n → Mat m n → ℝ) (W : Mat m n → ℝ) (α₁ α₂ α₃ C_f : ℝ),
      (∀ k, IsPeriodicCaratheodoryDensity (fSeq k)) →
      IsPeriodicCaratheodoryDensity (fun _ : Vec n => W) →
      (∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) → HasUpperPGrowth (fun _ : Vec n => W) p C_f →
      GammaConvergesOnUnitCube p fSeq (fun _ : Vec n => W) →
      ∀ ξ : Mat m n,
        Filter.Tendsto (fun k => homogenizedEnergy p (fSeq k) ξ) Filter.atTop
          (nhds (ENNReal.ofReal (W ξ))) ∧
        ∀ L : ℕ, 1 ≤ L →
          Filter.Tendsto (fun k => cellEnergy p (fSeq k) L ξ) Filter.atTop
            (nhds (ENNReal.ofReal (W ξ)))
/-! ## 4. Mixtures and the classes $\mathcal{G}_\theta$, $P_\theta$, $G_\theta$ (Section 6) -/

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

/-- The volume fraction $\int_Q \chi^{(i)}\,dx$ of phase $i$ in the unit cube $Q = (0,1)^n$.
(The usual meaning requires $\chi$ measurable; the statements that use it assume this, or
prove it for the explicit phase map of Section 8.) -/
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
$\theta^{(i)}$: convergence against every $\psi \in L^1(\Omega)$. (The usual meaning requires the
phase maps measurable and $\theta$ measurable and bounded; the statements that use it assume
measurable phase maps and a constant, or measurable simplex-valued, target.) -/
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

/-! ## 5. Section 6 hypotheses and proved auxiliary results

H1 implies H2. Only H1 enters the statements as a premise. H3 through H7 are proved.
Each begins with the hypotheses `1 < p` and `p < ⊤`. All `Γ`-limits are sequential
`Γ`-limits in the weak topology of `W^{1,p}`. -/

/-- The open box `∏ᵢ (aᵢ, bᵢ)`. -/
def openBox {n : ℕ} (a b : Vec n) : Set (Vec n) :=
  {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}

/-- A nonempty open box. -/
def IsOpenBox {n : ℕ} (U : Set (Vec n)) : Prop :=
  ∃ a b : Vec n, (∀ i, a i < b i) ∧ U = openBox a b

/-- The class `𝓕(α, p, Ω)` of Carathéodory densities on `Ω`: measurable in `x` and in
`𝓕(α, p)` for almost every `x ∈ Ω`. -/
def InGrowthClassOn {m n : ℕ} (p : ℝ≥0∞) (α₁ α₂ α₃ : ℝ) (Ω : Set (Vec n))
    (f : Vec n → Mat m n → ℝ) : Prop :=
  (∀ A, AEMeasurable (fun x => f x A) (volume.restrict Ω)) ∧
  ∀ᵐ x ∂volume.restrict Ω, InGrowthClass p α₁ α₂ α₃ (f x)

/-- `W*` is the (localized) effective energy density of the phase maps `χ k` on `Ω`
(equation (6.1) of the paper): `Γ`-convergence on every open subset, for the full sequence. -/
def IsEffectiveDensity {m n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (W : Fin N → Mat m n → ℝ)
    (Ω : Set (Vec n)) (χ : ℕ → Vec n → Fin N) (Wstar : Vec n → Mat m n → ℝ) : Prop :=
  ∀ A : Set (Vec n), IsOpen A → A ⊆ Ω →
    GammaConvergesOn p A (fun k => mixtureDensity W (χ k)) Wstar

/-- Every `u ∈ W^{1,p}(U)` has a recovery sequence for `fSeq → f` on `U` that converges to `u`
weakly in `W^{1,p}(U)` and strongly in `L^p(U)`. -/
def StrongRecovery {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : Set (Vec n))
    (fSeq : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ) : Prop :=
  ∀ u : SobolevPair m n U p,
    ∃ v : ℕ → SobolevPair m n U p, SobolevWeaklyConverges v u ∧
      (∀ a : Fin m, Tendsto (fun k => ∫⁻ x in U,
        ENNReal.ofReal (|(v k).val.1 x a - u.val.1 x a| ^ p.toReal)) atTop (𝓝 0)) ∧
      Filter.limsup (fun k => integralFunctional (fSeq k) U (v k).val.2) Filter.atTop ≤
        integralFunctional f U u.val.2

/-- **Hypothesis (literature): localized `Γ`-compactness with integral representation**, in the
strong `L^p` form of the literature. Every sequence in `𝓕(α, p, Ω)` has a subsequence whose
functionals `Γ`-converge, on every open `A ⊆ Ω` simultaneously, to the integral functional of one
density in `𝓕(α, p, Ω)`, with recovery sequences that converge strongly in `L^p(A)`.
Assumed only for `1 < p < ∞`: the definition begins with these two hypotheses. -/
def LocalizedGammaCompactnessStrong (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ (Ω : Set (Vec n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ fSeq : ℕ → Vec n → Mat m n → ℝ, (∀ k, InGrowthClassOn p α₁ α₂ α₃ Ω (fSeq k)) →
    ∃ (σ : ℕ → ℕ) (f : Vec n → Mat m n → ℝ), StrictMono σ ∧ InGrowthClassOn p α₁ α₂ α₃ Ω f ∧
      ∀ A : Set (Vec n), IsOpen A → A ⊆ Ω →
        GammaConvergesOn p A (fun k => fSeq (σ k)) f ∧ StrongRecovery p A (fun k => fSeq (σ k)) f

/-- **Periodic homogenization theorem (H2, derived from H1).** For a periodic density
`f ∈ 𝓕(α, p, Q)`, the multicell homogenized density `f_hom` is quasiconvex and belongs to
`𝓕(α, p)`, and for every sequence of integer scales `j k → ∞` the functionals
`u ↦ ∫_A f(j k x, ∇u) dx` `Γ`-converge to `u ↦ ∫_A f_hom(∇u) dx` on every bounded open set `A`.
Proved from localized compactness for `1 < p < ∞` in `PeriodicHomogenization.lean`. -/
def PeriodicHomogenizationTheorem (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ f : Vec n → Mat m n → ℝ, IsPeriodicCaratheodoryDensity f → HasPGrowth f p α₁ α₂ α₃ →
    InGrowthClass p α₁ α₂ α₃ (fun ξ => (homogenizedEnergy p f ξ).toReal) ∧
    IsQuasiconvex (fun ξ => (homogenizedEnergy p f ξ).toReal) ∧
    ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      ∀ A : Set (Vec n), IsOpen A → Bornology.IsBounded A →
        GammaConvergesOn p A (fun k x ξ => f ((j k : ℝ) • x) ξ)
          (fun _ ξ => (homogenizedEnergy p f ξ).toReal)

/-- **Stability of quasiconvex densities under pointwise convergence (former H3).**
If `V ℓ, V ∈ 𝓕(α, p, Ω)`, the `V ℓ (x, ·)` are quasiconvex and `V ℓ (x, ξ) → V (x, ξ)` for every
`ξ` and almost every `x ∈ Ω`, then `∫_A V ℓ (x, ∇u) dx` `Γ`-converges to `∫_A V(x, ∇u) dx` on
every open `A ⊆ Ω`.
Proved for `1 < p < ∞` in `QuasiconvexStability.lean`. -/
def QuasiconvexStability (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ (Ω : Set (Vec n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (V : ℕ → Vec n → Mat m n → ℝ) (Vlim : Vec n → Mat m n → ℝ),
      (∀ ℓ, InGrowthClassOn p α₁ α₂ α₃ Ω (V ℓ)) → InGrowthClassOn p α₁ α₂ α₃ Ω Vlim →
      (∀ ℓ, ∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (V ℓ x)) →
      (∀ᵐ x ∂volume.restrict Ω, ∀ ξ, Tendsto (fun ℓ => V ℓ x ξ) atTop (𝓝 (Vlim x ξ))) →
      ∀ A : Set (Vec n), IsOpen A → A ⊆ Ω → GammaConvergesOn p A V Vlim

/-- **Diagonal property of sequential Γ-convergence on a box (former H4).**
For `1 < p < ∞`, if the rows converge to `g ℓ` and the row limits converge to `h`,
a single sequence of thresholds works for every eventually dominating diagonal.
Proved in `GClosure/LocalClosure/GammaDiagonal.lean`. -/
def GammaDiagonalProperty (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ (U : Set (Vec n)), IsOpenBox U →
    ∀ (f : ℕ → ℕ → Vec n → Mat m n → ℝ) (g : ℕ → Vec n → Mat m n → ℝ)
      (h : Vec n → Mat m n → ℝ),
      (∀ ℓ j, InGrowthClassOn p α₁ α₂ α₃ U (f ℓ j)) → (∀ ℓ, InGrowthClassOn p α₁ α₂ α₃ U (g ℓ)) →
      InGrowthClassOn p α₁ α₂ α₃ U h →
      (∀ ℓ, GammaConvergesOn p U (f ℓ) (g ℓ)) → GammaConvergesOn p U g h →
      ∃ J : ℕ → ℕ, ∀ j : ℕ → ℕ, (∀ᶠ ℓ in atTop, J ℓ ≤ j ℓ) →
        GammaConvergesOn p U (fun ℓ => f ℓ (j ℓ)) h

/-- **Freezing lemma (H5, derived from H3).** Let `1 < p < ∞`, let `Ω` be bounded and open,
and let `f ∈ 𝓕(α, p, Ω)` with `f(x, ·)` quasiconvex for almost every `x ∈ Ω`.
For almost every `x₀ ∈ Ω` and every positive sequence `ρ ℓ → 0`, the densities
`(y, ξ) ↦ f(x₀ + ρ ℓ • y, ξ)` `Γ`-converge on the unit cube to `f(x₀, ·)`.
Only finitely many rescaled cubes can meet the complement of `Ω`, so the values of `f`
there do not affect the limit.
The theorem `freezingLemma` proves this using stability. -/
def FreezingLemma (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ (Ω : Set (Vec n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ f : Vec n → Mat m n → ℝ, InGrowthClassOn p α₁ α₂ α₃ Ω f →
    (∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (f x)) →
    ∀ᵐ x₀ ∂volume.restrict Ω, ∀ ρ : ℕ → ℝ, (∀ ℓ, 0 < ρ ℓ) → Tendsto ρ atTop (𝓝 0) →
      GammaConvergesOn p (supercellOpen n 1) (fun ℓ y ξ => f (x₀ + ρ ℓ • y) ξ) (fun _ => f x₀)

/-- **Localized `Γ`-limits have quasiconvex densities (former H6).** If densities of
`𝓕(α, p, Ω)` `Γ`-converge on every open subset of `Ω` to a density `f ∈ 𝓕(α, p, Ω)`, then
`f(x, ·)` is quasiconvex for almost every `x ∈ Ω` (weak lower semicontinuity of the limit).
Proved for `1 < p < ∞` by `effectiveDensityQuasiconvex`. -/
def EffectiveDensityQuasiconvex (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) : Prop :=
  1 < p → p < ⊤ →
  ∀ (Ω : Set (Vec n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (fSeq : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ),
      (∀ k, InGrowthClassOn p α₁ α₂ α₃ Ω (fSeq k)) → InGrowthClassOn p α₁ α₂ α₃ Ω f →
      (∀ A : Set (Vec n), IsOpen A → A ⊆ Ω → GammaConvergesOn p A fSeq f) →
      ∀ᵐ x ∂volume.restrict Ω, IsQuasiconvex (f x)

/-- **Uniform local Lipschitz estimate for quasiconvex functions (former H7)**, with
a constant depending only on the dimensions, the exponent and the growth constant:
`|V(ξ) - V(η)| ≤ C (1 + |ξ|^{p-1} + |η|^{p-1}) |ξ - η|`.
Proved for `1 < p < ∞` by `quasiconvexLocallyLipschitz`. -/
def QuasiconvexLocallyLipschitz (m n : ℕ) (p : ℝ≥0∞) : Prop :=
  1 < p → p < ⊤ →
  ∀ α₃ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Mat m n → ℝ, Continuous V → IsQuasiconvex V →
    (∀ ξ, 0 ≤ V ξ ∧ V ξ ≤ α₃ * (1 + matNorm ξ ^ p.toReal)) →
    ∀ ξ η, |V ξ - V η| ≤
      C * (1 + matNorm ξ ^ (p.toReal - 1) + matNorm η ^ (p.toReal - 1)) * matNorm (ξ - η)

/-! ## 6. Statements of Section 6 -/

/-- **Domain independence of $\mathcal{G}_\theta(\Omega)$** (Section 6, after equation (6.2)):
the class of localized effective densities does not depend on the nonempty bounded open set
$\Omega$. -/
def DomainIndependence : Prop :=
  ∀ (m n N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ (α₁ α₂ α₃ : ℝ) (W : Fin N → Mat m n → ℝ) (θ : Fin N → ℝ) (Ω Ω' : Set (Vec n)),
      IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      IsOpen Ω' → Bornology.IsBounded Ω' → Ω'.Nonempty →
      LocalizedGClass p α₁ α₂ α₃ W Ω θ = LocalizedGClass p α₁ α₂ α₃ W Ω' θ

/-- **Theorem 1.1, inclusion $\mathcal{G}_\theta \subseteq G_\theta$**, on every nonempty bounded
open set $\Omega$. No assumed result. -/
def Theorem_1_1_inclusion : Prop :=
  ∀ (m n N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < n → 1 < p → p < ⊤ →
    ∀ (α₁ α₂ α₃ : ℝ) (W : Fin N → Mat m n → ℝ) (θ : Fin N → ℝ),
      (∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) → IsFractionVector θ →
      ∀ Ω : Set (Vec n), IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
        LocalizedGClass p α₁ α₂ α₃ W Ω θ ⊆ PeriodicClosureClass p α₁ α₂ α₃ W θ

/-- **Theorem 1.1, identity $\mathcal{G}_\theta = G_\theta$** (equation (6.6)), on every nonempty
bounded open set $\Omega$, relative to H1. -/
def Theorem_1_1_identity : Prop :=
  ∀ (m n N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < n → 1 < p → p < ⊤ →
    ∀ (α₁ α₂ α₃ : ℝ),
      LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃ →
      ∀ (W : Fin N → Mat m n → ℝ) (θ : Fin N → ℝ),
        (∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) → IsFractionVector θ →
        ∀ Ω : Set (Vec n), IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
          LocalizedGClass p α₁ α₂ α₃ W Ω θ = PeriodicClosureClass p α₁ α₂ α₃ W θ

/-- **Theorem 1.1, local characterization (i) ⇔ (ii)**, relative to H1: for a nonempty
bounded open set $\Omega$, measurable fractions $\theta$ and $W^* \in \mathcal{F}(\alpha, p, \Omega)$,
there are partitions $\chi_k \overset{*}{\rightharpoonup} \theta$ with localized effective density
$W^*$ if and only if $W^*(x, \cdot) \in G_{\theta(x)}$ for almost every $x \in \Omega$. -/
def Theorem_1_1_local : Prop :=
  ∀ (m n N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < n → 1 < p → p < ⊤ →
    ∀ (α₁ α₂ α₃ : ℝ),
      LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃ →
      ∀ (W : Fin N → Mat m n → ℝ), (∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) →
      ∀ Ω : Set (Vec n), IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      ∀ θ : Vec n → Fin N → ℝ, (∀ i, AEMeasurable (fun x => θ x i) (volume.restrict Ω)) →
        (∀ᵐ x ∂volume.restrict Ω, IsFractionVector (θ x)) →
      ∀ Wstar : Vec n → Mat m n → ℝ, InGrowthClassOn p α₁ α₂ α₃ Ω Wstar →
        ((∃ χ : ℕ → Vec n → Fin N, (∀ k, Measurable (χ k)) ∧
            PhaseWeakStarConverges Ω χ θ ∧ IsEffectiveDensity p W Ω χ Wstar) ↔
          ∀ᵐ x ∂volume.restrict Ω, Wstar x ∈ PeriodicClosureClass p α₁ α₂ α₃ W (θ x))

/-- **Corollary 6.3, the implication that needs no assumed result**: if partitions
$\chi_k \overset{*}{\rightharpoonup} \theta$ on the unit cube $Q$ have mixture functionals that
$\Gamma$-converge on $Q$ to $u \mapsto \int_Q W^*(\nabla u)\,dx$, then $W^* \in G_\theta$.
(No $\Gamma$-convergence on the proper open subsets of $Q$ is assumed.) -/
def Corollary_6_3_closure : Prop :=
  ∀ (m n N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < n → 1 < p → p < ⊤ →
    ∀ (α₁ α₂ α₃ : ℝ) (W : Fin N → Mat m n → ℝ) (θ : Fin N → ℝ),
      (∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) → IsFractionVector θ →
      ∀ Wstar : Mat m n → ℝ, InGrowthClass p α₁ α₂ α₃ Wstar →
      ∀ χ : ℕ → Vec n → Fin N, (∀ k, Measurable (χ k)) →
        PhaseWeakStarConverges (supercellOpen n 1) χ (fun _ => θ) →
        GammaConvergesOn p (supercellOpen n 1) (fun k => mixtureDensity W (χ k))
          (fun _ => Wstar) →
        Wstar ∈ PeriodicClosureClass p α₁ α₂ α₃ W θ

/-- **Corollary 6.3 (homogeneous realizations on the unit cube)**, relative to H1: for
$W^* \in \mathcal{F}(\alpha, p)$, $W^* \in \mathcal{G}_\theta$ if and only if there are partitions
$\chi_k \overset{*}{\rightharpoonup} \theta$ on $Q$ whose mixture functionals $\Gamma$-converge
on $Q$ to $u \mapsto \int_Q W^*(\nabla u)\,dx$. (The class $\mathcal{G}_\theta$ is taken on
$\Omega = Q$; see `DomainIndependence`.) -/
def Corollary_6_3 : Prop :=
  ∀ (m n N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < n → 1 < p → p < ⊤ →
    ∀ (α₁ α₂ α₃ : ℝ),
      LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃ →
      ∀ (W : Fin N → Mat m n → ℝ) (θ : Fin N → ℝ),
        (∀ i, InGrowthClass p α₁ α₂ α₃ (W i)) → IsFractionVector θ →
        ∀ Wstar : Mat m n → ℝ, InGrowthClass p α₁ α₂ α₃ Wstar →
          (Wstar ∈ LocalizedGClass p α₁ α₂ α₃ W (supercellOpen n 1) θ ↔
            ∃ χ : ℕ → Vec n → Fin N, (∀ k, Measurable (χ k)) ∧
              PhaseWeakStarConverges (supercellOpen n 1) χ (fun _ => θ) ∧
              GammaConvergesOn p (supercellOpen n 1) (fun k => mixtureDensity W (χ k))
                (fun _ => Wstar))

/-! ## 7. Section 7: uniform finite-supercell approximation -/

/-- **Corollary 7.1 (uniform approximation by large supercells)**, equation (7.1).
Let $n > 0$ and $1 < p < \infty$. For every $\varepsilon > 0$ there is $L_0$ such that
$c_L(f, \xi) \le f_{\mathrm{hom}}(\xi) + \varepsilon \max\{1, |\xi|^p\}$ for every $L \ge L_0$,
every $f \in \mathcal{F}(\alpha, p, Q)$ and every $\xi$. (The inequality
$f_{\mathrm{hom}} \le c_L$ holds by definition.) -/
def Corollary_7_1 : Prop :=
  ∀ (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < n → 1 < p → p < ⊤ →
    ∀ (α₁ α₂ α₃ ε : ℝ), 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ f : Vec n → Mat m n → ℝ, IsPeriodicCaratheodoryDensity f → HasPGrowth f p α₁ α₂ α₃ →
        ∀ ξ : Mat m n, cellEnergy p f L ξ ≤
          homogenizedEnergy p f ξ + ENNReal.ofReal (ε * max 1 (matNorm ξ ^ p.toReal))

/-- **Corollary 7.2 (continuity uniform in the period)**, equation (7.3).
Assume $n > 0$ and the hypotheses of Theorem 2.1. For every $R$ and $\varepsilon > 0$
there is $k_0$ such that $|c_j(f_k, \xi) - c_j(f, \xi)| \le \varepsilon$ and
$|(f_k)_{\mathrm{hom}}(\xi) - f_{\mathrm{hom}}(\xi)| \le \varepsilon$ for all $k \ge k_0$, all
periods $j \ge 1$ and all $|\xi| \le R$. The absolute values are written as two inequalities
in $[0, \infty]$. -/
def Corollary_7_2 : Prop :=
  ∀ (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 0 < n → 1 < p → p < ⊤ →
    ∀ (fSeq : ℕ → Vec n → Mat m n → ℝ) (f : Vec n → Mat m n → ℝ) (α₁ α₂ α₃ C_f : ℝ),
      (∀ k, IsPeriodicCaratheodoryDensity (fSeq k)) → IsPeriodicCaratheodoryDensity f →
      (∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) → HasUpperPGrowth f p C_f →
      GammaConvergesOnUnitCube p fSeq f →
      ∀ (R ε : ℝ), 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ ξ : Mat m n, matNorm ξ ≤ R →
        (∀ j : ℕ, 1 ≤ j →
          cellEnergy p (fSeq k) j ξ ≤ cellEnergy p f j ξ + ENNReal.ofReal ε ∧
          cellEnergy p f j ξ ≤ cellEnergy p (fSeq k) j ξ + ENNReal.ofReal ε) ∧
        homogenizedEnergy p (fSeq k) ξ ≤ homogenizedEnergy p f ξ + ENNReal.ofReal ε ∧
        homogenizedEnergy p f ξ ≤ homogenizedEnergy p (fSeq k) ξ + ENNReal.ofReal ε

/-! ## 8. Section 8: the two-phase mixture of Theorem 1.2 -/

/-- The quarter-turn rotation matrix $\mathbb{J} = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def JMat : Mat 2 2 :=
  !![0, -1; 1, 0]

/-- The unit complex number $z = e^{2\pi i \sqrt{2}}$. -/
noncomputable def zC : ℂ :=
  Complex.exp ((2 * Real.pi * Real.sqrt 2 : ℝ) * Complex.I)

/-- $d = z - 1$. -/
noncomputable def dC : ℂ := zC - 1

/-- The prototypes (8.2), complex numbers written as real columns:
$P_+ = (d \mid zd)$ for `s = 0` and $P_- = (zd \mid d)$ for `s = 1`. -/
noncomputable def twoPhaseP (s : Fin 2) : Mat 2 2 :=
  if s = 0 then !![dC.re, (zC * dC).re; dC.im, (zC * dC).im]
  else !![(zC * dC).re, dC.re; (zC * dC).im, dC.im]

/-- $D(B) = B_2 - \mathbb{J} B_1$ for $B = (B_1 \mid B_2)$. -/
noncomputable def wellResidual (B : Mat 2 2) : Vec 2 :=
  matCol B 1 - matVecMul JMat (matCol B 0)

/-- $g(B) = |D(B)|^2 + |D(B)|^4 + (\det B - 1)^2$, equation (8.4). -/
noncomputable def wellDensity (B : Mat 2 2) : ℝ :=
  vecNorm (wellResidual B) ^ 2 + vecNorm (wellResidual B) ^ 4 + (Matrix.det B - 1) ^ 2

/-- The two constituents $W_s(A) = g(A P_s^{-1})$, equation (8.4): `s = 0` is $W_+$ and
`s = 1` is $W_-$. -/
noncomputable def twoPhaseW (s : Fin 2) (A : Mat 2 2) : ℝ :=
  wellDensity (A * (twoPhaseP s)⁻¹)

/-- The phase map: phase `1` ($W_-$) on the integer translates of the open triangle
$T_- = \{0 < x_1 < x_2 < 1\}$, and phase `0` ($W_+$) elsewhere, that is on the translates
of $T_+ = \{0 < x_2 < x_1 < 1\}$ and on all edges. -/
noncomputable def twoPhaseChi (x : Vec 2) : Fin 2 :=
  if 0 < Int.fract (x 0) ∧ Int.fract (x 0) < Int.fract (x 1) then 1 else 0

/-- The periodic mixture $f$ of Theorem 1.2. -/
noncomputable def twoPhaseDensity : Vec 2 → Mat 2 2 → ℝ :=
  mixtureDensity twoPhaseW twoPhaseChi

/-- $\operatorname{dist}(t, \mathbb{Z})$. -/
noncomputable def distInt (t : ℝ) : ℝ := |t - round t|

/-- The arithmetic scale $\operatorname{dist}(\sqrt{2}\,L, \mathbb{Z})^2 / L^2$ of (1.3). -/
noncomputable def twoPhaseRate (L : ℕ) : ℝ :=
  distInt (Real.sqrt 2 * L) ^ 2 / (L : ℝ) ^ 2

/-- $\delta_L = \inf_{\xi} c_L(f, \xi) \in [0, \infty]$. -/
noncomputable def twoPhaseGap (L : ℕ) : ℝ≥0∞ :=
  ⨅ ξ : Mat 2 2, cellEnergy 4 twoPhaseDensity L ξ

/-- $\operatorname{dist}(B, \mathrm{SO}(2))$ in the Frobenius norm. -/
noncomputable def distSO2 (B : Mat 2 2) : ℝ :=
  ⨅ R : {R : Mat 2 2 // IsSO2 R}, matNorm (B - R.val)

/-- **H9. Planar geometric rigidity (proved)**, Friesecke-James-Müller,
Comm. Pure Appl. Math. 55 (2002), Theorem 3.1, in dimension two, for bounded open convex
sets (which are Lipschitz domains), in squared form: there is $C(U)$ such that every
$w \in W^{1,2}(U; \mathbb{R}^2)$ has a rotation $R \in \mathrm{SO}(2)$ with
$\int_U |\nabla w - R|^2 \le C(U) \int_U \operatorname{dist}(\nabla w, \mathrm{SO}(2))^2$.
Both integrals are $[0,\infty]$-valued. -/
def GeometricRigidity : Prop :=
  ∀ U : Set (Vec 2), IsOpen U → Convex ℝ U → Bornology.IsBounded U → U.Nonempty →
    ∃ C : ℝ, 0 < C ∧ ∀ w : SobolevPair 2 2 U 2,
      ∃ R : Mat 2 2, IsSO2 R ∧
        ∫⁻ x in U, ENNReal.ofReal (matNorm (w.val.2 x - R) ^ 2) ≤
          ENNReal.ofReal C * ∫⁻ x in U, ENNReal.ofReal (distSO2 (w.val.2 x) ^ 2)

/-- **Theorem 1.2, the constituents.** $W_+$ and $W_-$ belong to $\mathcal{F}(\alpha, 4)$ for
a common $\alpha$, are frame-indifferent and polyconvex; the phase map is measurable and
$Q$-periodic and both volume fractions are $1/2$. -/
def Theorem_1_2_constituents : Prop :=
  (∃ α₁ α₂ α₃ : ℝ, ∀ s, InGrowthClass 4 α₁ α₂ α₃ (twoPhaseW s)) ∧
  (∀ (s : Fin 2) (R A : Mat 2 2), IsSO2 R → twoPhaseW s (R * A) = twoPhaseW s A) ∧
  (∀ s, IsPolyconvex2D (twoPhaseW s)) ∧
  Measurable twoPhaseChi ∧ IsPeriodicOnSupercell 1 twoPhaseChi ∧
  (∀ s, phaseFraction twoPhaseChi s = 1 / 2)

/-- **Theorem 1.2, $f_{\mathrm{hom}}(0) = 0$.** -/
def Theorem_1_2_hom_zero : Prop :=
  homogenizedEnergy 4 twoPhaseDensity 0 = 0

/-- **Theorem 1.2, attainment.** For each $L \ge 1$ the infimum $\delta_L$ over all slopes
and all correctors is attained by an affine-periodic deformation on $LQ$. -/
def Theorem_1_2_attained : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃ (ξ₀ : Mat 2 2) (φ₀ : PeriodicSobolevCorrector 2 2 4 L),
    (ENNReal.ofReal ((L : ℝ) ^ 2))⁻¹ *
      integralFunctional twoPhaseDensity (supercellOpen 2 L) (fun x => ξ₀ + φ₀.val.2 x) =
      twoPhaseGap L

/-- **Theorem 1.2, the upper bounds in (1.3)**:
$\delta_L \le c_L(f, 0) \le C \operatorname{dist}(\sqrt{2}\,L, \mathbb{Z})^2 / L^2$, and in
particular $c_L(f, 0) \le C / L^2$, with one constant $C$ for all $L \ge 1$. -/
def Theorem_1_2_upper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    twoPhaseGap L ≤ cellEnergy 4 twoPhaseDensity L 0 ∧
    cellEnergy 4 twoPhaseDensity L 0 ≤ ENNReal.ofReal (C * twoPhaseRate L) ∧
    cellEnergy 4 twoPhaseDensity L 0 ≤ ENNReal.ofReal (C / (L : ℝ) ^ 2)

/-- **Theorem 1.2, the lower bound in (1.3).**
$c \operatorname{dist}(\sqrt{2}\,L, \mathbb{Z})^2 / L^2 \le \delta_L$. -/
def Theorem_1_2_lower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L → ENNReal.ofReal (c * twoPhaseRate L) ≤ twoPhaseGap L

/-- **Theorem 1.2, positivity**: $0 < \delta_L < \infty$ for every $L \ge 1$. No assumed
result. -/
def Theorem_1_2_positive : Prop :=
  ∀ L : ℕ, 1 ≤ L → 0 < twoPhaseGap L ∧ twoPhaseGap L ≠ ⊤

/-- **Theorem 1.2, quasiconvex envelopes.** For each $L \ge 1$ the constant $\delta_L$ is
below $c_L(f, \cdot)$ and below its quasiconvex envelope; for every $J \ge 1$,
$\mathcal{Q}[\min_{1 \le j \le J} c_j(f, \cdot)](0) \ge \min_{1 \le j \le J} \delta_j > 0$. -/
def Theorem_1_2_envelope : Prop :=
  (∀ L : ℕ, 1 ≤ L → ∀ ξ : Mat 2 2,
    twoPhaseGap L ≤ cellEnergy 4 twoPhaseDensity L ξ ∧
    (twoPhaseGap L).toReal ≤
      quasiconvexEnvelope (fun η => (cellEnergy 4 twoPhaseDensity L η).toReal) ξ) ∧
  (∀ J : ℕ, 1 ≤ J →
    0 < (⨅ j : {j : ℕ // 1 ≤ j ∧ j ≤ J}, twoPhaseGap j.val) ∧
    (⨅ j : {j : ℕ // 1 ≤ j ∧ j ≤ J}, twoPhaseGap j.val).toReal ≤
      quasiconvexEnvelope
        (fun η => (⨅ j : {j : ℕ // 1 ≤ j ∧ j ≤ J}, cellEnergy 4 twoPhaseDensity j.val η).toReal)
        0)

/-- The minimum over the positive periods through $J$ of the two-phase example,
evaluated at $A$. We use this function for $J ≥ 1$. -/
noncomputable def twoPhaseBest (J : ℕ) (A : Mat 2 2) : ℝ :=
  (⨅ j : {j : ℕ // 1 ≤ j ∧ j ≤ J}, cellEnergy 4 twoPhaseDensity j.val A).toReal

/-- **Corollary 8.4, error for a finite family of periods.** The minimum and
its quasiconvex envelope at zero have order $J^{-4}$. The lower bound uses the
proved geometric rigidity theorem (H9). -/
def Corollary_8_4 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ J : ℕ, 1 ≤ J →
      c / (J : ℝ) ^ 4 ≤ quasiconvexEnvelope (twoPhaseBest J) 0 ∧
      quasiconvexEnvelope (twoPhaseBest J) 0 ≤ twoPhaseBest J 0 ∧
      twoPhaseBest J 0 ≤ C / (J : ℝ) ^ 4

/-! ## 9. The main goal -/

/-- The conjunction of all statements. Each conditional statement carries H1 as a hypothesis. -/
def MainGoal : Prop :=
  Theorem_2_1 ∧ Corollary_2_2 ∧ DomainIndependence ∧
  Theorem_1_1_inclusion ∧ Theorem_1_1_identity ∧ Theorem_1_1_local ∧
  Corollary_6_3_closure ∧ Corollary_6_3 ∧
  Corollary_7_1 ∧ Corollary_7_2 ∧
  Theorem_1_2_constituents ∧ Theorem_1_2_hom_zero ∧ Theorem_1_2_attained ∧
  Theorem_1_2_upper ∧ Theorem_1_2_lower ∧ Theorem_1_2_positive ∧ Theorem_1_2_envelope ∧
  Corollary_8_4

end GClosureStatements

/-! ## The statements as theorems

The proofs are in `Solution.lean`. -/

namespace GClosureChallenge

open GClosureStatements

/-- Theorem 2.1: continuity of periodic homogenization under Γ-convergence. -/
theorem theorem_2_1 : Theorem_2_1 := by
  sorry

/-- Corollary 2.2: homogeneous effective density. -/
theorem corollary_2_2 : Corollary_2_2 := by
  sorry

/-- Section 6, after (6.2): the localized class `𝒢_θ(Ω)` does not depend on `Ω`. -/
theorem domainIndependence : DomainIndependence := by
  sorry

/-- Theorem 1.1, inclusion `𝒢_θ(Ω) ⊆ G_θ`. -/
theorem theorem_1_1_inclusion : Theorem_1_1_inclusion := by
  sorry

/-- Theorem 1.1, identity (6.6) `𝒢_θ(Ω) = G_θ`, with H1 as an explicit premise. -/
theorem theorem_1_1_identity : Theorem_1_1_identity := by
  sorry

/-- Theorem 1.1, equivalence (i) ⇔ (ii), with H1 as an explicit premise. -/
theorem theorem_1_1_local : Theorem_1_1_local := by
  sorry

/-- Corollary 6.3: a realization on the whole cube `Q` implies `W* ∈ G_θ`. -/
theorem corollary_6_3_closure : Corollary_6_3_closure := by
  sorry

/-- Corollary 6.3: the equivalence on `Q`, with H1 as an explicit premise. -/
theorem corollary_6_3 : Corollary_6_3 := by
  sorry

/-- Corollary 7.1, estimate (7.1). -/
theorem corollary_7_1 : Corollary_7_1 := by
  sorry

/-- Corollary 7.2, estimate (7.3). -/
theorem corollary_7_2 : Corollary_7_2 := by
  sorry

/-- Theorem 1.2: frame-indifferent polyconvex `W_±` in a common class `𝓕(α,4)` and a measurable 1-periodic `χ` with fractions `1/2`. -/
theorem theorem_1_2_constituents : Theorem_1_2_constituents := by
  sorry

/-- Theorem 1.2: `f_hom(0) = 0`. -/
theorem theorem_1_2_hom_zero : Theorem_1_2_hom_zero := by
  sorry

/-- Theorem 1.2: the minimum `δ_L` in (8.5) is attained. -/
theorem theorem_1_2_attained : Theorem_1_2_attained := by
  sorry

/-- Theorem 1.2: the right inequalities of (1.3), `δ_L ≤ c_L(f,0) ≤ C dist(√2 L, ℤ)² / L²` and `c_L(f,0) ≤ C / L²`. -/
theorem theorem_1_2_upper : Theorem_1_2_upper := by
  sorry

/-- Theorem 1.2: the left inequality of (1.3), `c dist(√2 L, ℤ)² / L² ≤ δ_L`. -/
theorem theorem_1_2_lower : Theorem_1_2_lower := by
  sorry

/-- Theorem 1.2: `0 < δ_L < ∞` for every `L ≥ 1`. -/
theorem theorem_1_2_positive : Theorem_1_2_positive := by
  sorry

/-- Theorem 1.2: `δ_L ≤ c_L(f,ξ)` and `δ_L ≤ 𝒬[c_L(f,·)](ξ)` for all `L ≥ 1` and all `ξ`, and `0 < min_{1≤j≤J} δ_j ≤ 𝒬[b_J](0)` for all `J ≥ 1`. -/
theorem theorem_1_2_envelope : Theorem_1_2_envelope := by
  sorry

/-- Corollary 8.4: `c/J⁴ ≤ 𝒬[b_J](0) ≤ b_J(0) ≤ C/J⁴` for every `J ≥ 1`. -/
theorem corollary_8_4 : Corollary_8_4 := by
  sorry

/-- The conjunction of the eighteen statements above. -/
theorem main_goal : MainGoal := by
  sorry

end GClosureChallenge
