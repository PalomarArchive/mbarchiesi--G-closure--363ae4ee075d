module

public import GClosure.LocalClosure.Definitions
public import GClosure.Foundations.Quasiconvexity
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.Order.Round
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Section 8: definitions of the two-phase mixture

The first part repeats, in the namespace of the library, the definitions of Section 8 of
`Statements.lean` (same text, so that the bridge in `Main.lean` is by unfolding). The second
part contains the auxiliary objects used only in the proofs.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

/-! ## 1. Definitions that also appear in `Statements.lean` -/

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

/-! ## 2. Auxiliary objects for the proofs -/

/-- A complex number written as a real column. -/
def vecC (w : ℂ) : Vec 2 := ![w.re, w.im]

/-- Multiplication by the complex number `w` as a real matrix; a rotation when `‖w‖ = 1`. -/
def rotC (w : ℂ) : Mat 2 2 := !![w.re, -w.im; w.im, w.re]

/-- The root of unity $z_L = e^{2\pi i k_L / L}$ with $k_L$ the integer nearest to
$\sqrt{2}\,L$. -/
noncomputable def zApprox (L : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi * ((round (Real.sqrt 2 * L) : ℤ) : ℝ) / L : ℝ) * Complex.I)

/-- The prototypes with a general `w` in place of `z`:
$P_+(w) = (w - 1 \mid w(w-1))$ for `s = 0`, $P_-(w) = (w(w-1) \mid w - 1)$ for `s = 1`. -/
def protoP (w : ℂ) (s : Fin 2) : Mat 2 2 :=
  if s = 0 then !![(w - 1).re, (w * (w - 1)).re; (w - 1).im, (w * (w - 1)).im]
  else !![(w * (w - 1)).re, (w - 1).re; (w * (w - 1)).im, (w - 1).im]

/-- The open triangles of the periodic triangulation: `triangle k h 0` is
$(k,h) + T_+ = \{0 < x_2 - h < x_1 - k < 1\}$ and `triangle k h 1` is
$(k,h) + T_- = \{0 < x_1 - k < x_2 - h < 1\}$. -/
def triangle (k h : ℤ) (s : Fin 2) : Set (Vec 2) :=
  if s = 0 then {x | 0 < x 1 - h ∧ x 1 - h < x 0 - k ∧ x 0 - k < 1}
  else {x | 0 < x 0 - k ∧ x 0 - k < x 1 - h ∧ x 1 - h < 1}

/-- The reference triangle $\Delta_0 = \{a\,d + b\,zd : 0 < b < a < 1\}$, which is both
$P_+(T_+)$ and $P_-(T_-)$. -/
def refTriangle : Set (Vec 2) :=
  {y | ∃ a b : ℝ, 0 < b ∧ b < a ∧ a < 1 ∧ y = a • vecC dC + b • vecC (zC * dC)}

/-- The piecewise affine map $v_w$ with vertex values $v_w(k,h) = w^{k+h}$, as a complex
number: $w^{k+h}\bigl(1 + (a+b)(w^2-1)/2 - |a-b|(w-1)^2/2\bigr)$ with $k = \lfloor x_1 \rfloor$,
$h = \lfloor x_2 \rfloor$, $a, b$ the fractional parts. -/
noncomputable def vMapC (w : ℂ) (x : Vec 2) : ℂ :=
  w ^ (⌊x 0⌋ + ⌊x 1⌋) *
    (1 + ((Int.fract (x 0) + Int.fract (x 1) : ℝ) : ℂ) * (w ^ 2 - 1) / 2
      - ((|Int.fract (x 0) - Int.fract (x 1)| : ℝ) : ℂ) * (w - 1) ^ 2 / 2)

/-- The map $v_w$ with values in $\mathbb{R}^2$. -/
noncomputable def vMap (w : ℂ) (x : Vec 2) : Vec 2 := vecC (vMapC w x)

/-- The gradient of $v_w$: $R_{w^{k+h}} P_s(w)$ on $(k,h) + T_s$ (and the value of phase `0`
on the edges). -/
noncomputable def vGrad (w : ℂ) (x : Vec 2) : Mat 2 2 :=
  rotC (w ^ (⌊x 0⌋ + ⌊x 1⌋)) * protoP w (twoPhaseChi x)

/-- `TR(K)`: rigidity on the reference triangle with constant `K ∈ [0,∞]`. For `K = ∞` it
says that a map whose gradient is a rotation almost everywhere has an almost everywhere
constant gradient (`⊤ * 0 = 0` in `ℝ≥0∞`). -/
def TriangleRigidity (K : ℝ≥0∞) : Prop :=
  ∀ w : SobolevPair 2 2 refTriangle 2, ∃ R : Mat 2 2, IsSO2 R ∧
    ∫⁻ y in refTriangle, ENNReal.ofReal (matNorm (w.val.2 y - R) ^ 2) ≤
      K * ∫⁻ y in refTriangle, ENNReal.ofReal (distSO2 (w.val.2 y) ^ 2)

/-- The energy of a matrix field on one triangle, $E_T = \int_T W_s(G)$. -/
noncomputable def triEnergy (k h : ℤ) (s : Fin 2) (G : Vec 2 → Mat 2 2) : ℝ≥0∞ :=
  ∫⁻ x in triangle k h s, ENNReal.ofReal (twoPhaseW s (G x))

end GClosure.Example
