module

public import GClosure.Foundations.TorusSlicing
public import GClosure.Homogenization.SmoothBoxCutoff
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Concrete $W^{1,p}$ Rescaling, Translation, Restriction, and Smooth Cutoff Gluing

Ported and adapted from Scott Armstrong's [`CoarseGraining`](https://github.com/scottnarmstrong/CoarseGraining)
(`Homogenization/Geometry/Translation.lean`,
`Homogenization/Sobolev/Foundations/CoerciveH1Dilation.lean`,
`Homogenization/Sobolev/W1p/Definitions.lean`,
`Homogenization/Sobolev/W1p/BasicLemmas.lean`,
`Homogenization/Sobolev/W1p/Translation.lean`,
`Homogenization/Sobolev/W1p/Dilation.lean`, and
`Homogenization/Sobolev/H1/Algebra/H1Function.lean`),
generalized to all Sobolev exponents $1 \le p \le \infty$ and integrated with the
explicit smooth cutoffs of `GClosure.Homogenization.SmoothBoxCutoff` for **Theorem 2.1**:

1. **Distributional Weak Gradient & $W^{1,p}(U)$ Calculus (`W1pFunction`)**:
   - Restriction (`W1pFunction.restrict`) to open sub-domains / sub-cubes $V \subseteq U$.
   - Translation (`W1pFunction.translate`) shifting tiles $z + U$ to $U$.
   - Dilation (`W1pFunction.dilate`, `W1pFunction.unscale`) and the **homogenization rescaling**
     $U_k(x) := a^{-1} u_k(a x)$ of the proof of **Lemma 3.1** (`W1pFunction.homogenizationRescale`),
     preserving the weak gradient $\nabla U_k(x) = \nabla u_k(a x)$.
2. **Distributional Leibniz Rule in $W^{1,p}(U)$ (`W1pFunction.mulContDiffHasCompactSupport`)**:
   - For any $u \in W^{1,p}(U)$ ($1 \le p \le \infty$) and $\varphi \in C^\infty_c(\mathbb{R}^d)$,
     the product $\varphi u$ belongs to $W^{1,p}(U)$ with weak gradient
     $\nabla(\varphi u) = \varphi \nabla u + u \nabla \varphi$.
3. **Smooth Cutoff Gluing for Theorem 2.1 (`W1pFunction.glueWithCutoff`)**:
   - Formalizes the concrete Sobolev gluing maps of **Equation (5.3)**, `eq:tileglue`
     (Proposition 5.1), and of the glued map $\widetilde w_k = u + \tau_k (w_k - u)$ in the proof
     of **Lemma 5.2**:
     $$w := u + \vartheta (v - u) = \vartheta v + (1 - \vartheta) u \in W^{1,p}(U)$$
     with weak gradient
     $$\nabla w = \vartheta \nabla v + (1 - \vartheta)\nabla u + (v - u)\nabla\vartheta,$$
     matching $v$ on the inner core $\{\vartheta = 1\}$, matching $u$ outside $\operatorname{tsupport}\vartheta$,
     and satisfying the explicit collar gradient bound with `unitCubeCollarCutoff` and `shellCutoff`.
-/

open MeasureTheory Set Filter Topology GClosure.Foundations
open scoped ENNReal NNReal Pointwise BigOperators

namespace GClosure.Homogenization

/-! ## 1. $W^{1,p}(U)$ Definitions and Basic Weak-Derivative Lemmas -/

/-- $L^p$ membership on the open set $U \subset \mathbb{R}^d$ with respect to restricted Lebesgue measure. -/
abbrev MemLpOn {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) : Prop :=
  MeasureTheory.MemLp u p (MeasureTheory.volume.restrict U)

/-- Coordinatewise $L^p(U)$ membership for a vector field $Du : \mathbb{R}^d \to \mathbb{R}^d$. -/
def GradMemLpOn {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, MemLpOn U p (fun x => Du x i)

/-- Concrete $W^{1,p}(U)$ witness bundling a function $u$, its weak gradient $\nabla u$,
$L^p(U)$ integrability of $u$ and $\nabla u$, and the distributional integration-by-parts identity
`HasWeakGradientOn U toFun grad`. -/
structure W1pFunction {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) where
  toFun : Vec d → ℝ
  grad : Vec d → Vec d
  memLp : MemLpOn U p toFun
  gradMemLp : GradMemLpOn U p grad
  hasWeakGradient : HasWeakGradientOn U toFun grad

instance {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} :
    CoeFun (W1pFunction U p) (fun _ => Vec d → ℝ) where
  coe u := u.toFun

/-- Proposition-level $W^{1,p}(U)$ membership. -/
def MemW1p {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) : Prop :=
  ∃ v : W1pFunction U p, v.toFun = u

theorem memLpOn_mono {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞} {u : Vec d → ℝ}
    (hVU : V ⊆ U) (hu : MemLpOn U p u) : MemLpOn V p u :=
  hu.mono_measure (MeasureTheory.Measure.restrict_mono_set MeasureTheory.volume hVU)

theorem gradMemLpOn_mono {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞} {Du : Vec d → Vec d}
    (hVU : V ⊆ U) (hDu : GradMemLpOn U p Du) : GradMemLpOn V p Du :=
  fun i => memLpOn_mono hVU (hDu i)

/-- Restriction of a weak partial derivative from $U$ to an open subset $V \subseteq U$. -/
theorem HasWeakPartialDerivOn.restrict {d : ℕ} {U V : Set (Vec d)}
    (_hVopen : IsOpen V) (hVU : V ⊆ U)
    {i : Fin d} {u gi : Vec d → ℝ}
    (h : HasWeakPartialDerivOn U i u gi) :
    HasWeakPartialDerivOn V i u gi := by
  intro φ hφ_smooth hφ_compact hφ_supp
  have hφ_suppU : tsupport φ ⊆ U := hφ_supp.trans hVU
  have key := h φ hφ_smooth hφ_compact hφ_suppU
  have h1 : ∀ x, x ∉ V → u x * (fderiv ℝ φ x) (basisVec i) = 0 := by
    intro x hx
    have hx_notin : x ∉ tsupport φ := fun hx' => hx (hφ_supp hx')
    have hφ_eq : φ =ᶠ[nhds x] 0 :=
      (isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem hx_notin |>.mono
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq hφ_eq]
    simp
  have h2 : ∀ x, x ∉ V → gi x * φ x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hφ_supp hx'))]
  have h3 : ∀ x, x ∉ U → u x * (fderiv ℝ φ x) (basisVec i) = 0 :=
    fun x hx => h1 x (fun hx' => hx (hVU hx'))
  have h4 : ∀ x, x ∉ U → gi x * φ x = 0 :=
    fun x hx => h2 x (fun hx' => hx (hVU hx'))
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h2,
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h3,
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h4,
    key]

/-- Restriction of a weak gradient from $U$ to an open subset $V \subseteq U$. -/
theorem HasWeakGradientOn.restrict {d : ℕ} {U V : Set (Vec d)}
    (hVopen : IsOpen V) (hVU : V ⊆ U)
    {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : HasWeakGradientOn U u Du) :
    HasWeakGradientOn V u Du :=
  fun i => HasWeakPartialDerivOn.restrict hVopen hVU (h i)

/-- Every $C^1$ function has its classical partial derivative as weak partial derivative. -/
theorem HasWeakPartialDerivOn.of_contDiff {d : ℕ} {U : Set (Vec d)}
    {i : Fin d} {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    HasWeakPartialDerivOn U i f (fun x => (fderiv ℝ f x) (basisVec i)) := by
  intro φ hφ_smooth hφ_supp hφ_sub
  let ei : Vec d := basisVec i
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by simp)
  have hf_cont : Continuous f := hf_diff.continuous
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hfderiv_φ_cont : Continuous (fun x => (fderiv ℝ φ x) ei) := by
    simpa [ei] using
      (hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfderiv_f_cont : Continuous (fun x => (fderiv ℝ f x) ei) := by
    simpa [ei] using
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_fderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) := by
    simpa [ei] using hφ_supp.fderiv_apply (𝕜 := ℝ) ei
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa [ei] using
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        ((hfderiv_f_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left)
        ((hf_cont.mul hfderiv_φ_cont).integrable_of_hasCompactSupport hφ_fderiv_supp.mul_left)
        ((hf_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left)
        (fun x _ => hf_diff.differentiableAt) (fun x _ => hφ_diff.differentiableAt)
  · intro x hx
    have hx_notin : x ∉ tsupport φ := fun hx' => hx (hφ_sub hx')
    simp [image_eq_zero_of_notMem_tsupport hx_notin]
  · intro x hx
    have hx_notin : x ∉ tsupport φ := fun hx' => hx (hφ_sub hx')
    have hφ_eq : φ =ᶠ[nhds x] 0 :=
      (isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem hx_notin |>.mono
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq hφ_eq]
    simp

/-- Every $C^1$ function has its classical gradient as weak gradient on $U$. -/
theorem HasWeakGradientOn.of_contDiff {d : ℕ} {U : Set (Vec d)}
    {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    HasWeakGradientOn U f (fun x i => (fderiv ℝ f x) (basisVec i)) :=
  fun _ => HasWeakPartialDerivOn.of_contDiff hf

namespace W1pFunction

@[ext] theorem ext {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} {u v : W1pFunction U p}
    (htoFun : u.toFun = v.toFun) (hgrad : u.grad = v.grad) : u = v := by
  cases u
  cases v
  cases htoFun
  cases hgrad
  rfl

theorem hasWeakPartialDerivOn {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    (u : W1pFunction U p) (i : Fin d) :
    HasWeakPartialDerivOn U i u.toFun (fun x => u.grad x i) :=
  u.hasWeakGradient i

theorem grad_memLp {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    (u : W1pFunction U p) (i : Fin d) :
    MemLpOn U p (fun x => u.grad x i) :=
  u.gradMemLp i

theorem memW1p {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} (u : W1pFunction U p) :
    MemW1p U p u.toFun :=
  ⟨u, rfl⟩

/-- Every $C^1_c(\mathbb{R}^d)$ function defines a $W^{1,p}(U)$ witness for every $p$. -/
noncomputable def ofContDiff {d : ℕ} {U : Set (Vec d)} (_hU : IsOpen U)
    {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (hf_supp : HasCompactSupport f)
    (p : ℝ≥0∞) : W1pFunction U p :=
  { toFun := f
    grad := fun x i => (fderiv ℝ f x) (basisVec i)
    memLp := by
      have hf_cont : Continuous f := (hf.differentiable (by simp)).continuous
      exact (hf_cont.memLp_of_hasCompactSupport hf_supp).restrict U
    gradMemLp := by
      intro i
      have hderiv_cont : Continuous (fun x => (fderiv ℝ f x) (basisVec i)) := by
        simpa using (hf.continuous_fderiv (by simp)).clm_apply continuous_const
      have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ f x) (basisVec i)) := by
        simpa using hf_supp.fderiv_apply (𝕜 := ℝ) (basisVec i)
      exact (hderiv_cont.memLp_of_hasCompactSupport hderiv_supp).restrict U
    hasWeakGradient := HasWeakGradientOn.of_contDiff hf }

/-- Restrict a $W^{1,p}(U)$ function to an open subset $V \subseteq U$ (e.g. a sub-tile). -/
def restrict {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞} (u : W1pFunction U p)
    (hVopen : IsOpen V) (hVU : V ⊆ U) : W1pFunction V p :=
  { toFun := u.toFun
    grad := u.grad
    memLp := memLpOn_mono hVU u.memLp
    gradMemLp := gradMemLpOn_mono hVU u.gradMemLp
    hasWeakGradient := HasWeakGradientOn.restrict hVopen hVU u.hasWeakGradient }

end W1pFunction

/-! ## 2. Set Translations and Tile Shifts in $W^{1,p}$ -/

/-- Translate a subset $U \subset \mathbb{R}^d$ by $z \in \mathbb{R}^d$. -/
def translateSet {d : ℕ} (z : Vec d) (U : Set (Vec d)) : Set (Vec d) :=
  { x | ∃ y ∈ U, x = y + z }

theorem mem_translateSet_iff_sub_mem {d : ℕ} {z x : Vec d} {U : Set (Vec d)} :
    x ∈ translateSet z U ↔ x - z ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [sub_eq_add_neg, add_assoc]
  · intro hx
    refine ⟨x - z, hx, ?_⟩
    ext i
    simp [sub_eq_add_neg, add_assoc]

theorem preimage_addNeg_eq_translateSet {d : ℕ} (z : Vec d) (U : Set (Vec d)) :
    (fun x : Vec d => x + -z) ⁻¹' U = translateSet z U := by
  ext x
  simp [mem_translateSet_iff_sub_mem, sub_eq_add_neg]

theorem image_addRight_eq_translateSet {d : ℕ} (z : Vec d) (U : Set (Vec d)) :
    (fun x : Vec d => x + z) '' U = translateSet z U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem measurePreserving_subRight_restrict_translateSet {d : ℕ} (z : Vec d) (U : Set (Vec d)) :
    MeasurePreserving (fun x : Vec d => x - z)
      (MeasureTheory.volume.restrict (translateSet z U))
      (MeasureTheory.volume.restrict U) := by
  let hμ :
      MeasurePreserving (fun x : Vec d => x + -z)
        (MeasureTheory.volume : MeasureTheory.Measure (Vec d))
        MeasureTheory.volume :=
    measurePreserving_add_right (MeasureTheory.volume : MeasureTheory.Measure (Vec d)) (-z)
  simpa [preimage_addNeg_eq_translateSet (z := z) U, sub_eq_add_neg] using
    MeasurePreserving.restrict_preimage_emb hμ (Homeomorph.subRight z).measurableEmbedding U

theorem measurePreserving_addRight_restrict_translateSet {d : ℕ} (z : Vec d) (U : Set (Vec d)) :
    MeasurePreserving (fun x : Vec d => x + z)
      (MeasureTheory.volume.restrict U)
      (MeasureTheory.volume.restrict (translateSet z U)) := by
  let hμ :
      MeasurePreserving (fun x : Vec d => x + z)
        (MeasureTheory.volume : MeasureTheory.Measure (Vec d))
        MeasureTheory.volume :=
    measurePreserving_add_right (MeasureTheory.volume : MeasureTheory.Measure (Vec d)) z
  simpa [preimage_addNeg_eq_translateSet (z := z) U, image_addRight_eq_translateSet (z := z) U,
    sub_eq_add_neg] using
    MeasurePreserving.restrict_image_emb hμ (Homeomorph.addRight z).measurableEmbedding U

theorem setIntegral_comp_addRight_translateSet {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (z : Vec d) (U : Set (Vec d)) (f : Vec d → E) :
    ∫ y in U, f (y + z) ∂MeasureTheory.volume =
      ∫ x in translateSet z U, f x ∂MeasureTheory.volume := by
  simpa using
    (measurePreserving_addRight_restrict_translateSet (d := d) z U).integral_comp
      (Homeomorph.addRight z).measurableEmbedding f

namespace W1pFunction

/-- Translate a $W^{1,p}(U)$ function to $W^{1,p}(U + z)$ by precomposing with $x \mapsto x - z$. -/
noncomputable def translate {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    (u : W1pFunction U p) (z : Vec d) :
    W1pFunction (translateSet z U) p := by
  let V : Set (Vec d) := translateSet z U
  let T : Vec d → Vec d := fun x => x - z
  let hμ := measurePreserving_subRight_restrict_translateSet (d := d) z U
  refine
    { toFun := fun x => u (T x)
      grad := fun x => u.grad (T x)
      memLp := by
        show MemLpOn V p (u.toFun ∘ T)
        simpa [MemLpOn, V, T, Function.comp] using u.memLp.comp_measurePreserving hμ
      gradMemLp := by
        intro i
        show MemLpOn V p ((fun x => u.grad x i) ∘ T)
        simpa [MemLpOn, V, T, Function.comp] using (u.gradMemLp i).comp_measurePreserving hμ
      hasWeakGradient := ?_ }
  intro i φ hφ hφ_supp hφ_sub
  let ψ : Vec d → ℝ := fun x => φ (x + z)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    simpa [ψ] using! hφ.comp (contDiff_id.add contDiff_const)
  have hψ_supp : HasCompactSupport ψ := by
    show HasCompactSupport (φ ∘ Homeomorph.addRight z)
    simpa [ψ, Function.comp] using hφ_supp.comp_homeomorph (Homeomorph.addRight z)
  have hψ_sub : tsupport ψ ⊆ U := by
    intro x hx
    have hx' : x + z ∈ tsupport φ := by
      rw [show ψ = φ ∘ Homeomorph.addRight z by rfl,
        tsupport_comp_eq_preimage φ (Homeomorph.addRight z)] at hx
      exact hx
    have hxV : x + z ∈ V := hφ_sub hx'
    simpa [V, mem_translateSet_iff_sub_mem, sub_eq_add_neg, add_assoc] using hxV
  have hweak := u.hasWeakGradient i ψ hψ_smooth hψ_supp hψ_sub
  have hmain :
      ∫ x in U, u x * (fderiv ℝ φ (x + z)) (basisVec i) ∂MeasureTheory.volume =
        -∫ x in U, u.grad x i * φ (x + z) ∂MeasureTheory.volume := by
    have hfun :
        (fun x => u x * (fderiv ℝ φ (x + z)) (basisVec i)) =
          fun x => u x * (fderiv ℝ ψ x) (basisVec i) := by
      funext x
      have hderiv :
          fderiv ℝ (fun y : Vec d => φ (y + z)) x =
            fderiv ℝ φ (x + z) := by
        simpa using (fderiv_comp_add_right (𝕜 := ℝ) (f := φ) (x := x) z)
      simp [ψ, hderiv]
    calc
      ∫ x in U, u x * (fderiv ℝ φ (x + z)) (basisVec i) ∂MeasureTheory.volume
        = ∫ x in U, u x * (fderiv ℝ ψ x) (basisVec i) ∂MeasureTheory.volume := by rw [hfun]
      _ = -∫ x in U, u.grad x i * ψ x ∂MeasureTheory.volume := hweak
      _ = -∫ x in U, u.grad x i * φ (x + z) ∂MeasureTheory.volume := rfl
  have hchange_left :
      ∫ x in V, u (x - z) * (fderiv ℝ φ x) (basisVec i) ∂MeasureTheory.volume =
        ∫ x in U, u x * (fderiv ℝ φ (x + z)) (basisVec i) ∂MeasureTheory.volume := by
    symm
    simpa [V, T, sub_eq_add_neg, add_assoc] using
      (setIntegral_comp_addRight_translateSet (d := d) z U
        (fun x => u (x - z) * (fderiv ℝ φ x) (basisVec i)))
  have hchange_right :
      ∫ x in U, u.grad x i * φ (x + z) ∂MeasureTheory.volume =
        ∫ x in V, u.grad (x - z) i * φ x ∂MeasureTheory.volume := by
    simpa [V, T, sub_eq_add_neg, add_assoc] using
      (setIntegral_comp_addRight_translateSet (d := d) z U
        (fun x => u.grad (x - z) i * φ x))
  calc
    ∫ x in V, u (x - z) * (fderiv ℝ φ x) (basisVec i) ∂MeasureTheory.volume
      = ∫ x in U, u x * (fderiv ℝ φ (x + z)) (basisVec i) ∂MeasureTheory.volume := hchange_left
    _ = -∫ x in U, u.grad x i * φ (x + z) ∂MeasureTheory.volume := hmain
    _ = -∫ x in V, u.grad (x - z) i * φ x ∂MeasureTheory.volume := by rw [hchange_right]

@[simp] theorem translate_toFun {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    (u : W1pFunction U p) (z : Vec d) (x : Vec d) :
    (u.translate z).toFun x = u.toFun (x - z) := rfl

@[simp] theorem translate_grad {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    (u : W1pFunction U p) (z : Vec d) (x : Vec d) :
    (u.translate z).grad x = u.grad (x - z) := rfl

end W1pFunction

/-! ## 3. Dilation and Homogenization Rescaling (Proof of Lemma 3.1) -/

/-- Scaling by $a > 0$ maps restricted Lebesgue measure on $U$ to $a^{-d}$ times restricted
Lebesgue measure on $a \cdot U$. -/
theorem map_smul_volume_restrict {d : ℕ} {a : ℝ} (ha : 0 < a)
    (U : Set (Vec d)) :
    MeasureTheory.Measure.map (fun x : Vec d => a • x)
        (MeasureTheory.volume.restrict U) =
      ENNReal.ofReal ((a ^ d)⁻¹) • MeasureTheory.volume.restrict (a • U) := by
  have ha_ne : a ≠ 0 := ha.ne'
  let e : Homeomorph (Vec d) (Vec d) := Homeomorph.smulOfNeZero a ha_ne
  have heq : (fun x : Vec d => e x) = fun x : Vec d => a • x := rfl
  have hrestrict :
      MeasureTheory.Measure.map (fun x : Vec d => a • x)
          (MeasureTheory.volume.restrict U) =
        (MeasureTheory.Measure.map (fun x : Vec d => a • x) MeasureTheory.volume).restrict
          (a • U) := by
    have htmp :
        (MeasureTheory.volume.restrict U).map e =
          (MeasureTheory.volume.map e).restrict (e '' U) := by
      have h :=
        ((e.toMeasurableEquiv.restrict_map
          (μ := MeasureTheory.volume) (s := e '' U)).symm)
      simpa [Set.preimage_image_eq _ e.injective] using h
    simpa [heq] using htmp
  have hmap :
      MeasureTheory.Measure.map (fun x : Vec d => a • x) MeasureTheory.volume =
        ENNReal.ofReal ((a ^ d)⁻¹) • MeasureTheory.volume := by
    let f : Vec d →ₗ[ℝ] Vec d := a • (1 : Vec d →ₗ[ℝ] Vec d)
    have hf : LinearMap.det f ≠ 0 := by
      simp [f, ha_ne]
    have hdet : LinearMap.det f = a ^ d := by
      simp [f]
    have hmapf :=
      Real.map_linearMap_volume_pi_eq_smul_volume_pi
        (ι := Fin d) (f := f) hf
    have hpow_inv_nonneg : 0 ≤ (a ^ d)⁻¹ := by
      positivity
    rw [hdet] at hmapf
    simpa [f, abs_of_nonneg hpow_inv_nonneg] using! hmapf
  rw [hrestrict, hmap, MeasureTheory.Measure.restrict_smul]

namespace W1pFunction

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

/-- Pull a scalar $W^{1,p}(a \cdot U)$ witness back to $W^{1,p}(U)$ by precomposition with
$x \mapsto a \cdot x$; its weak gradient is $a \cdot \nabla u(a \cdot x)$. -/
noncomputable def unscale {a : ℝ} (ha : 0 < a)
    (u : W1pFunction (a • U) p) : W1pFunction U p := by
  let V : Set (Vec d) := a • U
  let T : Vec d → Vec d := fun x => a • x
  have hmap := map_smul_volume_restrict (d := d) (a := a) ha U
  have hT_meas : AEMeasurable T (MeasureTheory.volume.restrict U) :=
    (measurable_const_smul a).aemeasurable
  refine
    { toFun := fun x => u.toFun (T x)
      grad := fun x => a • u.grad (T x)
      memLp := ?_
      gradMemLp := ?_
      hasWeakGradient := ?_ }
  · have hu_map : MeasureTheory.MemLp u.toFun p
        (MeasureTheory.Measure.map T (MeasureTheory.volume.restrict U)) := by
      rw [hmap]
      exact u.memLp.smul_measure ENNReal.ofReal_ne_top
    exact MeasureTheory.MemLp.comp_of_map hu_map hT_meas
  · intro i
    have hgrad_map : MeasureTheory.MemLp (fun x => u.grad x i) p
        (MeasureTheory.Measure.map T (MeasureTheory.volume.restrict U)) := by
      rw [hmap]
      exact (u.gradMemLp i).smul_measure ENNReal.ofReal_ne_top
    have hcomp : MeasureTheory.MemLp (fun x => u.grad (T x) i) p
        (MeasureTheory.volume.restrict U) :=
      MeasureTheory.MemLp.comp_of_map hgrad_map hT_meas
    have hsmul : MeasureTheory.MemLp (fun x => a * u.grad (T x) i) p
        (MeasureTheory.volume.restrict U) :=
      hcomp.const_mul a
    simpa [Pi.smul_apply, smul_eq_mul] using hsmul
  · intro i φ hφ hφ_supp hφ_sub
    let ψ : Vec d → ℝ := fun y => φ (a⁻¹ • y)
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
      simpa [ψ] using! hφ.comp (contDiff_const_smul a⁻¹)
    have hψ_supp : HasCompactSupport ψ := by
      show HasCompactSupport (φ ∘ Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))
      simpa [ψ, Function.comp] using
        hφ_supp.comp_homeomorph (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))
    have hψ_sub : tsupport ψ ⊆ V := by
      intro y hy
      have hy' : a⁻¹ • y ∈ tsupport φ := by
        rw [show ψ = φ ∘ Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne') by rfl,
          tsupport_comp_eq_preimage φ (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))] at hy
        exact hy
      exact ⟨a⁻¹ • y, hφ_sub hy', by simp [smul_smul, ha.ne']⟩
    have hweak := u.hasWeakGradient i ψ hψ_smooth hψ_supp hψ_sub
    have hderivψ : ∀ y : Vec d,
        (fderiv ℝ ψ y) (basisVec i) =
          a⁻¹ * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i) := by
      intro y
      have hderiv :
          fderiv ℝ (fun z : Vec d => φ (a⁻¹ • z)) y =
            a⁻¹ • fderiv ℝ φ (a⁻¹ • y) := by
        simpa [ψ] using (fderiv_comp_smul (𝕜 := ℝ) (f := φ) (x := y) a⁻¹)
      simpa [smul_eq_mul] using
        congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) hderiv
    have hweak_scaled :
        ∫ y in V, u.toFun y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i)
            ∂MeasureTheory.volume =
          -a * ∫ y in V, u.grad y i * φ (a⁻¹ • y) ∂MeasureTheory.volume := by
      have hfun :
          (fun y => u.toFun y * (fderiv ℝ ψ y) (basisVec i)) =
            fun y => a⁻¹ * (u.toFun y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i)) := by
        funext y
        rw [hderivψ y]
        ring
      have hleft :
          ∫ y in V, u.toFun y * (fderiv ℝ ψ y) (basisVec i) ∂MeasureTheory.volume =
            a⁻¹ * ∫ y in V,
              u.toFun y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i) ∂MeasureTheory.volume := by
        rw [hfun, MeasureTheory.integral_const_mul]
      rw [hleft] at hweak
      have hmul := congrArg (fun t : ℝ => a * t) hweak
      have hcancel : a * (a⁻¹ *
          ∫ y in V, u.toFun y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i)
            ∂MeasureTheory.volume) =
          ∫ y in V, u.toFun y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i)
            ∂MeasureTheory.volume := by
        field_simp [ha.ne']
      simpa [hcancel, mul_neg, mul_assoc, mul_comm, mul_left_comm] using hmul
    have hchange_left :
        ∫ x in U, u.toFun (T x) * (fderiv ℝ φ x) (basisVec i)
            ∂MeasureTheory.volume =
          (a ^ d)⁻¹ * ∫ y in V,
            u.toFun y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i)
              ∂MeasureTheory.volume := by
      simpa only [V, T, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, smul_eq_mul,
        Module.finrank_fin_fun] using
        (MeasureTheory.Measure.setIntegral_comp_smul_of_pos
          (μ := MeasureTheory.volume)
          (f := fun y : Vec d => u.toFun y * (fderiv ℝ φ (a⁻¹ • y)) (basisVec i))
          (s := U) ha)
    have hchange_right :
        ∫ x in U, (a • u.grad (T x)) i * φ x ∂MeasureTheory.volume =
          (a ^ d)⁻¹ * ∫ y in V,
            (a • u.grad y) i * φ (a⁻¹ • y) ∂MeasureTheory.volume := by
      simpa only [V, T, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, smul_eq_mul,
        Module.finrank_fin_fun] using
        (MeasureTheory.Measure.setIntegral_comp_smul_of_pos
          (μ := MeasureTheory.volume)
          (f := fun y : Vec d => (a • u.grad y) i * φ (a⁻¹ • y))
          (s := U) ha)
    have hright_pull :
        ∫ y in V, (a • u.grad y) i * φ (a⁻¹ • y) ∂MeasureTheory.volume =
          a * ∫ y in V, u.grad y i * φ (a⁻¹ • y) ∂MeasureTheory.volume := by
      have hfun :
          (fun y : Vec d => (a • u.grad y) i * φ (a⁻¹ • y)) =
            fun y : Vec d => a * (u.grad y i * φ (a⁻¹ • y)) := by
        funext y
        simp [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfun, MeasureTheory.integral_const_mul]
    rw [hchange_left, hchange_right, hright_pull, hweak_scaled]
    ring

@[simp] theorem unscale_toFun {a : ℝ} (ha : 0 < a)
    (u : W1pFunction (a • U) p) (x : Vec d) :
    (u.unscale ha).toFun x = u.toFun (a • x) := rfl

@[simp] theorem unscale_grad {a : ℝ} (ha : 0 < a)
    (u : W1pFunction (a • U) p) (x : Vec d) :
    (u.unscale ha).grad x = a • u.grad (a • x) := rfl

/-! ## 4. Algebraic Operations and Smooth-Cutoff Leibniz Rule in $W^{1,p}(U)$ -/

/-- Scalar multiplication $c \cdot u$ in $W^{1,p}(U)$ for $1 \le p$. -/
noncomputable def constSmul (hp : 1 ≤ p) (c : ℝ) (u : W1pFunction U p) : W1pFunction U p :=
  { toFun := fun x => c * u x
    grad := fun x => c • u.grad x
    memLp := u.memLp.const_mul c
    gradMemLp := by
      intro i
      simpa [Pi.smul_apply, smul_eq_mul] using (u.gradMemLp i).const_mul c
    hasWeakGradient := by
      intro i φ hφ hφ_supp hφ_sub
      let dφ : Vec d → ℝ := fun x => (fderiv ℝ φ x) (basisVec i)
      have hu_eq := u.hasWeakGradient i φ hφ hφ_supp hφ_sub
      have hgrad :
          (fun x => c * (u.grad x i * φ x)) =
            (fun x => ((fun x => c • u.grad x) x i) * φ x) := by
        funext x
        simp [Pi.smul_apply, smul_eq_mul]
        ring
      have hgrad_int :
          ∫ x in U, c * (u.grad x i * φ x) ∂MeasureTheory.volume =
            ∫ x in U, ((fun x => c • u.grad x) x i) * φ x ∂MeasureTheory.volume := by
        rw [hgrad]
      have _ := hp
      calc
        ∫ x in U, (c * u x) * dφ x ∂MeasureTheory.volume
            = ∫ x in U, c * (u x * dφ x) ∂MeasureTheory.volume := by
                congr with x
                ring
        _ = c * ∫ x in U, u x * dφ x ∂MeasureTheory.volume := by
              rw [MeasureTheory.integral_const_mul]
        _ = c * (-∫ x in U, u.grad x i * φ x ∂MeasureTheory.volume) := by
              rw [hu_eq]
        _ = -(c * ∫ x in U, u.grad x i * φ x ∂MeasureTheory.volume) := by
              ring
        _ = -∫ x in U, c * (u.grad x i * φ x) ∂MeasureTheory.volume := by
              rw [MeasureTheory.integral_const_mul]
        _ = -∫ x in U, ((fun x => c • u.grad x) x i) * φ x ∂MeasureTheory.volume := by
              exact congrArg Neg.neg hgrad_int }

/-- **Homogenization rescaling (proof of Lemma 3.1, Section 3 of `G_closure.tex`)**:
Given $u \in W^{1,p}(a \cdot U)$ with $a > 0$ (e.g. $a = j_k$ and $U = Q = (0,1)^d$),
the rescaled map
$$U_a(x) := a^{-1} u(a x)$$
belongs to $W^{1,p}(U)$ with gradient $\nabla U_a(x) = \nabla u(a x)$ (chain-rule factor $a^{-1} \cdot a = 1$). -/
noncomputable def homogenizationRescale (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a)
    (u : W1pFunction (a • U) p) : W1pFunction U p :=
  { toFun := fun x => a⁻¹ * u.toFun (a • x)
    grad := fun x => u.grad (a • x)
    memLp := (u.unscale ha).memLp.const_mul a⁻¹
    gradMemLp := by
      intro i
      have h := ((u.unscale ha).constSmul hp a⁻¹).gradMemLp i
      have heq : (fun x => ((u.unscale ha).constSmul hp a⁻¹).grad x i) =
          fun x => u.grad (a • x) i := by
        funext x
        dsimp [constSmul, unscale]
        exact inv_mul_cancel_left₀ ha.ne' (u.grad (a • x) i)
      rwa [heq] at h
    hasWeakGradient := by
      intro i
      have h := ((u.unscale ha).constSmul hp a⁻¹).hasWeakGradient i
      have heq : (fun x => ((u.unscale ha).constSmul hp a⁻¹).grad x i) =
          fun x => u.grad (a • x) i := by
        funext x
        dsimp [constSmul, unscale]
        exact inv_mul_cancel_left₀ ha.ne' (u.grad (a • x) i)
      rwa [heq] at h }

@[simp] theorem homogenizationRescale_toFun (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a)
    (u : W1pFunction (a • U) p) (x : Vec d) :
    (u.homogenizationRescale hp ha).toFun x = a⁻¹ * u.toFun (a • x) := rfl

@[simp] theorem homogenizationRescale_grad (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a)
    (u : W1pFunction (a • U) p) (x : Vec d) :
    (u.homogenizationRescale hp ha).grad x = u.grad (a • x) := rfl

/-- Addition $u + v$ in $W^{1,p}(U)$ for $1 \le p \le \infty$. -/
noncomputable def add (hp : 1 ≤ p) (u v : W1pFunction U p) : W1pFunction U p :=
  { toFun := fun x => u x + v x
    grad := fun x => u.grad x + v.grad x
    memLp := u.memLp.add v.memLp
    gradMemLp := by
      intro i
      simpa [Pi.add_apply] using! (u.gradMemLp i).add (v.gradMemLp i)
    hasWeakGradient := by
      intro i φ hφ hφ_supp hφ_sub
      let dφ : Vec d → ℝ := fun x => (fderiv ℝ φ x) (basisVec i)
      have hu_eq := u.hasWeakGradient i φ hφ hφ_supp hφ_sub
      have hv_eq := v.hasWeakGradient i φ hφ hφ_supp hφ_sub
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have hdφ_cont : Continuous dφ := by
        simpa [dφ] using
          (hφ1.continuous_fderiv (by simp)).clm_apply continuous_const
      have hdφ_supp : HasCompactSupport dφ := by
        simpa [dφ] using hφ_supp.fderiv_apply (𝕜 := ℝ) (basisVec i)
      have hu_int :
          MeasureTheory.Integrable (fun x => u x * dφ x) (MeasureTheory.volume.restrict U) := by
        have hu_loc : MeasureTheory.LocallyIntegrable u (MeasureTheory.volume.restrict U) :=
          u.memLp.locallyIntegrable hp
        simpa [smul_eq_mul] using
          hu_loc.integrable_smul_right_of_hasCompactSupport hdφ_cont hdφ_supp
      have hv_int :
          MeasureTheory.Integrable (fun x => v x * dφ x) (MeasureTheory.volume.restrict U) := by
        have hv_loc : MeasureTheory.LocallyIntegrable v (MeasureTheory.volume.restrict U) :=
          v.memLp.locallyIntegrable hp
        simpa [smul_eq_mul] using
          hv_loc.integrable_smul_right_of_hasCompactSupport hdφ_cont hdφ_supp
      have hgu_int :
          MeasureTheory.Integrable (fun x => u.grad x i * φ x) (MeasureTheory.volume.restrict U) := by
        have hgu_loc :
            MeasureTheory.LocallyIntegrable (fun x => u.grad x i)
              (MeasureTheory.volume.restrict U) :=
          (u.gradMemLp i).locallyIntegrable hp
        simpa [smul_eq_mul] using
          hgu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
      have hgv_int :
          MeasureTheory.Integrable (fun x => v.grad x i * φ x) (MeasureTheory.volume.restrict U) := by
        have hgv_loc :
            MeasureTheory.LocallyIntegrable (fun x => v.grad x i)
              (MeasureTheory.volume.restrict U) :=
          (v.gradMemLp i).locallyIntegrable hp
        simpa [smul_eq_mul] using
          hgv_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
      have hgrad :
          (fun x => u.grad x i * φ x + v.grad x i * φ x) =
            (fun x => ((u.grad x + v.grad x) i) * φ x) := by
        funext x
        simp [Pi.add_apply]
        ring
      have hgrad_int :
          ∫ x in U, (u.grad x i * φ x + v.grad x i * φ x) ∂MeasureTheory.volume =
            ∫ x in U, ((u.grad x + v.grad x) i) * φ x ∂MeasureTheory.volume := by
        rw [hgrad]
      calc
        ∫ x in U, (u x + v x) * dφ x ∂MeasureTheory.volume
            = ∫ x in U, (u x * dφ x + v x * dφ x) ∂MeasureTheory.volume := by
                congr with x
                ring
        _ = ∫ x in U, u x * dφ x ∂MeasureTheory.volume +
              ∫ x in U, v x * dφ x ∂MeasureTheory.volume := by
                rw [MeasureTheory.integral_add hu_int hv_int]
        _ = (-∫ x in U, u.grad x i * φ x ∂MeasureTheory.volume) +
              (-∫ x in U, v.grad x i * φ x ∂MeasureTheory.volume) := by
                rw [hu_eq, hv_eq]
        _ = -((∫ x in U, u.grad x i * φ x ∂MeasureTheory.volume) +
              (∫ x in U, v.grad x i * φ x ∂MeasureTheory.volume)) := by
                ring
        _ = -∫ x in U, (u.grad x i * φ x + v.grad x i * φ x) ∂MeasureTheory.volume := by
              rw [MeasureTheory.integral_add hgu_int hgv_int]
        _ = -∫ x in U, ((u.grad x + v.grad x) i) * φ x ∂MeasureTheory.volume := by
              exact congrArg Neg.neg hgrad_int }

/-- Subtraction $u - v$ in $W^{1,p}(U)$ for $1 \le p \le \infty$. -/
noncomputable def sub (hp : 1 ≤ p) (u v : W1pFunction U p) : W1pFunction U p :=
  u.add hp (v.constSmul hp (-1))

@[simp] theorem add_toFun (hp : 1 ≤ p) (u v : W1pFunction U p) :
    (u.add hp v).toFun = fun x => u x + v x := rfl

@[simp] theorem add_grad (hp : 1 ≤ p) (u v : W1pFunction U p) :
    (u.add hp v).grad = fun x => u.grad x + v.grad x := rfl

@[simp] theorem sub_toFun (hp : 1 ≤ p) (u v : W1pFunction U p) (x : Vec d) :
    (u.sub hp v).toFun x = u x - v x := by
  dsimp [sub, add, constSmul]
  ring

@[simp] theorem sub_grad (hp : 1 ≤ p) (u v : W1pFunction U p) (x : Vec d) (i : Fin d) :
    (u.sub hp v).grad x i = u.grad x i - v.grad x i := by
  dsimp [sub, add, constSmul]
  ring

/-- **Distributional Leibniz rule in $W^{1,p}(U)$ (`mulContDiffHasCompactSupport`)**:
Multiplying $u \in W^{1,p}(U)$ ($1 \le p \le \infty$) by a smooth compactly supported
cutoff $\varphi \in C^\infty_c(\mathbb{R}^d)$ yields $\varphi u \in W^{1,p}(U)$ with weak gradient
$$\nabla(\varphi u)_i = \varphi (\nabla u)_i + u\,\partial_i \varphi.$$
Ported from `CoarseGraining/Homogenization/Sobolev/H1/Algebra/H1Function.lean` and
generalized to all $1 \le p \le \infty$. -/
noncomputable def mulContDiffHasCompactSupport (hp : 1 ≤ p)
    (u : W1pFunction U p) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_compact : HasCompactSupport φ) : W1pFunction U p := by
  let μU : MeasureTheory.Measure (Vec d) := MeasureTheory.volume.restrict U
  let Dφ : Vec d → Vec d := fun x i => (fderiv ℝ φ x) (basisVec i)
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ_memTop : MeasureTheory.MemLp φ (⊤ : ℝ≥0∞) (MeasureTheory.volume.restrict U) :=
    (hφ_cont.memLp_of_hasCompactSupport hφ_compact).restrict U
  refine
    { toFun := fun x => φ x * u x
      grad := fun x i => φ x * u.grad x i + u x * Dφ x i
      memLp := ?_
      gradMemLp := ?_
      hasWeakGradient := ?_ }
  · simpa [Dφ, μU] using hφ_memTop.fun_mul (r := p) u.memLp
  · intro i
    let dφ : Vec d → ℝ := fun x => Dφ x i
    have hdφ_cont : Continuous dφ := by
      simpa [dφ, Dφ] using
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ_compact : HasCompactSupport dφ := by
      simpa [dφ, Dφ] using hφ_compact.fderiv_apply (𝕜 := ℝ) (basisVec i)
    have hdφ_memTop : MeasureTheory.MemLp dφ (⊤ : ℝ≥0∞) (MeasureTheory.volume.restrict U) :=
      (hdφ_cont.memLp_of_hasCompactSupport hdφ_compact).restrict U
    have hfirst :
        MeasureTheory.MemLp (fun x => φ x * u.grad x i) p μU := by
      simpa [μU] using hφ_memTop.fun_mul (r := p) (u.gradMemLp i)
    have hsecond :
        MeasureTheory.MemLp (fun x => u x * dφ x) p μU := by
      simpa [dφ, μU, mul_comm] using hdφ_memTop.fun_mul (r := p) u.memLp
    simpa [dφ, Dφ, Pi.add_apply] using! hfirst.add hsecond
  · intro i ψ hψ_smooth hψ_compact hψ_sub
    let ei : Vec d := basisVec i
    let dφ : Vec d → ℝ := fun x => (fderiv ℝ φ x) ei
    let dψ : Vec d → ℝ := fun x => (fderiv ℝ ψ x) ei
    let ψφ : Vec d → ℝ := fun x => φ x * ψ x
    change
      ∫ x, (φ x * u x) * dψ x ∂μU =
        -∫ x, (φ x * u.grad x i + u x * dφ x) * ψ x ∂μU
    have hψ_cont : Continuous ψ := hψ_smooth.continuous
    have hdφ_cont : Continuous dφ := by
      simpa [dφ] using
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdψ_cont : Continuous dψ := by
      simpa [dψ] using
        (hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ_compact : HasCompactSupport dφ := by
      simpa [dφ] using hφ_compact.fderiv_apply (𝕜 := ℝ) ei
    have hdψ_compact : HasCompactSupport dψ := by
      simpa [dψ] using hψ_compact.fderiv_apply (𝕜 := ℝ) ei
    have hψφ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψφ := hφ.mul hψ_smooth
    have hψφ_compact : HasCompactSupport ψφ := by
      simpa [ψφ] using! hψ_compact.mul_left (f := φ)
    have hdψφ_cont : Continuous (fun x => (fderiv ℝ ψφ x) ei) := by
      simpa [ei] using
        (hψφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdψφ_compact : HasCompactSupport (fun x => (fderiv ℝ ψφ x) ei) := by
      simpa [ei] using hψφ_compact.fderiv_apply (𝕜 := ℝ) ei
    have hψφ_sub : tsupport ψφ ⊆ U :=
      (tsupport_mul_subset_right (f := φ) (g := ψ)).trans hψ_sub
    have hu_eq :
        ∫ x, u x * (fderiv ℝ ψφ x) ei ∂μU =
          -∫ x, u.grad x i * ψφ x ∂μU := by
      simpa [μU] using u.hasWeakGradient i ψφ hψφ_smooth hψφ_compact hψφ_sub
    have hu_loc : MeasureTheory.LocallyIntegrable u μU :=
      u.memLp.locallyIntegrable hp
    have hgrad_loc : MeasureTheory.LocallyIntegrable (fun x => u.grad x i) μU :=
      (u.gradMemLp i).locallyIntegrable hp
    have hmul2_cont : Continuous (fun x => ψ x * dφ x) := hψ_cont.mul hdφ_cont
    have hmul2_compact : HasCompactSupport (fun x => ψ x * dφ x) := by
      simpa [mul_comm] using! hdφ_compact.mul_left (f := ψ)
    have hu_mul2_int :
        MeasureTheory.Integrable (fun x => u x * (ψ x * dφ x)) μU := by
      simpa [smul_eq_mul, μU, mul_assoc] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hmul2_cont hmul2_compact
    have hu_ψφ_int :
        MeasureTheory.Integrable (fun x => u x * (fderiv ℝ ψφ x) ei) μU := by
      simpa [smul_eq_mul, μU] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hdψφ_cont hdψφ_compact
    have hgrad_mul1_int :
        MeasureTheory.Integrable (fun x => u.grad x i * (φ x * ψ x)) μU := by
      simpa [smul_eq_mul, μU, mul_assoc] using
        hgrad_loc.integrable_smul_right_of_hasCompactSupport
          (hφ_cont.mul hψ_cont) hψφ_compact
    have hu_mul2ψ_int :
        MeasureTheory.Integrable (fun x => (u x * dφ x) * ψ x) μU := by
      simpa [smul_eq_mul, μU, mul_assoc, mul_left_comm, mul_comm] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hmul2_cont hmul2_compact
    have hprod_deriv :
        ∀ x, (fderiv ℝ ψφ x) ei = φ x * dψ x + ψ x * dφ x := by
      intro x
      have hφ_diff : DifferentiableAt ℝ φ x :=
        (hφ.contDiffAt).differentiableAt (by simp)
      have hψ_diff : DifferentiableAt ℝ ψ x :=
        (hψ_smooth.contDiffAt).differentiableAt (by simp)
      rw [show ψφ = φ * ψ by rfl, fderiv_mul hφ_diff hψ_diff]
      simp [dφ, dψ, ei, smul_eq_mul]
    have hleft_eq :
        ∫ x, (φ x * u x) * dψ x ∂μU =
          ∫ x, u x * (φ x * dψ x) ∂μU := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro x
      ring
    have hsplit :
        ∫ x, u x * (φ x * dψ x) ∂μU =
          ∫ x, u x * (fderiv ℝ ψφ x) ei ∂μU -
            ∫ x, u x * (ψ x * dφ x) ∂μU := by
      calc
        ∫ x, u x * (φ x * dψ x) ∂μU
            = ∫ x, (u x * (fderiv ℝ ψφ x) ei) - u x * (ψ x * dφ x) ∂μU := by
                refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
                intro x
                dsimp only
                rw [hprod_deriv x]
                ring
        _ = ∫ x, u x * (fderiv ℝ ψφ x) ei ∂μU -
              ∫ x, u x * (ψ x * dφ x) ∂μU := by
                rw [MeasureTheory.integral_sub hu_ψφ_int hu_mul2_int]
    have hright_eq :
        -∫ x, u.grad x i * ψφ x ∂μU -
            ∫ x, u x * (ψ x * dφ x) ∂μU =
          -∫ x, (φ x * u.grad x i + u x * dφ x) * ψ x ∂μU := by
      have hgrad_term :
          ∫ x, u.grad x i * ψφ x ∂μU =
            ∫ x, u.grad x i * (φ x * ψ x) ∂μU := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
        intro x
        simp [ψφ]
      have hu_term :
          ∫ x, u x * (ψ x * dφ x) ∂μU =
            ∫ x, (u x * dφ x) * ψ x ∂μU := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
        intro x
        ring
      have hsum :
          ∫ x, (φ x * u.grad x i + u x * dφ x) * ψ x ∂μU =
            ∫ x, u.grad x i * (φ x * ψ x) ∂μU +
              ∫ x, (u x * dφ x) * ψ x ∂μU := by
        calc
          ∫ x, (φ x * u.grad x i + u x * dφ x) * ψ x ∂μU
              = ∫ x, u.grad x i * (φ x * ψ x) + (u x * dφ x) * ψ x ∂μU := by
                  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
                  intro x
                  ring
          _ = ∫ x, u.grad x i * (φ x * ψ x) ∂μU +
                ∫ x, (u x * dφ x) * ψ x ∂μU := by
                  rw [MeasureTheory.integral_add hgrad_mul1_int hu_mul2ψ_int]
      rw [hgrad_term, hu_term, hsum]
      ring
    calc
      ∫ x, (φ x * u x) * dψ x ∂μU
          = ∫ x, u x * (φ x * dψ x) ∂μU := hleft_eq
      _ = ∫ x, u x * (fderiv ℝ ψφ x) ei ∂μU -
            ∫ x, u x * (ψ x * dφ x) ∂μU := hsplit
      _ = -∫ x, u.grad x i * ψφ x ∂μU -
            ∫ x, u x * (ψ x * dφ x) ∂μU := by
            rw [hu_eq]
      _ = -∫ x, (φ x * u.grad x i + u x * dφ x) * ψ x ∂μU := hright_eq

@[simp] theorem mulContDiffHasCompactSupport_toFun (hp : 1 ≤ p)
    (u : W1pFunction U p) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_compact : HasCompactSupport φ) :
    (u.mulContDiffHasCompactSupport hp hφ hφ_compact).toFun = fun x => φ x * u x :=
  rfl

@[simp] theorem mulContDiffHasCompactSupport_grad (hp : 1 ≤ p)
    (u : W1pFunction U p) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_compact : HasCompactSupport φ) :
    (u.mulContDiffHasCompactSupport hp hφ hφ_compact).grad =
      fun x i => φ x * u.grad x i + u x * (fderiv ℝ φ x) (basisVec i) :=
  rfl

/-! ## 5. Concrete Sobolev Cutoff Gluing for Theorem 2.1 (Equation (5.3) and the Proof of Lemma 5.2) -/

/-- **Sobolev cutoff gluing (`glueWithCutoff`, Equation (5.3), `eq:tileglue`, and the glued map in the
proof of Lemma 5.2, of `G_closure.tex`)**:
Given an outer reference function $u \in W^{1,p}(U)$ (e.g. the tile map $u_{k,a}$ in (5.3)
or the target map $u$ in the proof of Lemma 5.2), an inner function $v \in W^{1,p}(U)$
(e.g. the comparison map $v_{k,a}$ in (5.3) or the recovery map $w_k$ in the proof of Lemma 5.2),
and a smooth compactly supported cutoff
$\vartheta \in C^\infty_c(\mathbb{R}^d)$, the glued function
$$w := u + \vartheta (v - u) = \vartheta v + (1 - \vartheta) u$$
belongs to $W^{1,p}(U)$ for all $1 \le p \le \infty$. -/
noncomputable def glueWithCutoff (hp : 1 ≤ p)
    (u v : W1pFunction U p) {ϑ : Vec d → ℝ} (hϑ : ContDiff ℝ (⊤ : ℕ∞) ϑ)
    (hϑ_compact : HasCompactSupport ϑ) : W1pFunction U p :=
  u.add hp ((v.sub hp u).mulContDiffHasCompactSupport hp hϑ hϑ_compact)

/-- Convex-combination identity for the glued function:
$$w(x) = \vartheta(x) v(x) + (1 - \vartheta(x)) u(x).$$ -/
theorem glueWithCutoff_toFun (hp : 1 ≤ p)
    (u v : W1pFunction U p) {ϑ : Vec d → ℝ} (hϑ : ContDiff ℝ (⊤ : ℕ∞) ϑ)
    (hϑ_compact : HasCompactSupport ϑ) (x : Vec d) :
    (glueWithCutoff hp u v hϑ hϑ_compact).toFun x =
      ϑ x * v x + (1 - ϑ x) * u x := by
  dsimp [glueWithCutoff, add, mulContDiffHasCompactSupport, sub, constSmul]
  ring

/-- Weak gradient decomposition for the glued function ((5.3), `eq:tileglue`, and the glued map in
the proof of Lemma 5.2):
$$\partial_i w(x) = \vartheta(x)\,\partial_i v(x) + (1 - \vartheta(x))\,\partial_i u(x)
  + (v(x) - u(x))\,\partial_i \vartheta(x).$$ -/
theorem glueWithCutoff_grad (hp : 1 ≤ p)
    (u v : W1pFunction U p) {ϑ : Vec d → ℝ} (hϑ : ContDiff ℝ (⊤ : ℕ∞) ϑ)
    (hϑ_compact : HasCompactSupport ϑ) (x : Vec d) (i : Fin d) :
    (glueWithCutoff hp u v hϑ hϑ_compact).grad x i =
      ϑ x * v.grad x i + (1 - ϑ x) * u.grad x i +
        (v x - u x) * (fderiv ℝ ϑ x) (basisVec i) := by
  dsimp [glueWithCutoff, add, mulContDiffHasCompactSupport, sub, constSmul]
  ring

/-- On the inner region where $\vartheta(x) = 1$, the glued function agrees with $v(x)$. -/
theorem glueWithCutoff_eq_inner_of_eq_one (hp : 1 ≤ p)
    (u v : W1pFunction U p) {ϑ : Vec d → ℝ} (hϑ : ContDiff ℝ (⊤ : ℕ∞) ϑ)
    (hϑ_compact : HasCompactSupport ϑ) {x : Vec d} (hx : ϑ x = 1) :
    (glueWithCutoff hp u v hϑ hϑ_compact).toFun x = v x := by
  rw [glueWithCutoff_toFun, hx]
  ring

/-- Outside $\operatorname{tsupport}\vartheta$ (in particular near the boundary $\partial U$
when $\operatorname{tsupport}\vartheta \subset U$), the glued function agrees with $u(x)$
and its weak gradient agrees with $\nabla u(x)$. -/
theorem glueWithCutoff_eq_outer_of_notMem_tsupport (hp : 1 ≤ p)
    (u v : W1pFunction U p) {ϑ : Vec d → ℝ} (hϑ : ContDiff ℝ (⊤ : ℕ∞) ϑ)
    (hϑ_compact : HasCompactSupport ϑ) {x : Vec d} (hx : x ∉ tsupport ϑ) :
    (glueWithCutoff hp u v hϑ hϑ_compact).toFun x = u x ∧
      ∀ i : Fin d, (glueWithCutoff hp u v hϑ hϑ_compact).grad x i = u.grad x i := by
  have hϑ0 : ϑ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hϑ_eq : ϑ =ᶠ[nhds x] 0 :=
    (isClosed_tsupport (f := ϑ)).isOpen_compl.eventually_mem hx |>.mono
      (fun y hy => image_eq_zero_of_notMem_tsupport hy)
  have hdf0 : fderiv ℝ ϑ x = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hϑ_eq]
    simp
  refine ⟨?_, ?_⟩
  · rw [glueWithCutoff_toFun, hϑ0]
    ring
  · intro i
    rw [glueWithCutoff_grad, hϑ0, hdf0]
    simp

/-- **Concrete Collar Gluing for Proposition 5.1 (Equation (5.3), `eq:tileglue`, of `G_closure.tex`)**:
Gluing $u, v \in W^{1,p}((0,1)^d)$ ($1 \le p \le \infty$) with the smooth collar cutoff
`unitCubeCollarCutoff d δ` ($\delta \in (0, 1/4)$) yields a function
$w \in W^{1,p}((0,1)^d)$ such that:
1. $w = v$ on the inner closed cube $Q_\delta = [\delta, 1 - \delta]^d$;
2. $w = u$ and $\nabla w = \nabla u$ outside $[\delta/2, 1 - \delta/2]^d$ (hence in a neighborhood of $\partial(0,1)^d$);
3. For every $x \in (0,1)^d$ and coordinate $i$, the collar cutoff error in $\partial_i w(x)$ is bounded by
   $$\bigl|\partial_i w(x) - \bigl(\vartheta_\delta(x)\,\partial_i v(x) + (1 - \vartheta_\delta(x))\,\partial_i u(x)\bigr)\bigr|
     \le \frac{32}{\delta}\,|v(x) - u(x)|.$$ -/
theorem unitCube_collar_gluing_properties {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {δ : ℝ} (hδ_pos : 0 < δ) (_hδ_lt : δ < 1 / 4)
    (u v : W1pFunction (supercellOpen d 1) p) :
    let ϑ := unitCubeCollarCutoff d δ
    let w := glueWithCutoff hp u v (unitCubeCollarCutoff_contDiff d δ)
      (unitCubeCollarCutoff_hasCompactSupport d hδ_pos)
    (∀ x ∈ innerClosedCube d δ, w.toFun x = v.toFun x) ∧
    (∀ x ∉ innerClosedCube d (δ / 2), w.toFun x = u.toFun x) ∧
    (∀ x : Vec d, ∀ i : Fin d,
      |w.grad x i - (ϑ x * v.grad x i + (1 - ϑ x) * u.grad x i)| ≤
        (32 / δ) * |v.toFun x - u.toFun x|) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact glueWithCutoff_eq_inner_of_eq_one hp u v
      (unitCubeCollarCutoff_contDiff d δ) (unitCubeCollarCutoff_hasCompactSupport d hδ_pos)
      (unitCubeCollarCutoff_eq_one_on_inner d hδ_pos hx)
  · intro x hx
    rw [glueWithCutoff_toFun, unitCubeCollarCutoff_eq_zero_outside_half d hδ_pos hx]
    ring
  · intro x i
    have hgrad := glueWithCutoff_grad hp u v
      (unitCubeCollarCutoff_contDiff d δ) (unitCubeCollarCutoff_hasCompactSupport d hδ_pos) x i
    have hdiff :
        (glueWithCutoff hp u v (unitCubeCollarCutoff_contDiff d δ)
          (unitCubeCollarCutoff_hasCompactSupport d hδ_pos)).grad x i -
          (unitCubeCollarCutoff d δ x * v.grad x i +
            (1 - unitCubeCollarCutoff d δ x) * u.grad x i) =
          (v.toFun x - u.toFun x) * (fderiv ℝ (unitCubeCollarCutoff d δ) x) (basisVec i) := by
      rw [hgrad]
      ring
    rw [hdiff, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (unitCubeCollarCutoff_deriv_bound d hδ_pos x i) (abs_nonneg _)

end W1pFunction

/-- **Concrete Sobolev Rescaling and Smooth Collar Gluing for Theorem 2.1
(proof of Lemma 3.1, Equation (5.3), and proof of Lemma 5.2 of `G_closure.tex`)**:
For any dimension $d \in \mathbb{N}$ and exponent $1 \le p \le \infty$:
1. **Homogenization Rescaling (proof of Lemma 3.1)**: For every $a > 0$, open set $U \subset \mathbb{R}^d$,
   and $u \in L^p(a \cdot U)$ with weak gradient $Du \in L^p(a \cdot U; \mathbb{R}^d)$, the rescaled
   map $U_a(x) := a^{-1} u(a \cdot x)$ belongs to $L^p(U)$ and has weak gradient
   $DU_a(x) = Du(a \cdot x) \in L^p(U; \mathbb{R}^d)$ on $U$.
2. **Smooth Collar Cutoff & Sobolev Gluing on $Q = (0,1)^d$ ((5.3) and the proof of Lemma 5.2)**:
   For every collar width $\delta \in (0, 1/4)$, there exists a smooth cutoff
   $\vartheta_\delta \in C^\infty_c((0,1)^d)$ valued in $[0,1]$, equal to $1$ on
   $Q_\delta = [\delta, 1 - \delta]^d$, equal to $0$ outside $Q_{\delta/2}$, and satisfying
   $|\partial_i \vartheta_\delta(x)| \le 32/\delta$, such that for any
   $u, v \in W^{1,p}((0,1)^d)$ (with weak gradients $Du, Dv \in L^p((0,1)^d;\mathbb{R}^d)$),
   the glued map
   $$w(x) := \vartheta_\delta(x) v(x) + (1 - \vartheta_\delta(x)) u(x)$$
   belongs to $L^p((0,1)^d)$ with weak gradient
   $$Dw(x)_i := \vartheta_\delta(x) Dv(x)_i + (1 - \vartheta_\delta(x)) Du(x)_i
     + (v(x) - u(x))\,\partial_i \vartheta_\delta(x) \in L^p((0,1)^d),$$
   agrees with $v$ on $Q_\delta$, agrees with $u$ outside $Q_{\delta/2}$, and satisfies
   $$\bigl|Dw(x)_i - \bigl(\vartheta_\delta(x) Dv(x)_i + (1 - \vartheta_\delta(x)) Du(x)_i\bigr)\bigr|
     \le \frac{32}{\delta}\,|v(x) - u(x)|.$$ -/
theorem sobolev_collar_gluing_and_rescaling (d : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∀ {a : ℝ}, 0 < a → ∀ (U : Set (Vec d)) (u : Vec d → ℝ) (Du : Vec d → Vec d),
      MemLpOn (a • U) p u → GradMemLpOn (a • U) p Du → HasWeakGradientOn (a • U) u Du →
      MemLpOn U p (fun x => a⁻¹ * u (a • x)) ∧
      GradMemLpOn U p (fun x => Du (a • x)) ∧
      HasWeakGradientOn U (fun x => a⁻¹ * u (a • x)) (fun x => Du (a • x))) ∧
    (∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 →
      ∃ ϑ : Vec d → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ϑ ∧
        HasCompactSupport ϑ ∧
        tsupport ϑ ⊆ supercellOpen d 1 ∧
        (∀ x : Vec d, ϑ x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ innerClosedCube d δ, ϑ x = 1) ∧
        (∀ x ∉ innerClosedCube d (δ / 2), ϑ x = 0) ∧
        (∀ (x : Vec d) (i : Fin d), |fderiv ℝ ϑ x (basisVec i)| ≤ 32 / δ) ∧
        (∀ (u v : Vec d → ℝ) (Du Dv : Vec d → Vec d),
          MemLpOn (supercellOpen d 1) p u → GradMemLpOn (supercellOpen d 1) p Du →
          HasWeakGradientOn (supercellOpen d 1) u Du →
          MemLpOn (supercellOpen d 1) p v → GradMemLpOn (supercellOpen d 1) p Dv →
          HasWeakGradientOn (supercellOpen d 1) v Dv →
          let w : Vec d → ℝ := fun x => ϑ x * v x + (1 - ϑ x) * u x
          let Dw : Vec d → Vec d := fun x i =>
            ϑ x * Dv x i + (1 - ϑ x) * Du x i + (v x - u x) * (fderiv ℝ ϑ x) (basisVec i)
          MemLpOn (supercellOpen d 1) p w ∧
          GradMemLpOn (supercellOpen d 1) p Dw ∧
          HasWeakGradientOn (supercellOpen d 1) w Dw ∧
          (∀ x ∈ innerClosedCube d δ, w x = v x) ∧
          (∀ x ∉ innerClosedCube d (δ / 2), w x = u x) ∧
          (∀ (x : Vec d) (i : Fin d),
            |Dw x i - (ϑ x * Dv x i + (1 - ϑ x) * Du x i)| ≤ (32 / δ) * |v x - u x|))) := by
  refine ⟨?_, ?_⟩
  · intro a ha U u Du hu hDu hweak
    let uW : W1pFunction (a • U) p :=
      { toFun := u, grad := Du, memLp := hu, gradMemLp := hDu, hasWeakGradient := hweak }
    let res := uW.homogenizationRescale hp ha
    exact ⟨res.memLp, res.gradMemLp, res.hasWeakGradient⟩
  · intro δ hδ_pos hδ_lt
    refine ⟨unitCubeCollarCutoff d δ,
      unitCubeCollarCutoff_contDiff d δ,
      unitCubeCollarCutoff_hasCompactSupport d hδ_pos,
      unitCubeCollarCutoff_tsupport_subset_unitCube d hδ_pos hδ_lt,
      unitCubeCollarCutoff_mem_Icc d δ,
      fun x hx => unitCubeCollarCutoff_eq_one_on_inner d hδ_pos hx,
      fun x hx => unitCubeCollarCutoff_eq_zero_outside_half d hδ_pos hx,
      fun x i => unitCubeCollarCutoff_deriv_bound d hδ_pos x i,
      ?_⟩
    intro u v Du Dv hu hDu hweaku hv hDv hweakv
    let uW : W1pFunction (supercellOpen d 1) p :=
      { toFun := u, grad := Du, memLp := hu, gradMemLp := hDu, hasWeakGradient := hweaku }
    let vW : W1pFunction (supercellOpen d 1) p :=
      { toFun := v, grad := Dv, memLp := hv, gradMemLp := hDv, hasWeakGradient := hweakv }
    let wW := W1pFunction.glueWithCutoff hp uW vW
      (unitCubeCollarCutoff_contDiff d δ) (unitCubeCollarCutoff_hasCompactSupport d hδ_pos)
    have hw_eq : wW.toFun = fun x =>
        unitCubeCollarCutoff d δ x * v x + (1 - unitCubeCollarCutoff d δ x) * u x := by
      funext x
      exact W1pFunction.glueWithCutoff_toFun hp uW vW
        (unitCubeCollarCutoff_contDiff d δ) (unitCubeCollarCutoff_hasCompactSupport d hδ_pos) x
    have hDw_eq : wW.grad = fun x i =>
        unitCubeCollarCutoff d δ x * Dv x i + (1 - unitCubeCollarCutoff d δ x) * Du x i +
          (v x - u x) * (fderiv ℝ (unitCubeCollarCutoff d δ) x) (basisVec i) := by
      funext x i
      exact W1pFunction.glueWithCutoff_grad hp uW vW
        (unitCubeCollarCutoff_contDiff d δ) (unitCubeCollarCutoff_hasCompactSupport d hδ_pos) x i
    have hprops := W1pFunction.unitCube_collar_gluing_properties hp hδ_pos hδ_lt uW vW
    dsimp only at hprops ⊢
    rw [hw_eq, hDw_eq] at hprops
    have hmemLp : MemLpOn (supercellOpen d 1) p
        (fun x => unitCubeCollarCutoff d δ x * v x + (1 - unitCubeCollarCutoff d δ x) * u x) := by
      rw [← hw_eq]
      exact wW.memLp
    have hgradMemLp : GradMemLpOn (supercellOpen d 1) p
        (fun x i => unitCubeCollarCutoff d δ x * Dv x i +
          (1 - unitCubeCollarCutoff d δ x) * Du x i +
          (v x - u x) * (fderiv ℝ (unitCubeCollarCutoff d δ) x) (basisVec i)) := by
      rw [← hDw_eq]
      exact wW.gradMemLp
    have hweakGrad : HasWeakGradientOn (supercellOpen d 1)
        (fun x => unitCubeCollarCutoff d δ x * v x + (1 - unitCubeCollarCutoff d δ x) * u x)
        (fun x i => unitCubeCollarCutoff d δ x * Dv x i +
          (1 - unitCubeCollarCutoff d δ x) * Du x i +
          (v x - u x) * (fderiv ℝ (unitCubeCollarCutoff d δ) x) (basisVec i)) := by
      rw [← hw_eq, ← hDw_eq]
      exact wW.hasWeakGradient
    exact ⟨hmemLp, hgradMemLp, hweakGrad, hprops.1, hprops.2.1, hprops.2.2⟩

end GClosure.Homogenization

