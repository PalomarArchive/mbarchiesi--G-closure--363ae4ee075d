module

public import GClosure.Homogenization.LowerComparison
public import GClosure.Homogenization.UpperComparison

@[expose] public section

/-!
# Registry form of Theorem 2.1

Self-contained, structure-free restatement of Theorem 2.1 (the same definitions are repeated
in `Statements.lean`), and its proof from
`Variational.lowerComparison_of_gammaConverges` and
`Variational.upperComparison_of_gammaConverges`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 4. Continuity of periodic homogenization (Theorem 2.1) -/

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
def HomogenizationContinuity : Prop :=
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

/-! ## Bridge to the bundled variational model -/

section Bridge

open GClosure.Homogenization

/-- The registry matrix norm is the Frobenius norm of the bundled model. -/
theorem matNorm_eq_frobeniusNorm {m n : ℕ} (A : Mat m n) :
    matNorm A = Variational.frobeniusNorm A := rfl

/-- A periodic Carathéodory density, bundled as a `Variational.PeriodicDensity`. -/
noncomputable def toPeriodicDensity {m n : ℕ} (f : Vec n → Mat m n → ℝ)
    (hf : IsPeriodicCaratheodoryDensity f) : Variational.PeriodicDensity m n where
  toFun := f
  nonneg := hf.1
  measurable_space := hf.2.1
  continuous_matrix := hf.2.2.1
  periodic := hf.2.2.2

/-- Upper growth transfers to the bundled density. -/
theorem HasUpperPGrowth.toVariational {m n : ℕ} {f : Vec n → Mat m n → ℝ}
    {hf : IsPeriodicCaratheodoryDensity f} {p : ℝ≥0∞} {C : ℝ}
    (h : HasUpperPGrowth f p C) :
    Variational.HasUpperPGrowth (toPeriodicDensity f hf) p C := h

/-- The growth class `𝓕(α, p, Q)` transfers to the bundled density. -/
theorem HasPGrowth.toVariational {m n : ℕ} {f : Vec n → Mat m n → ℝ}
    {hf : IsPeriodicCaratheodoryDensity f} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ}
    (h : HasPGrowth f p α₁ α₂ α₃) :
    Variational.HasPGrowth (toPeriodicDensity f hf) p α₁ α₂ α₃ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A registry Sobolev pair as a bundled `Variational.SobolevMap`. -/
def SobolevPair.toSobolevMap {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (u : SobolevPair m n U p) : Variational.SobolevMap m n U p := fun a =>
  { toFun := fun x => u.val.1 x a
    grad := fun x i => u.val.2 x a i
    memLp := u.property.1 a
    gradMemLp := fun i => u.property.2.1 a i
    hasWeakGradient := u.property.2.2 a }

/-- A bundled `Variational.SobolevMap` as a registry Sobolev pair. -/
def SobolevPair.ofSobolevMap {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (u : Variational.SobolevMap m n U p) : SobolevPair m n U p :=
  ⟨(u.value, u.gradient), fun a => (u a).memLp, fun a i => (u a).gradMemLp i,
    fun a => (u a).hasWeakGradient⟩

theorem SobolevPair.lpData_toSobolevMap {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (u : SobolevPair m n U p) : u.toSobolevMap.lpData = u.lpData := rfl

theorem SobolevPair.lpData_ofSobolevMap {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (u : Variational.SobolevMap m n U p) : (SobolevPair.ofSobolevMap u).lpData = u.lpData := rfl

theorem SobolevPair.gradient_toSobolevMap {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (u : SobolevPair m n U p) : u.toSobolevMap.gradient = u.val.2 := rfl

/-- The registry energy of a Sobolev pair is the bundled functional. -/
theorem integralFunctional_eq_functional {m n : ℕ} {U : Set (Vec n)} {p : ℝ≥0∞}
    (f : Vec n → Mat m n → ℝ) (hf : IsPeriodicCaratheodoryDensity f)
    (u : Variational.SobolevMap m n U p) :
    integralFunctional f U (SobolevPair.ofSobolevMap u).val.2 =
      Variational.functional (toPeriodicDensity f hf) U u := rfl

/-- Registry Γ-convergence implies the bundled sequential Γ-convergence. -/
theorem GammaConvergesOnUnitCube.toVariational {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {fSeq : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hfSeq : ∀ k, IsPeriodicCaratheodoryDensity (fSeq k))
    (hf : IsPeriodicCaratheodoryDensity f)
    (hΓ : GammaConvergesOnUnitCube p fSeq f) :
    Variational.SequentialGammaConverges p (fun k => toPeriodicDensity (fSeq k) (hfSeq k))
      (toPeriodicDensity f hf) where
  liminf u v σ hσ hw :=
    hΓ.1 (SobolevPair.ofSobolevMap u) (fun k => SobolevPair.ofSobolevMap (v k)) σ hσ hw
  recovery u := by
    obtain ⟨v, hv, hle⟩ := hΓ.2 (SobolevPair.ofSobolevMap u)
    exact ⟨fun k => (v k).toSobolevMap, hv, hle⟩

/-- A registry corrector as a bundled `Variational.PeriodicCorrector`. -/
def PeriodicSobolevCorrector.toVariational {m n : ℕ} {p : ℝ≥0∞} {L : ℕ}
    (φ : PeriodicSobolevCorrector m n p L) : Variational.PeriodicCorrector m n p L where
  value := φ.val.1
  gradient := φ.val.2
  periodic_value := φ.property.1
  periodic_gradient := φ.property.2.1
  value_memLp_loc := φ.property.2.2.1
  gradient_memLp_loc := φ.property.2.2.2.1
  hasWeakGradient := φ.property.2.2.2.2

/-- A bundled `Variational.PeriodicCorrector` as a registry corrector. -/
def PeriodicSobolevCorrector.ofVariational {m n : ℕ} {p : ℝ≥0∞} {L : ℕ}
    (φ : Variational.PeriodicCorrector m n p L) : PeriodicSobolevCorrector m n p L :=
  ⟨(φ.value, φ.gradient), φ.periodic_value, φ.periodic_gradient, φ.value_memLp_loc,
    φ.gradient_memLp_loc, φ.hasWeakGradient⟩

/-- The registry supercell formula equals the bundled one. -/
theorem cellEnergy_eq {m n : ℕ} (p : ℝ≥0∞) (f : Vec n → Mat m n → ℝ)
    (hf : IsPeriodicCaratheodoryDensity f) (L : ℕ) (ξ : Mat m n) :
    cellEnergy p f L ξ = Variational.cellEnergy p (toPeriodicDensity f hf) L ξ := by
  apply le_antisymm
  · exact le_iInf fun φ => iInf_le_of_le (PeriodicSobolevCorrector.ofVariational φ) le_rfl
  · exact le_iInf fun φ => iInf_le_of_le φ.toVariational le_rfl

/-- The registry homogenized density equals the bundled one. -/
theorem homogenizedEnergy_eq {m n : ℕ} (p : ℝ≥0∞) (f : Vec n → Mat m n → ℝ)
    (hf : IsPeriodicCaratheodoryDensity f) (ξ : Mat m n) :
    homogenizedEnergy p f ξ = Variational.homogenizedEnergy p (toPeriodicDensity f hf) ξ := by
  unfold homogenizedEnergy Variational.homogenizedEnergy
  exact iInf_congr fun L => cellEnergy_eq p f hf L.val ξ

end Bridge

/-- **Theorem 2.1 (continuity of periodic homogenization)**, registry form. Proved by
transporting the hypotheses to the bundled model of `VariationalModel.lean` and applying the
comparison lemmas `Variational.lowerComparison_of_gammaConverges` and
`Variational.upperComparison_of_gammaConverges` (which need no positivity hypothesis on `m`, `n`
or `C_f`). -/
theorem homogenization_continuity : HomogenizationContinuity := by
  intro m n p _ hp hp_top fSeq f α₁ α₂ α₃ C_f hfSeq hf hgrowth hf_up hΓ ξ
  have hΓ' := hΓ.toVariational hfSeq hf
  have hg : ∀ k, GClosure.Homogenization.Variational.HasPGrowth
      (toPeriodicDensity (fSeq k) (hfSeq k)) p α₁ α₂ α₃ := fun k => (hgrowth k).toVariational
  have hup : GClosure.Homogenization.Variational.HasUpperPGrowth (toPeriodicDensity f hf) p C_f :=
    hf_up.toVariational
  have key := GClosure.Homogenization.Variational.tendsto_energies_of_comparisons hup
    (GClosure.Homogenization.Variational.lowerComparison_of_gammaConverges hp hp_top.ne hg hup
      hΓ' ξ)
    (GClosure.Homogenization.Variational.upperComparison_of_gammaConverges hp hp_top.ne hg hup
      hΓ' ξ)
  simp only [homogenizedEnergy_eq p _ (hfSeq _), homogenizedEnergy_eq p f hf,
    cellEnergy_eq p _ (hfSeq _), cellEnergy_eq p f hf]
  exact key

end GClosure.Registry
