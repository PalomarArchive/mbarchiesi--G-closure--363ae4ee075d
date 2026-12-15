module

public import GClosure.Example.Defs
public import GClosure.Homogenization.RegistryStatement

@[expose] public section

/-!
# Section 8: objects of the chain argument (Lemma 8.3)

Definitions only.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace GClosure.Example

open GClosure.Foundations GClosure.Registry

/-- The standing hypotheses of the chain argument: `G` is an `L`-periodic, locally square
integrable weak gradient on the plane of the locally square integrable map `u`. A competitor
`u(x) = ξ x + φ(x)` with `φ ∈ W^{1,4}_per(LQ; ℝ²)` gives such a pair with `G = ξ + Dφ`. -/
structure IsPeriodicGradientField (L : ℕ) (u : Vec 2 → Vec 2) (G : Vec 2 → Mat 2 2) : Prop where
  weak : ∀ a : Fin 2, HasWeakGradientOn Set.univ (fun x => u x a) (fun x i => G x a i)
  memLp_map : ∀ R > 0, ∀ a : Fin 2, MemLp (fun x => u x a) 2
    (volume.restrict {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R})
  memLp_grad : ∀ R > 0, ∀ a i : Fin 2, MemLp (fun x => G x a i) 2
    (volume.restrict {x : Vec 2 | ∀ i, x i ∈ Set.Ioo (-R) R})
  periodic : IsPeriodicOnSupercell L G

/-- The unit complex number `ρ` is admissible on the triangle `(k,h) + T_s` with error `ε`:
$\int_T |G - R_{\rho z^{k+h}} P_s|^2 \le \varepsilon$. (On `(k,h) + T_s` the gradient of the
reference map `v` is $R_{z^{k+h}} P_s$, so `ρ` is the rotation `R_T` of the paper.) -/
def TriangleClose (G : Vec 2 → Mat 2 2) (k h : ℤ) (s : Fin 2) (ρ : ℂ) (ε : ℝ≥0∞) : Prop :=
  ‖ρ‖ = 1 ∧
    ∫⁻ x in triangle k h s,
      ENNReal.ofReal (matNorm (G x - rotC (ρ * zC ^ (k + h)) * twoPhaseP s) ^ 2) ≤ ε

end GClosure.Example
