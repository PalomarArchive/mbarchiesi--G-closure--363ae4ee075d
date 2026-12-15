module

public import GClosure.LocalClosure.BoxUrysohn
public import GClosure.LocalClosure.CountableL1
public import GClosure.LocalClosure.FreezingPoints
public import GClosure.LocalClosure.QuasiconvexStability

@[expose] public section

/-!
# Freezing quasiconvex densities by stability

H3 applies to almost-everywhere convergence simultaneously at all matrix arguments.
On a box, convergence in mean at a countable dense set suffices. Apply the proved
local Lipschitz estimate to a common subsequence and use the uniform recovery bound
on boxes to return to the whole sequence. Differentiation on shrinking cubes then
gives H5 on a single full-measure set of base points for every choice of scales.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GClosure.Registry

open GClosure.Foundations

/-- On a box, H3 gives `Γ`-convergence from `L¹` convergence at a dense sequence of matrices. -/
theorem gammaConvergesOn_of_lintegral_dense {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α₁ α₂ α₃ : ℝ} (hp : 1 < p) (hpt : p < ⊤)
    (hstab : QuasiconvexStability m n p α₁ α₂ α₃)
    {U : Set (Vec n)} (hU : IsOpenBox U)
    {V : ℕ → Vec n → Mat m n → ℝ} {W : Vec n → Mat m n → ℝ}
    (hV : ∀ k, InGrowthClassOn p α₁ α₂ α₃ U (V k)) (hW : InGrowthClassOn p α₁ α₂ α₃ U W)
    (hq : ∀ k, ∀ᵐ y ∂volume.restrict U, IsQuasiconvex (V k y))
    {D : ℕ → Mat m n} (hD : DenseRange D)
    (hL : ∀ s, Tendsto (fun k => ∫⁻ y in U,
      ENNReal.ofReal |V k y (D s) - W y (D s)|) atTop (𝓝 0)) :
    GammaConvergesOn p U V W := by
  refine gammaConvergesOn_of_forall_subseq_box hp hpt.ne hU hV hW fun σ hσ => ?_
  let g (s k : ℕ) (y : Vec n) := V (σ k) y (D s) - W y (D s)
  have hm : ∀ s k, AEMeasurable (g s k) (volume.restrict U) :=
    fun s k => ((hV (σ k)).1 (D s)).sub (hW.1 (D s))
  obtain ⟨τ, hτ, hconv⟩ := exists_subseq_ae_tendsto_of_countable_lintegral g (fun _ => 0) hm
    (fun s => by simp only [sub_zero]; exact (hL s).comp hσ.tendsto_atTop)
  have hv := fun k => hV (σ (τ k))
  have hqv := fun k => hq (σ (τ k))
  refine ⟨τ, hτ, hstab hp hpt U hU.isOpen hU.isBounded _ W hv hW hqv ?_ U hU.isOpen subset_rfl⟩
  refine ae_forall_tendsto_of_dense hp.le hpt.ne hp hv hW hqv (countable_range D) hD ?_
  rintro ξ ⟨s, rfl⟩
  filter_upwards [hconv] with y hy
  exact tendsto_sub_nhds_zero_iff.mp (hy s)

/-- **H5 follows from H3** with the same dimensions, exponent and growth constants. -/
theorem freezingLemma_of_quasiconvexStability (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (α₁ α₂ α₃ : ℝ) (hstab : QuasiconvexStability m n p α₁ α₂ α₃) :
    FreezingLemma m n p α₁ α₂ α₃ := by
  intro hp hpt Ω hΩ hΩb f hf hq
  have : TopologicalSpace.SeparableSpace (Mat m n) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Fin m → Fin n → ℝ))
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (Mat m n)
  have hleb := ae_all_iff.mpr fun s => ae_tendsto_density_cube_sub hΩ hΩb hf (D s)
  filter_upwards [ae_restrict_mem hΩ.measurableSet, hf.2, hleb] with x₀ hx hg hd ρ hρ hlim
  obtain ⟨r, hr, heq, hsub⟩ := exists_scales_in_domain hΩ hx hρ hlim
  let V (k : ℕ) (y : Vec n) := f (affMap (r k) x₀ y)
  have hV : ∀ k, InGrowthClassOn p α₁ α₂ α₃ (supercellOpen n 1) (V k) :=
    fun k => InGrowthClassOn.comp_affMap (hr k) x₀ (hsub k) hf
  have hVq : ∀ k, ∀ᵐ y ∂volume.restrict (supercellOpen n 1), IsQuasiconvex (V k y) :=
    fun k => ae_comp_affMap (hr k) x₀ (hsub k) hq
  have hΓ := gammaConvergesOn_of_lintegral_dense hp hpt hstab (isOpenBox_supercellOpen n)
    hV (inGrowthClassOn_const hg _) hVq hD (fun s => hd s r hr (hlim.congr' heq) hsub)
  refine GammaConvergesOn.of_eventually_eq ?_ hΓ
  filter_upwards [heq] with k hk
  funext y ξ
  simp only [V, affMap, hk, add_comm x₀]

/-- Freezing on the unit cube (H5) using the proved stability theorem (H3). -/
theorem freezingLemma (m n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α₁ α₂ α₃ : ℝ) :
    FreezingLemma m n p α₁ α₂ α₃ :=
  freezingLemma_of_quasiconvexStability m n p α₁ α₂ α₃
    (quasiconvexStability m n p α₁ α₂ α₃)

end GClosure.Registry
