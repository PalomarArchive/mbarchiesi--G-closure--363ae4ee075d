module

public import GClosure.LocalClosure.DomainIndependenceStatement

@[expose] public section

/-!
# Domain independence of the localized `G`-class

Proof of `LocalizedGClassDomainIndependence`: for nonempty bounded open sets `Ω, Ω'`,
`𝒢_θ(Ω) = 𝒢_θ(Ω')`. By symmetry it suffices to prove `𝒢_θ(Ω) ⊆ 𝒢_θ(Ω')`. We choose an affine
map `φ(y) = ρ • y + a` with `ρ > 0` and `φ(Ω') ⊆ Ω`, and pull a realizing sequence `χ_k` on `Ω`
back to `χ_k ∘ φ` on `Ω'`.

1. A composition operator `g ↦ g ∘ φ` between `L^p` spaces when `φ` maps a measure to a positive
   finite multiple of another one (`compLpCLM`).
2. Affine changes of variables for (Lebesgue) integrals.
3. Pull-back of Sobolev pairs along `φ`: `v ↦ ρ⁻¹ v(φ ·)` with gradient `∇v(φ ·)`, built from
   `W1pFunction.translate` and `W1pFunction.homogenizationRescale`; it preserves weak convergence
   (it is induced by a continuous linear map of the `L^p` data).
4. Transport of `Γ`-convergence and of the weak-star convergence of the phases.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace GClosure.Registry

open GClosure.Foundations GClosure.Homogenization

/-! ## 1. Composition operators on `L^p` -/

section CompLp

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {φ : α → β} {c : ℝ≥0∞} {p : ℝ≥0∞}

theorem ae_eq_comp_of_map_eq_smul (hφ : AEMeasurable φ μ) (hc0 : c ≠ 0)
    (hmap : μ.map φ = c • ν) {g g' : β → ℝ} (h : g =ᵐ[ν] g') : g ∘ φ =ᵐ[μ] g' ∘ φ := by
  apply ae_eq_comp hφ
  rw [hmap]
  show ∀ᶠ x in ae (c • ν), g x = g' x
  rw [Measure.ae_ennreal_smul_measure_eq hc0]
  exact h

theorem memLp_comp_of_map_eq_smul (hφ : AEMeasurable φ μ) (hct : c ≠ ⊤)
    (hmap : μ.map φ = c • ν) {g : β → ℝ} (hg : MemLp g p ν) : MemLp (g ∘ φ) p μ :=
  MemLp.comp_of_map (by rw [hmap]; exact hg.smul_measure hct) hφ

theorem eLpNorm_comp_of_map_eq_smul (hφ : AEMeasurable φ μ) (hp : p ≠ ⊤)
    (hmap : μ.map φ = c • ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    eLpNorm (g ∘ φ) p μ = c ^ (1 / p).toReal * eLpNorm g p ν := by
  rw [← eLpNorm_map_measure (by rw [hmap]; exact hg.smul_measure c) hφ, hmap,
    eLpNorm_smul_measure_of_ne_top hp, smul_eq_mul]
  exact hg

variable [Fact (1 ≤ p)]

/-- Composition with `φ` as a linear map `L^p(ν) → L^p(μ)`, when `φ_* μ = c • ν`. -/
noncomputable def compLpLinear (hφ : AEMeasurable φ μ) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : μ.map φ = c • ν) : Lp ℝ p ν →ₗ[ℝ] Lp ℝ p μ where
  toFun g := (memLp_comp_of_map_eq_smul hφ hct hmap (Lp.memLp g)).toLp (g ∘ φ)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact ae_eq_comp_of_map_eq_smul hφ hc0 hmap (Lp.coeFn_add f g)
  map_smul' r g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact ae_eq_comp_of_map_eq_smul hφ hc0 hmap (Lp.coeFn_smul r g)

/-- Composition with `φ` as a continuous linear map `L^p(ν) → L^p(μ)`, when `φ_* μ = c • ν`
with `0 < c < ∞`. -/
noncomputable def compLpCLM (hp : p ≠ ⊤) (hφ : AEMeasurable φ μ) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : μ.map φ = c • ν) : Lp ℝ p ν →L[ℝ] Lp ℝ p μ :=
  (compLpLinear hφ hc0 hct hmap).mkContinuous (c ^ (1 / p).toReal).toReal fun g => by
    show ‖(memLp_comp_of_map_eq_smul hφ hct hmap (Lp.memLp g)).toLp (g ∘ φ)‖ ≤ _
    rw [Lp.norm_toLp, eLpNorm_comp_of_map_eq_smul hφ hp hmap (Lp.aestronglyMeasurable g),
      ENNReal.toReal_mul, Lp.norm_def]

theorem compLpCLM_toLp (hp : p ≠ ⊤) (hφ : AEMeasurable φ μ) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : μ.map φ = c • ν) {g : β → ℝ} (hg : MemLp g p ν) :
    compLpCLM hp hφ hc0 hct hmap (hg.toLp g) =
      (memLp_comp_of_map_eq_smul hφ hct hmap hg).toLp (g ∘ φ) := by
  show (memLp_comp_of_map_eq_smul hφ hct hmap (Lp.memLp _)).toLp _ = _
  apply MemLp.toLp_congr
  exact ae_eq_comp_of_map_eq_smul hφ hc0 hmap (MemLp.coeFn_toLp hg)

end CompLp

/-! ## 2. Affine changes of variables -/

section Affine

variable {n : ℕ}

/-- The affine map `y ↦ ρ • y + a`. -/
def affMap (ρ : ℝ) (a : Vec n) (y : Vec n) : Vec n := ρ • y + a

/-- The affine map as a homeomorphism. -/
noncomputable def affHomeomorph (ρ : ℝ) (hρ : ρ ≠ 0) (a : Vec n) : Vec n ≃ₜ Vec n :=
  (Homeomorph.smulOfNeZero ρ hρ).trans (Homeomorph.addRight a)

theorem coe_affHomeomorph (ρ : ℝ) (hρ : ρ ≠ 0) (a : Vec n) :
    ⇑(affHomeomorph ρ hρ a) = affMap ρ a := rfl

theorem measurableEmbedding_affMap {ρ : ℝ} (hρ : ρ ≠ 0) (a : Vec n) :
    MeasurableEmbedding (affMap ρ a) := by
  rw [← coe_affHomeomorph ρ hρ a]
  exact (affHomeomorph ρ hρ a).measurableEmbedding

theorem measurable_affMap (ρ : ℝ) (a : Vec n) : Measurable (affMap ρ a) :=
  (measurable_const_smul ρ).add_const a

theorem affMap_inv {ρ : ℝ} (hρ : ρ ≠ 0) (a x : Vec n) : affMap ρ a (ρ⁻¹ • (x - a)) = x := by
  simp [affMap, smul_smul, hρ]

theorem affMap_affMap_inv {ρ : ℝ} (hρ : ρ ≠ 0) (a y : Vec n) :
    affMap ρ⁻¹ (-(ρ⁻¹ • a)) (affMap ρ a y) = y := by
  simp only [affMap, smul_add, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  abel

theorem affMap_inv_affMap {ρ : ℝ} (hρ : ρ ≠ 0) (a x : Vec n) :
    affMap ρ a (affMap ρ⁻¹ (-(ρ⁻¹ • a)) x) = x := by
  simp only [affMap, smul_add, smul_smul, mul_inv_cancel₀ hρ, one_smul, smul_neg]
  abel

theorem image_affMap_eq_translateSet (ρ : ℝ) (a : Vec n) (A : Set (Vec n)) :
    affMap ρ a '' A = translateSet a (ρ • A) := by
  rw [← image_addRight_eq_translateSet, ← Set.image_smul, Set.image_image]
  rfl

theorem image_affMap_inv {ρ : ℝ} (hρ : ρ ≠ 0) (a : Vec n) (A : Set (Vec n)) :
    affMap ρ⁻¹ (-(ρ⁻¹ • a)) '' (affMap ρ a '' A) = A := by
  rw [Set.image_image]
  simp [affMap_affMap_inv hρ]

theorem map_affMap_volume_restrict {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) (A : Set (Vec n)) :
    (volume.restrict A).map (affMap ρ a) =
      ENNReal.ofReal ((ρ ^ n)⁻¹) • volume.restrict (affMap ρ a '' A) := by
  have h : affMap ρ a = (fun x => x + a) ∘ (fun y : Vec n => ρ • y) := rfl
  rw [h, ← Measure.map_map (measurable_add_const a) (measurable_const_smul ρ),
    map_smul_volume_restrict hρ, Measure.map_smul,
    (measurePreserving_addRight_restrict_translateSet a (ρ • A)).map_eq, ← h,
    image_affMap_eq_translateSet]
  exact (measurable_add_const a).aemeasurable

theorem ofReal_inv_pow_ne_zero {ρ : ℝ} (hρ : 0 < ρ) : ENNReal.ofReal ((ρ ^ n)⁻¹) ≠ 0 := by
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity

theorem lintegral_comp_affMap {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) (A : Set (Vec n))
    (G : Vec n → ℝ≥0∞) :
    ∫⁻ y in A, G (affMap ρ a y) = ENNReal.ofReal ((ρ ^ n)⁻¹) * ∫⁻ x in affMap ρ a '' A, G x := by
  rw [← (measurableEmbedding_affMap hρ.ne' a).lintegral_map, map_affMap_volume_restrict hρ,
    lintegral_smul_measure, smul_eq_mul]

/-- Affine change of variables for lower integrals. -/
theorem lintegral_image_affMap {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) (A : Set (Vec n))
    (G : Vec n → ℝ≥0∞) :
    ∫⁻ x in affMap ρ a '' A, G x = ENNReal.ofReal (ρ ^ n) * ∫⁻ y in A, G (affMap ρ a y) := by
  rw [lintegral_comp_affMap hρ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

theorem integral_comp_affMap {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) (A : Set (Vec n))
    (G : Vec n → ℝ) :
    ∫ y in A, G (affMap ρ a y) = (ρ ^ n)⁻¹ * ∫ x in affMap ρ a '' A, G x := by
  rw [← (measurableEmbedding_affMap hρ.ne' a).integral_map, map_affMap_volume_restrict hρ,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem integrableOn_comp_affMap_iff {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) (A : Set (Vec n))
    (G : Vec n → ℝ) :
    IntegrableOn (fun y => G (affMap ρ a y)) A ↔ IntegrableOn G (affMap ρ a '' A) := by
  show Integrable (G ∘ affMap ρ a) _ ↔ _
  rw [IntegrableOn, ← (measurableEmbedding_affMap hρ.ne' a).integrable_map_iff,
    map_affMap_volume_restrict hρ,
    integrable_smul_measure (ofReal_inv_pow_ne_zero hρ) ENNReal.ofReal_ne_top]

end Affine

/-! ## 3. Pull-back of Sobolev pairs along affine maps -/

section Sobolev

variable {n : ℕ} {p : ℝ≥0∞}

/-- Scalar `W^{1,p}(U)` data, as a proposition. -/
def IsW1pTriple (U : Set (Vec n)) (p : ℝ≥0∞) (f : Vec n → ℝ) (g : Vec n → Vec n) : Prop :=
  MemLp f p (volume.restrict U) ∧ (∀ i, MemLp (fun x => g x i) p (volume.restrict U)) ∧
    HasWeakGradientOn U f g

theorem IsW1pTriple.translate {U : Set (Vec n)} {f : Vec n → ℝ} {g : Vec n → Vec n}
    (h : IsW1pTriple U p f g) (z : Vec n) :
    IsW1pTriple (translateSet z U) p (fun x => f (x - z)) (fun x => g (x - z)) :=
  let w : W1pFunction U p := ⟨f, g, h.1, h.2.1, h.2.2⟩
  ⟨(w.translate z).memLp, (w.translate z).gradMemLp, (w.translate z).hasWeakGradient⟩

theorem IsW1pTriple.rescale (hp : 1 ≤ p) {U : Set (Vec n)} {c : ℝ} (hc : 0 < c)
    {f : Vec n → ℝ} {g : Vec n → Vec n} (h : IsW1pTriple (c • U) p f g) :
    IsW1pTriple U p (fun x => c⁻¹ * f (c • x)) (fun x => g (c • x)) :=
  let w : W1pFunction (c • U) p := ⟨f, g, h.1, h.2.1, h.2.2⟩
  ⟨(w.homogenizationRescale hp hc).memLp, (w.homogenizationRescale hp hc).gradMemLp,
    (w.homogenizationRescale hp hc).hasWeakGradient⟩

theorem translateSet_neg_translateSet (a : Vec n) (S : Set (Vec n)) :
    translateSet (-a) (translateSet a S) = S := by
  ext x
  simp [mem_translateSet_iff_sub_mem]

theorem IsW1pTriple.pull (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A : Set (Vec n)}
    {f : Vec n → ℝ} {g : Vec n → Vec n} (h : IsW1pTriple (affMap ρ a '' A) p f g) :
    IsW1pTriple A p (fun y => ρ⁻¹ * f (affMap ρ a y)) (fun y => g (affMap ρ a y)) := by
  rw [image_affMap_eq_translateSet] at h
  have h1 := h.translate (-a)
  rw [translateSet_neg_translateSet] at h1
  have h2 := h1.rescale hp hρ
  simpa only [sub_neg_eq_add, affMap] using h2

variable {m : ℕ}

theorem isSobolevPair_iff {U : Set (Vec n)} {u : Vec n → Vec m} {Du : Vec n → Mat m n} :
    IsSobolevPair U p u Du ↔ ∀ c, IsW1pTriple U p (fun x => u x c) (fun x i => Du x c i) :=
  ⟨fun h c => ⟨h.1 c, h.2.1 c, h.2.2 c⟩,
    fun h => ⟨fun c => (h c).1, fun c => (h c).2.1, fun c => (h c).2.2⟩⟩

theorem IsSobolevPair.pull (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A : Set (Vec n)}
    {u : Vec n → Vec m} {Du : Vec n → Mat m n} (h : IsSobolevPair (affMap ρ a '' A) p u Du) :
    IsSobolevPair A p (fun y => ρ⁻¹ • u (affMap ρ a y)) (fun y => Du (affMap ρ a y)) := by
  rw [isSobolevPair_iff] at h ⊢
  intro c
  exact (h c).pull hp hρ a

variable [hp1 : Fact (1 ≤ p)]

/-- Pull-back `v ↦ ρ⁻¹ v(ρ • y + a)` of a Sobolev pair on `B = ρ • A + a` to `A`; its gradient
is `∇v(ρ • y + a)`. -/
noncomputable def pullPair {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A B : Set (Vec n)}
    (hAB : affMap ρ a '' A = B) (v : SobolevPair m n B p) : SobolevPair m n A p :=
  ⟨(fun y => ρ⁻¹ • v.val.1 (affMap ρ a y), fun y => v.val.2 (affMap ρ a y)),
    IsSobolevPair.pull hp1.out hρ a (by rw [hAB]; exact v.property)⟩

theorem image_inv_eq {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A B : Set (Vec n)}
    (hAB : affMap ρ a '' A = B) : affMap ρ⁻¹ (-(ρ⁻¹ • a)) '' B = A := by
  rw [← hAB]
  exact image_affMap_inv hρ.ne' a A

/-- Push-forward of a Sobolev pair on `A` to `B = ρ • A + a` (pull-back along the inverse map). -/
noncomputable def pushPair {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A B : Set (Vec n)}
    (hAB : affMap ρ a '' A = B) (u : SobolevPair m n A p) : SobolevPair m n B p :=
  pullPair (inv_pos.2 hρ) (-(ρ⁻¹ • a)) (image_inv_eq hρ a hAB) u

theorem pull_push {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A B : Set (Vec n)}
    (hAB : affMap ρ a '' A = B) (u : SobolevPair m n A p) :
    pullPair hρ a hAB (pushPair hρ a hAB u) = u := by
  apply Subtype.ext
  apply Prod.ext <;> funext y
  · show ρ⁻¹ • ((ρ⁻¹)⁻¹ • u.val.1 (affMap ρ⁻¹ (-(ρ⁻¹ • a)) (affMap ρ a y))) = u.val.1 y
    rw [affMap_affMap_inv hρ.ne', inv_inv, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · show u.val.2 (affMap ρ⁻¹ (-(ρ⁻¹ • a)) (affMap ρ a y)) = u.val.2 y
    rw [affMap_affMap_inv hρ.ne']

/-- Energies transform by the Jacobian factor `ρⁿ` under the pull-back. -/
theorem integralFunctional_pullPair {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A B : Set (Vec n)}
    (hAB : affMap ρ a '' A = B) (f : Vec n → Mat m n → ℝ) (v : SobolevPair m n B p) :
    integralFunctional f B v.val.2 = ENNReal.ofReal (ρ ^ n) *
      integralFunctional (fun y ξ => f (affMap ρ a y) ξ) A (pullPair hρ a hAB v).val.2 := by
  subst hAB
  unfold integralFunctional
  exact lintegral_image_affMap hρ a A _

theorem map_affMap_eq_of_image_eq {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A B : Set (Vec n)}
    (hAB : affMap ρ a '' A = B) :
    (volume.restrict A).map (affMap ρ a) = ENNReal.ofReal ((ρ ^ n)⁻¹) • volume.restrict B := by
  rw [map_affMap_volume_restrict hρ, hAB]

/-- The pull-back acting on the `L^p` data, as a continuous linear map. -/
noncomputable def pullLpCLM (hp : p ≠ ⊤) {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A B : Set (Vec n)}
    (hAB : affMap ρ a '' A = B) : SobolevLpData m n B p →L[ℝ] SobolevLpData m n A p :=
  let T : Lp ℝ p (volume.restrict B) →L[ℝ] Lp ℝ p (volume.restrict A) :=
    compLpCLM hp (measurable_affMap ρ a).aemeasurable (ofReal_inv_pow_ne_zero hρ)
      ENNReal.ofReal_ne_top (map_affMap_eq_of_image_eq hρ a hAB)
  (ContinuousLinearMap.pi fun c => ρ⁻¹ •
      (T ∘L (ContinuousLinearMap.proj c ∘L ContinuousLinearMap.fst ℝ _ _))).prod
    (ContinuousLinearMap.pi fun c => ContinuousLinearMap.pi fun i =>
      T ∘L (ContinuousLinearMap.proj i ∘L (ContinuousLinearMap.proj c ∘L
        ContinuousLinearMap.snd ℝ _ _)))

theorem pullLpCLM_lpData (hp : p ≠ ⊤) {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n) {A B : Set (Vec n)}
    (hAB : affMap ρ a '' A = B) (v : SobolevPair m n B p) :
    pullLpCLM hp hρ a hAB v.lpData = (pullPair hρ a hAB v).lpData := by
  apply Prod.ext
  · funext c
    show ρ⁻¹ • compLpCLM hp (measurable_affMap ρ a).aemeasurable (ofReal_inv_pow_ne_zero hρ)
      ENNReal.ofReal_ne_top (map_affMap_eq_of_image_eq hρ a hAB) ((v.property.1 c).toLp (fun x => v.val.1 x c)) = _
    rw [compLpCLM_toLp, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ ((pullPair hρ a hAB v).property.1 c)
      (Eventually.of_forall fun y => rfl)
  · funext c i
    show compLpCLM hp (measurable_affMap ρ a).aemeasurable (ofReal_inv_pow_ne_zero hρ)
      ENNReal.ofReal_ne_top (map_affMap_eq_of_image_eq hρ a hAB) ((v.property.2.1 c i).toLp (fun x => v.val.2 x c i)) = _
    rw [compLpCLM_toLp]
    exact MemLp.toLp_congr _ ((pullPair hρ a hAB v).property.2.1 c i)
      (Eventually.of_forall fun y => rfl)

/-- The pull-back preserves weak convergence in `W^{1,p}`. -/
theorem SobolevWeaklyConverges.pull (hp : p ≠ ⊤) {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n)
    {A B : Set (Vec n)} (hAB : affMap ρ a '' A = B) {w : ℕ → SobolevPair m n B p}
    {v : SobolevPair m n B p} (h : SobolevWeaklyConverges w v) :
    SobolevWeaklyConverges (fun k => pullPair hρ a hAB (w k)) (pullPair hρ a hAB v) := by
  have key : ∀ z : SobolevPair m n B p,
      toWeakSpace ℝ (SobolevLpData m n A p) (pullPair hρ a hAB z).lpData =
        WeakSpace.map (pullLpCLM hp hρ a hAB) (toWeakSpace ℝ _ z.lpData) := fun z => by
    rw [← pullLpCLM_lpData hp hρ a hAB z]
    rfl
  unfold SobolevWeaklyConverges at h ⊢
  simp only [key]
  exact ((WeakSpace.map _).continuous.tendsto _).comp h

/-- `Γ`-convergence on `B = ρ • A + a` pulls back to `Γ`-convergence on `A` of the densities
composed with the affine map. -/
theorem GammaConvergesOn.pull (hp : p ≠ ⊤) {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n)
    {A B : Set (Vec n)} (hAB : affMap ρ a '' A = B) {fSeq : ℕ → Vec n → Mat m n → ℝ}
    {f : Vec n → Mat m n → ℝ} (h : GammaConvergesOn p B fSeq f) :
    GammaConvergesOn p A (fun k y ξ => fSeq k (affMap ρ a y) ξ)
      (fun y ξ => f (affMap ρ a y) ξ) := by
  have hc0 : ENNReal.ofReal (ρ ^ n) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hct : ENNReal.ofReal (ρ ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hE : ∀ (g : Vec n → Mat m n → ℝ) (u : SobolevPair m n A p),
      integralFunctional g B (pushPair hρ a hAB u).val.2 = ENNReal.ofReal (ρ ^ n) *
        integralFunctional (fun y ξ => g (affMap ρ a y) ξ) A u.val.2 := by
    intro g u
    rw [integralFunctional_pullPair hρ a hAB g, pull_push]
  refine ⟨fun u w σ hσ hw => ?_, fun u => ?_⟩
  · have hw' : SobolevWeaklyConverges (fun k => pushPair hρ a hAB (w k))
        (pushPair hρ a hAB u) :=
      SobolevWeaklyConverges.pull hp (inv_pos.2 hρ) _ (image_inv_eq hρ a hAB) hw
    have := h.1 _ _ σ hσ hw'
    simp only [hE] at this
    rw [ENNReal.liminf_const_mul_of_ne_zero_of_ne_top hc0 hct] at this
    exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 this
  · obtain ⟨v, hv, hle⟩ := h.2 (pushPair hρ a hAB u)
    refine ⟨fun k => pullPair hρ a hAB (v k), ?_, ?_⟩
    · have := SobolevWeaklyConverges.pull hp hρ a hAB hv
      rwa [pull_push] at this
    · rw [hE] at hle
      simp only [integralFunctional_pullPair hρ a hAB] at hle
      rw [ENNReal.limsup_const_mul_of_ne_top hct] at hle
      exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 hle

end Sobolev

/-! ## 4. Weak-star convergence of the phases -/

/-- Weak-star convergence of the phases to a constant fraction vector pulls back along an
affine map `φ` with `φ(Ω') ⊆ Ω`. -/
theorem PhaseWeakStarConverges.pull {n N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a : Vec n)
    {Ω Ω' : Set (Vec n)} (hsub : affMap ρ a '' Ω' ⊆ Ω) (hΩ' : MeasurableSet Ω')
    {χ : ℕ → Vec n → Fin N} (hχ : ∀ k, Measurable (χ k)) {θ : Fin N → ℝ}
    (h : PhaseWeakStarConverges Ω χ (fun _ => θ)) :
    PhaseWeakStarConverges Ω' (fun k y => χ k (affMap ρ a y)) (fun _ => θ) := by
  intro i ψ hψ
  set B := affMap ρ a '' Ω' with hBdef
  have hB : MeasurableSet B := (measurableEmbedding_affMap hρ.ne' a).measurableSet_image.2 hΩ'
  set ψt : Vec n → ℝ := fun x => ψ (ρ⁻¹ • (x - a)) with hψtdef
  have hψt : ∀ y, ψt (affMap ρ a y) = ψ y := fun y => by
    simp [ψt, affMap, smul_smul, hρ.ne']
  have hψtB : IntegrableOn ψt B := by
    rw [hBdef, ← integrableOn_comp_affMap_iff hρ]
    simpa only [hψt] using hψ
  have hint : IntegrableOn (B.indicator ψt) Ω := (hψtB.integrable_indicator hB).integrableOn
  have hmeas : ∀ k, MeasurableSet (χ k ⁻¹' {i}) := fun k =>
    hχ k (measurableSet_singleton i)
  have hmeas' : ∀ k, MeasurableSet ((fun y => χ k (affMap ρ a y)) ⁻¹' {i}) := fun k =>
    ((hχ k).comp (measurable_affMap ρ a)) (measurableSet_singleton i)
  have hkey : ∀ k, ∫ y in Ω' ∩ (fun y => χ k (affMap ρ a y)) ⁻¹' {i}, ψ y =
      (ρ ^ n)⁻¹ * ∫ x in Ω ∩ χ k ⁻¹' {i}, B.indicator ψt x := by
    intro k
    rw [← setIntegral_indicator (hmeas' k)]
    have hpt : ∀ y, ((fun y => χ k (affMap ρ a y)) ⁻¹' {i}).indicator ψ y =
        (χ k ⁻¹' {i}).indicator ψt (affMap ρ a y) := by
      intro y
      by_cases hy : χ k (affMap ρ a y) = i
      · rw [Set.indicator_of_mem (by exact hy), Set.indicator_of_mem (by exact hy), hψt]
      · rw [Set.indicator_of_notMem (by exact hy), Set.indicator_of_notMem (by exact hy)]
    have hset : Ω ∩ χ k ⁻¹' {i} ∩ B = B ∩ χ k ⁻¹' {i} := by
      ext x
      simp only [mem_inter_iff]
      constructor
      · rintro ⟨⟨_, hxi⟩, hxB⟩; exact ⟨hxB, hxi⟩
      · rintro ⟨hxB, hxi⟩; exact ⟨⟨hsub hxB, hxi⟩, hxB⟩
    simp only [hpt]
    rw [integral_comp_affMap hρ a Ω' (fun x => (χ k ⁻¹' {i}).indicator ψt x),
      setIntegral_indicator (hmeas k), setIntegral_indicator hB, hset]
  simp only [hkey]
  have hlim := (h i (B.indicator ψt) hint).const_mul ((ρ ^ n)⁻¹)
  convert hlim using 2
  rw [integral_const_mul, integral_const_mul, setIntegral_indicator hB,
    Set.inter_eq_right.2 hsub]
  have : ∫ y in Ω', ψ y = (ρ ^ n)⁻¹ * ∫ x in B, ψt x := by
    rw [← integral_comp_affMap hρ a Ω' ψt]
    simp only [hψt]
  rw [this]
  ring

/-! ## 5. Domain independence -/

/-- For `Ω` open nonempty and `Ω'` bounded, some affine map `y ↦ ρ • y + a` with `ρ > 0` maps
`Ω'` into `Ω`. -/
theorem exists_affMap_image_subset {n : ℕ} {Ω Ω' : Set (Vec n)} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω') :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ a : Vec n, affMap ρ a '' Ω' ⊆ Ω := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine ⟨r / (|R| + 1), by positivity, x₀, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  apply hball
  have hy' : ‖y‖ ≤ R := by simpa using hR hy
  rw [Metric.mem_ball, affMap, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  calc r / (|R| + 1) * ‖y‖ ≤ r / (|R| + 1) * |R| := by
        gcongr; exact hy'.trans (le_abs_self R)
    _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg R]

/-- The inclusion `𝒢_θ(Ω) ⊆ 𝒢_θ(Ω')` for `Ω` open nonempty and `Ω'` open bounded. -/
theorem localizedGClass_subset {m n N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p < ⊤)
    (α₁ α₂ α₃ : ℝ) (W : Fin N → Mat m n → ℝ) (θ : Fin N → ℝ) {Ω Ω' : Set (Vec n)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hΩ'o : IsOpen Ω') (hb' : Bornology.IsBounded Ω') :
    LocalizedGClass p α₁ α₂ α₃ W Ω θ ⊆ LocalizedGClass p α₁ α₂ α₃ W Ω' θ := by
  obtain ⟨ρ, hρ, a, hsub⟩ := exists_affMap_image_subset hΩ hne hb'
  rintro Wstar ⟨hgrowth, χ, hχm, hweak, hΓ⟩
  refine ⟨hgrowth, fun k y => χ k (affMap ρ a y),
    fun k => (hχm k).comp (measurable_affMap ρ a),
    hweak.pull hρ a hsub hΩ'o.measurableSet hχm, fun A hA hAΩ' => ?_⟩
  have hBopen : IsOpen (affMap ρ a '' A) := by
    rw [← coe_affHomeomorph ρ hρ.ne' a]
    exact (affHomeomorph ρ hρ.ne' a).isOpenMap A hA
  have hBsub : affMap ρ a '' A ⊆ Ω := (Set.image_mono hAΩ').trans hsub
  exact (hΓ _ hBopen hBsub).pull hp_top.ne hρ a rfl

/-- **Domain independence of `𝒢_θ(Ω)`** (Section 6): the class of localized effective
densities is the same for all nonempty bounded open sets. -/
theorem localizedGClass_domain_independence : LocalizedGClassDomainIndependence := by
  intro m n N p _ _ hp_top α₁ α₂ α₃ W θ Ω Ω' hΩ hΩb hΩne hΩ' hΩ'b hΩ'ne
  exact Set.Subset.antisymm
    (localizedGClass_subset hp_top α₁ α₂ α₃ W θ hΩ hΩne hΩ' hΩ'b)
    (localizedGClass_subset hp_top α₁ α₂ α₃ W θ hΩ' hΩ'ne hΩ hΩb)

end GClosure.Registry
