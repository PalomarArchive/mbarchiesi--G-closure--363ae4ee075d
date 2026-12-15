module

public import GClosure.LocalClosure.DomainIndependence

@[expose] public section

/-!
# Affine normalization of a weakly convergent sequence

Restriction and affine pullback preserve weak Sobolev convergence. Adding the affine map
and subtracting the pulled-back limit then gives the prescribed affine weak limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace GClosure.Registry

open GClosure.Foundations
open GClosure.Homogenization (W1pFunction)
open GClosure.Homogenization.Variational hiding Mat Vec

private def restrictPair {m n : ℕ} {p : ℝ≥0∞} {U V : Set (Vec n)}
    (hV : IsOpen V) (hs : V ⊆ U) (q : SobolevPair m n U p) : SobolevPair m n V p :=
  SobolevPair.ofSobolevMap fun a => (q.toSobolevMap a).restrict hV hs

private noncomputable def lpRestrictionOfEq {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {V : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : μ.restrict V = ν) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p ν :=
  h ▸ LpToLpRestrictCLM X ℝ ℝ μ p V

private theorem lpRestrictionOfEq_toLp {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {V : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : μ.restrict V = ν) {f : X → ℝ}
    (hf : MemLp f p μ) (hf' : MemLp f p ν) :
    lpRestrictionOfEq h (hf.toLp f) = hf'.toLp f := by
  subst ν
  exact MemLp.toLp_congr ((Lp.memLp (hf.toLp f)).restrict V) hf'
    (ae_restrict_of_ae hf.coeFn_toLp)

private theorem tendsto_lpRestrictionOfEq {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {V : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : μ.restrict V = ν)
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ k, MemLp (f k) p μ) (hg : MemLp g p μ)
    (hf' : ∀ k, MemLp (f k) p ν) (hg' : MemLp g p ν)
    (hw : Tendsto (fun k => toWeakSpace ℝ _ ((hf k).toLp (f k))) atTop
      (𝓝 (toWeakSpace ℝ _ (hg.toLp g)))) :
    Tendsto (fun k => toWeakSpace ℝ _ ((hf' k).toLp (f k))) atTop
      (𝓝 (toWeakSpace ℝ _ (hg'.toLp g))) := by
  let T := WeakSpace.map (lpRestrictionOfEq (p := p) h)
  have hT {b : X → ℝ} (hb : MemLp b p μ) (hb' : MemLp b p ν) :
      T (toWeakSpace ℝ _ (hb.toLp b)) = toWeakSpace ℝ _ (hb'.toLp b) := by
    rw [← lpRestrictionOfEq_toLp h hb hb']
    rfl
  rw [← hT hg hg']
  exact ((T.continuous.tendsto _).comp hw).congr (fun k => hT (hf k) (hf' k))

private theorem weaklyConverges_restrictPair {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U V : Set (Vec n)} (hV : IsOpen V) (hs : V ⊆ U)
    {v : ℕ → SobolevPair m n U p} {u : SobolevPair m n U p}
    (hv : SobolevWeaklyConverges v u) :
    SobolevWeaklyConverges (fun k => restrictPair hV hs (v k)) (restrictPair hV hs u) := by
  have hμ : (volume.restrict U).restrict V = (volume : Measure (Vec n)).restrict V :=
    Measure.restrict_restrict_of_subset hs
  have hvMap : WeaklyConverges (fun k => (v k).toSobolevMap) u.toSobolevMap := hv
  change WeaklyConverges (fun k => (restrictPair hV hs (v k)).toSobolevMap)
    (restrictPair hV hs u).toSobolevMap
  refine weaklyConverges_of_forall_component (fun a => ?_) (fun a i => ?_)
  · exact tendsto_lpRestrictionOfEq hμ (fun k => (v k).property.1 a) (u.property.1 a)
      (fun k => (restrictPair hV hs (v k)).property.1 a) ((restrictPair hV hs u).property.1 a)
      (hvMap.tendsto_value a)
  · exact tendsto_lpRestrictionOfEq hμ (fun k => (v k).property.2.1 a i) (u.property.2.1 a i)
      (fun k => (restrictPair hV hs (v k)).property.2.1 a i) ((restrictPair hV hs u).property.2.1 a i)
      (hvMap.tendsto_grad a i)

private theorem lpData_sub {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Set (Vec n)} (u v : SobolevMap m n U p) :
    SobolevMap.lpData (fun a => (u a).sub Fact.out (v a)) = u.lpData - v.lpData := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => funext fun i => ?_)
  · change ((u a).sub Fact.out (v a)).memLp.toLp _ =
      (u a).memLp.toLp _ - (v a).memLp.toLp _
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => W1pFunction.sub_toFun _ _ _ x)
  · change (((u a).sub Fact.out (v a)).gradMemLp i).toLp _ =
      ((u a).gradMemLp i).toLp _ - ((v a).gradMemLp i).toLp _
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => W1pFunction.sub_grad _ _ _ x i)

/-- Restrict and rescale a weakly convergent sequence to the unit cube, and shift its weak
limit to the affine map of slope `ξ`. -/
theorem exists_weak_affine_shift {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {U : Set (Vec n)} {v : ℕ → SobolevPair m n U p} {u : SobolevPair m n U p}
    (hv : SobolevWeaklyConverges v u) {r : ℝ} (hr : 0 < r) (x : Vec n)
    (hs : affMap r x '' supercellOpen n 1 ⊆ U) (ξ : Mat m n) :
    ∃ w : ℕ → SobolevPair m n (supercellOpen n 1) p,
      SobolevWeaklyConverges w (SobolevPair.ofSobolevMap
        (GClosure.Homogenization.Variational.affineSobolevMap p ξ)) ∧
      ∀ k y, (w k).val.2 y = (v k).val.2 (affMap r x y) + (ξ - u.val.2 (affMap r x y)) := by
  have hOpen : IsOpen (affMap r x '' supercellOpen n 1) := by
    rw [← coe_affHomeomorph r hr.ne' x]
    exact (affHomeomorph r hr.ne' x).isOpenMap _ (isOpen_supercellOpen n 1)
  let pulled (q : SobolevPair m n U p) : SobolevPair m n (supercellOpen n 1) p :=
    pullPair hr x rfl (restrictPair hOpen hs q)
  have hpull : SobolevWeaklyConverges (fun k => pulled (v k)) (pulled u) :=
    (weaklyConverges_restrictPair hOpen hs hv).pull hpt hr x rfl
  let affine := affineSobolevMap p ξ
  let offset : SobolevMap m n (supercellOpen n 1) p :=
    fun a => (affine a).sub Fact.out ((pulled u).toSobolevMap a)
  let w (k : ℕ) : SobolevMap m n (supercellOpen n 1) p :=
    fun a => ((pulled (v k)).toSobolevMap a).add Fact.out (offset a)
  refine ⟨fun k => SobolevPair.ofSobolevMap (w k), ?_, fun k y => ?_⟩
  · have hOffset : offset.lpData = affine.lpData - (pulled u).lpData :=
      lpData_sub affine (pulled u).toSobolevMap
    have hData (k : ℕ) : (w k).lpData = (pulled (v k)).lpData + offset.lpData := rfl
    have hLimit : toWeakSpace ℝ _ (pulled u).lpData + toWeakSpace ℝ _ offset.lpData =
        toWeakSpace ℝ _ affine.lpData := by
      rw [← map_add, hOffset]
      congr 1
      abel
    unfold SobolevWeaklyConverges at hpull
    change Tendsto (fun k => toWeakSpace ℝ _ (w k).lpData) atTop
      (𝓝 (toWeakSpace ℝ _ affine.lpData))
    simp only [hData, map_add]
    rw [← hLimit]
    exact hpull.add tendsto_const_nhds
  · ext a i
    change (w k a).grad y i = (v k).val.2 (affMap r x y) a i +
      (ξ a i - u.val.2 (affMap r x y) a i)
    simp only [w, offset, affine, W1pFunction.add_grad, Pi.add_apply, W1pFunction.sub_grad,
      affineSobolevMap_grad]
    rfl

end GClosure.Registry
