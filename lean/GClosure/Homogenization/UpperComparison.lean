module

public import GClosure.Homogenization.LowerComparison
public import GClosure.Homogenization.InteriorStrongConvergence
public import GClosure.Homogenization.UpperBoundAndMain

@[expose] public section

/-!
# The upper comparison estimate (Lemma 5.2 and Proposition 5.3, upper half)

This file proves `UpperComparison p fSeq f ξ` from Γ-convergence, the common growth bounds of
the densities `fSeq k`, and upper growth of the limit density `f`
(`upperComparison_of_gammaConverges`). This is the upper bound of Proposition 5.3
(`prop:fixed`) of `G_closure.tex`.

The proof follows the paper:
1. **Lemma 5.2** (`exists_boundary_modified_recovery`): a recovery sequence `v k ⇀ u` on the unit
   cube is modified, by gluing with a concentric shell cutoff, into maps `w k` which coincide
   with `u` (value and gradient) near the boundary of the cube and whose energies are eventually
   at most `F(u) + σ`. The shell is chosen by pigeonhole among `N` disjoint shells; the cutoff
   error is controlled by interior strong `Lᵖ` convergence;
2. a nearly optimal corrector `Φ` for `c_L(f, ξ)` is cut into its `Lⁿ` unit tiles, each tile is
   modified by Lemma 5.2, and the tiles are reassembled into a periodic corrector
   (`exists_periodicCorrector_of_tile_maps`).
-/

open MeasureTheory Set Filter Topology GClosure.Foundations GClosure.Homogenization
open scoped ENNReal NNReal

noncomputable section

namespace GClosure.Homogenization.Variational

/-! ## 1. Elementary helpers -/

lemma innerClosedCube_anti {n : ℕ} {a b : ℝ} (hab : a ≤ b) :
    innerClosedCube n b ⊆ innerClosedCube n a := by
  intro x hx
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h := hx.1 i; dsimp only at h ⊢; linarith
  · have h := hx.2 i; dsimp only at h ⊢; linarith

lemma one_le_toReal_of_fact {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) : 1 ≤ p.toReal := by
  have h := ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  simpa using h

lemma exists_pos_mul_le_ofReal {Λ : ℝ≥0∞} (hΛ : Λ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ≥0∞, 0 < η ∧ Λ * η ≤ ENNReal.ofReal ε := by
  have h0 : 0 ≤ Λ.toReal := ENNReal.toReal_nonneg
  refine ⟨ENNReal.ofReal (ε / (Λ.toReal + 1)), ENNReal.ofReal_pos.2 (by positivity), ?_⟩
  calc Λ * ENNReal.ofReal (ε / (Λ.toReal + 1))
      = ENNReal.ofReal Λ.toReal * ENNReal.ofReal (ε / (Λ.toReal + 1)) := by
        rw [ENNReal.ofReal_toReal hΛ]
    _ = ENNReal.ofReal (Λ.toReal * (ε / (Λ.toReal + 1))) := (ENNReal.ofReal_mul h0).symm
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

lemma add_three_rpow_le (a b c : ℝ≥0∞) {P : ℝ} (hP : 1 ≤ P) :
    (a + b + c) ^ P ≤ 3 ^ (P - 1) * (a ^ P + b ^ P + c ^ P) := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := (Finset.univ : Finset (Fin 3)))
    (f := ![a, b, c]) hP
  simpa [Fin.sum_univ_three, add_assoc] using h

/-- `∫⁻ ‖g‖ₑ^p = ofReal (∫ |g|^p)` for `g ∈ Lᵖ`. -/
lemma lintegral_enorm_rpow_eq_ofReal_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) {g : α → ℝ} (hg : MemLp g p μ) :
    ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ = ENNReal.ofReal (∫ x, |g x| ^ p.toReal ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
      ENNReal.toReal_nonneg]
  · simpa [Real.norm_eq_abs] using hg.integrable_norm_rpow hp0 hp_top
  · exact ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _

/-! ## 2. Pointwise growth estimates -/

/-- The constant `m^(P-1) n^(P-1) 3^(P-1)` of the pointwise gluing estimate. -/
def growthConst (m n : ℕ) (P : ℝ) : ℝ≥0∞ :=
  (m : ℝ≥0∞) ^ (P - 1) * (n : ℝ≥0∞) ^ (P - 1) * 3 ^ (P - 1)

lemma growthConst_ne_top (m n : ℕ) {P : ℝ} (hP : 1 ≤ P) : growthConst m n P ≠ ⊤ := by
  have h : 0 ≤ P - 1 := by linarith
  unfold growthConst
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
  · exact ENNReal.rpow_ne_top_of_nonneg h (ENNReal.natCast_ne_top m)
  · exact ENNReal.rpow_ne_top_of_nonneg h (ENNReal.natCast_ne_top n)
  · exact ENNReal.rpow_ne_top_of_nonneg h (by norm_num)

lemma ofReal_frobeniusNorm_rpow_le {m n : ℕ} (G : Mat m n) {P : ℝ} (hP : 1 ≤ P) :
    ENNReal.ofReal (frobeniusNorm G) ^ P ≤
      (m : ℝ≥0∞) ^ (P - 1) * (n : ℝ≥0∞) ^ (P - 1) * ∑ a, ∑ i, ‖G a i‖ₑ ^ P := by
  have h1 : ENNReal.ofReal (frobeniusNorm G) ≤ ∑ a, ∑ i, ‖G a i‖ₑ := by
    refine (ENNReal.ofReal_le_ofReal (frobeniusNorm_le_sum_abs G)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun a => ∑ i, |G a i|)
      (fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun i => |G a i|)
      (fun i _ => abs_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => (Real.enorm_eq_ofReal_abs _).symm
  calc ENNReal.ofReal (frobeniusNorm G) ^ P ≤ (∑ a, ∑ i, ‖G a i‖ₑ) ^ P :=
        ENNReal.rpow_le_rpow h1 (by linarith)
    _ ≤ (m : ℝ≥0∞) ^ (P - 1) * ∑ a, (∑ i, ‖G a i‖ₑ) ^ P := by
        simpa using ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
          (f := fun a => ∑ i, ‖G a i‖ₑ) hP
    _ ≤ (m : ℝ≥0∞) ^ (P - 1) * ∑ a, (n : ℝ≥0∞) ^ (P - 1) * ∑ i, ‖G a i‖ₑ ^ P := by
        gcongr with a
        simpa using ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
          (f := fun i => ‖G a i‖ₑ) hP
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

lemma ofReal_density_le {m n : ℕ} {f : PeriodicDensity m n} {x : Vec n} {α : ℝ} (hα : 0 ≤ α)
    {P : ℝ} (hP : 1 ≤ P) (hx : ∀ A, f.toFun x A ≤ α * (1 + frobeniusNorm A ^ P))
    (G : Mat m n) :
    ENNReal.ofReal (f.toFun x G) ≤ ENNReal.ofReal α *
      (1 + (m : ℝ≥0∞) ^ (P - 1) * (n : ℝ≥0∞) ^ (P - 1) * ∑ a, ∑ i, ‖G a i‖ₑ ^ P) := by
  refine (ENNReal.ofReal_le_ofReal (hx G)).trans ?_
  rw [ENNReal.ofReal_mul hα, ENNReal.ofReal_add zero_le_one
    (Real.rpow_nonneg (frobeniusNorm_nonneg _) _), ENNReal.ofReal_one,
    ← ENNReal.ofReal_rpow_of_nonneg (frobeniusNorm_nonneg _) (by linarith)]
  gcongr
  exact ofReal_frobeniusNorm_rpow_le G hP

/-! ## 3. Shell geometry -/

lemma shellRadius_sub_ge {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N) (s : Fin N) :
    ρ / 2 ≤ shellRadius ρ N s - ρ / (4 * N) := by
  unfold shellRadius
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : (0 : ℝ) ≤ ((s : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : (((s : ℕ) : ℝ) + 1) / (2 * N) * ρ = ρ / (4 * N) * (2 * (((s : ℕ) : ℝ) + 1)) := by
    field_simp; ring
  have h4 : 0 < ρ / (4 * N) := by positivity
  rw [e]
  nlinarith

lemma shellRadius_le {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (s : Fin N) : shellRadius ρ N s ≤ ρ := by
  unfold shellRadius
  have hN0 : (0 : ℝ) < N := by
    have := s.isLt
    exact_mod_cast (show 0 < N by omega)
  have hsN : ((s : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast s.isLt
  have e : (((s : ℕ) : ℝ) + 1) / (2 * N) * ρ = ρ / 2 * ((((s : ℕ) : ℝ) + 1) / N) := by
    field_simp
  have h1 : (((s : ℕ) : ℝ) + 1) / N ≤ 1 := (div_le_one hN0).2 hsN
  rw [e]
  nlinarith

lemma shellRadius_le_sub_of_lt {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N) {s s' : Fin N}
    (h : s < s') : shellRadius ρ N s ≤ shellRadius ρ N s' - ρ / (4 * N) := by
  unfold shellRadius
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hss : ((s : ℕ) : ℝ) + 1 ≤ ((s' : ℕ) : ℝ) := by
    have : (s : ℕ) + 1 ≤ (s' : ℕ) := h
    exact_mod_cast this
  have e : (((s' : ℕ) : ℝ) + 1) / (2 * N) * ρ - (((s : ℕ) : ℝ) + 1) / (2 * N) * ρ =
      ρ / (4 * N) * (2 * (((s' : ℕ) : ℝ) - ((s : ℕ) : ℝ))) := by
    field_simp; ring
  have h4 : 0 < ρ / (4 * N) := by positivity
  nlinarith

/-- The `s`-th transition shell `Q_{ρ_s - ρ/(4N)} \ Q_{ρ_s}` (inside the unit cube). -/
def shellSet (n : ℕ) (ρ : ℝ) (N : ℕ) (s : Fin N) : Set (Vec n) :=
  (cube n 1 ∩ innerClosedCube n (shellRadius ρ N s - ρ / (4 * N))) \
    innerClosedCube n (shellRadius ρ N s)

lemma measurableSet_shellSet (n : ℕ) (ρ : ℝ) (N : ℕ) (s : Fin N) :
    MeasurableSet (shellSet n ρ N s) :=
  ((measurableSet_supercellOpen n 1).inter measurableSet_Icc).diff measurableSet_Icc

lemma shellSet_subset_cube (n : ℕ) (ρ : ℝ) (N : ℕ) (s : Fin N) :
    shellSet n ρ N s ⊆ cube n 1 := fun _ hx => hx.1.1

lemma shellSet_subset_collar {n : ℕ} {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (s : Fin N) :
    shellSet n ρ N s ⊆ cube n 1 \ innerClosedCube n ρ :=
  fun _ hx => ⟨hx.1.1, fun h => hx.2 (innerClosedCube_anti (shellRadius_le hρ s) h)⟩

lemma shellSet_subset_half {n : ℕ} {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N) (s : Fin N) :
    shellSet n ρ N s ⊆ innerClosedCube n (ρ / 2) :=
  fun _ hx => innerClosedCube_anti (shellRadius_sub_ge hρ hN s) hx.1.2

lemma pairwise_disjoint_shellSet (n : ℕ) {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N) :
    Pairwise (Function.onFun Disjoint (shellSet n ρ N)) := by
  have key : ∀ s s' : Fin N, s < s' → Disjoint (shellSet n ρ N s) (shellSet n ρ N s') := by
    intro s s' h
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx.2 (innerClosedCube_anti (shellRadius_le_sub_of_lt hρ hN h) hx'.1.2)
  intro s s' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key s s' h
  · exact (key s' s h).symm

lemma tsupport_shellCutoff_subset (n : ℕ) {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N)
    (s : Fin N) :
    tsupport (shellCutoff n ρ N s) ⊆ innerClosedCube n (shellRadius ρ N s - ρ / (4 * N)) :=
  closure_minimal (fun _ hx => Classical.byContradiction fun hnot =>
    hx (shellCutoff_eq_zero_outside_outer n hρ hN s hnot)) isClosed_Icc

/-! ## 4. The shell-glued maps -/

/-- Gluing `u` (outside) and `v` (inside) with the `s`-th shell cutoff, componentwise. -/
def shellGlueMap {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N)
    (s : Fin N) (u v : SobolevMap m n (cube n 1) p) : SobolevMap m n (cube n 1) p :=
  fun a => W1pFunction.glueWithCutoff Fact.out (u a) (v a) (shellCutoff_contDiff n ρ N s)
    (shellCutoff_hasCompactSupport n hρ hN s)

lemma shellGlueMap_eq_outer {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ)
    (hN : 1 ≤ N) (s : Fin N) (u v : SobolevMap m n (cube n 1) p) (a : Fin m) {x : Vec n}
    (hx : x ∉ innerClosedCube n (shellRadius ρ N s - ρ / (4 * N))) :
    (shellGlueMap hρ hN s u v a).toFun x = (u a).toFun x ∧
      ∀ i, (shellGlueMap hρ hN s u v a).grad x i = (u a).grad x i :=
  W1pFunction.glueWithCutoff_eq_outer_of_notMem_tsupport Fact.out (u a) (v a) _ _
    (fun h => hx (tsupport_shellCutoff_subset n hρ hN s h))

lemma shellGlueMap_grad_inner {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ)
    (hN : 1 ≤ N) (s : Fin N) (u v : SobolevMap m n (cube n 1) p) {x : Vec n}
    (hx : x ∈ innerClosedCube n (shellRadius ρ N s)) :
    (shellGlueMap hρ hN s u v).gradient x = v.gradient x := by
  have h1 := shellCutoff_eq_one_on_inner n hρ hN s hx
  have h2 : fderiv ℝ (shellCutoff n ρ N s) x = 0 := by
    apply IsLocalMax.fderiv_eq_zero
    refine Filter.Eventually.of_forall fun y => ?_
    rw [h1]
    exact (shellCutoff_mem_Icc n ρ N s y).2
  ext a i
  show (shellGlueMap hρ hN s u v a).grad x i = (v a).grad x i
  rw [shellGlueMap, W1pFunction.glueWithCutoff_grad, h1, h2]
  simp

lemma enorm_shellGlueMap_grad_le {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hN : 1 ≤ N) (s : Fin N) (u v : SobolevMap m n (cube n 1) p) (x : Vec n)
    (a : Fin m) (i : Fin n) :
    ‖(shellGlueMap hρ hN s u v a).grad x i‖ₑ ≤ ‖(v a).grad x i‖ₑ + ‖(u a).grad x i‖ₑ +
      ENNReal.ofReal (64 * N / ρ) * ‖(v a).toFun x - (u a).toFun x‖ₑ := by
  have h3 : |(shellGlueMap hρ hN s u v a).grad x i - (shellCutoff n ρ N s x * (v a).grad x i +
      (1 - shellCutoff n ρ N s x) * (u a).grad x i)| ≤
      (64 * (N : ℝ) / ρ) * |(v a).toFun x - (u a).toFun x| :=
    (shell_gluing_properties Fact.out hρ hN s (u a) (v a)).2.2 x i
  have hθ := shellCutoff_mem_Icc n ρ N s x
  have hK : 0 ≤ 64 * (N : ℝ) / ρ := by positivity
  have hreal : |(shellGlueMap hρ hN s u v a).grad x i| ≤ |(v a).grad x i| + |(u a).grad x i| +
      64 * N / ρ * |(v a).toFun x - (u a).toFun x| := by
    have e1 : |shellCutoff n ρ N s x * (v a).grad x i| ≤ |(v a).grad x i| := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
    have e2 : |(1 - shellCutoff n ρ N s x) * (u a).grad x i| ≤ |(u a).grad x i| := by
      rw [abs_mul, abs_of_nonneg (by linarith [hθ.2])]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hθ.1])
    have e3 := abs_sub_abs_le_abs_sub ((shellGlueMap hρ hN s u v a).grad x i)
      (shellCutoff n ρ N s x * (v a).grad x i + (1 - shellCutoff n ρ N s x) * (u a).grad x i)
    have e4 := abs_add_le (shellCutoff n ρ N s x * (v a).grad x i)
      ((1 - shellCutoff n ρ N s x) * (u a).grad x i)
    linarith
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
    Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ## 5. Energy densities -/

/-- `∑_{a,i} |∂_i v_a|^P` as an extended density. -/
def gradEPow {m n : ℕ} {p : ℝ≥0∞} (P : ℝ) (v : SobolevMap m n (cube n 1) p) (x : Vec n) :
    ℝ≥0∞ :=
  ∑ a, ∑ i, ‖(v a).grad x i‖ₑ ^ P

/-- `∑_{a,i} |v_a - u_a|^P` as an extended density. -/
def diffEPow {m n : ℕ} {p : ℝ≥0∞} (P : ℝ) (v u : SobolevMap m n (cube n 1) p) (x : Vec n) :
    ℝ≥0∞ :=
  ∑ a, ∑ _i : Fin n, ‖(v a).toFun x - (u a).toFun x‖ₑ ^ P

lemma aemeasurable_gradEPow {m n : ℕ} {p : ℝ≥0∞} (P : ℝ) (v : SobolevMap m n (cube n 1) p) :
    AEMeasurable (gradEPow P v) (volume.restrict (cube n 1)) := by
  unfold gradEPow
  refine Finset.aemeasurable_fun_sum _ fun a _ => Finset.aemeasurable_fun_sum _ fun i _ => ?_
  exact ((v a).gradMemLp i).aestronglyMeasurable.aemeasurable.enorm.pow_const P

lemma lintegral_gradEPow_eq {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (v : SobolevMap m n (cube n 1) p) :
    ∫⁻ x in cube n 1, gradEPow p.toReal v x =
      ∑ a, ∑ i, ENNReal.ofReal (∫ x in cube n 1, |(v a).grad x i| ^ p.toReal) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  unfold gradEPow
  rw [lintegral_finsetSum' _ fun a _ => Finset.aemeasurable_fun_sum _ fun i _ =>
    ((v a).gradMemLp i).aestronglyMeasurable.aemeasurable.enorm.pow_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_finsetSum' _ fun i _ =>
    ((v a).gradMemLp i).aestronglyMeasurable.aemeasurable.enorm.pow_const _]
  exact Finset.sum_congr rfl fun i _ =>
    lintegral_enorm_rpow_eq_ofReal_integral hp0 hp_top ((v a).gradMemLp i)

lemma lintegral_diffEPow_eq {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (v u : SobolevMap m n (cube n 1) p) {S : Set (Vec n)} (hS : S ⊆ cube n 1) :
    ∫⁻ x in S, diffEPow p.toReal v u x =
      ∑ a, ∑ _i : Fin n, ENNReal.ofReal (∫ x in S, |(v a).toFun x - (u a).toFun x| ^ p.toReal) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hmem : ∀ a, MemLp (fun x => (v a).toFun x - (u a).toFun x) p (volume.restrict S) :=
    fun a => memLpOn_mono hS ((v a).memLp.sub (u a).memLp)
  have hmeas : ∀ a, AEMeasurable (fun x => ‖(v a).toFun x - (u a).toFun x‖ₑ ^ p.toReal)
      (volume.restrict S) :=
    fun a => (hmem a).aestronglyMeasurable.aemeasurable.enorm.pow_const _
  unfold diffEPow
  rw [lintegral_finsetSum' _ fun a _ => Finset.aemeasurable_fun_sum _ fun i _ => hmeas a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_finsetSum' _ fun i _ => hmeas a]
  exact Finset.sum_congr rfl fun i _ => lintegral_enorm_rpow_eq_ofReal_integral hp0 hp_top (hmem a)

/-- Pointwise bound for the energy density of a shell-glued map. -/
lemma ofReal_density_shellGlueMap_le {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : ℝ} (hP : 1 ≤ P)
    {g : PeriodicDensity m n} {x : Vec n} {α : ℝ} (hα : 0 ≤ α)
    (hx : ∀ A, g.toFun x A ≤ α * (1 + frobeniusNorm A ^ P))
    {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N) (s : Fin N) (u v : SobolevMap m n (cube n 1) p) :
    ENNReal.ofReal (g.toFun x ((shellGlueMap hρ hN s u v).gradient x)) ≤
      ENNReal.ofReal α * (1 + growthConst m n P) * (1 + gradEPow P v x) +
        ENNReal.ofReal α * (1 + growthConst m n P) * gradEPow P u x +
        ENNReal.ofReal α * growthConst m n P * ENNReal.ofReal (64 * N / ρ) ^ P *
          diffEPow P v u x := by
  set K' := ENNReal.ofReal (64 * N / ρ) ^ P
  set cm := (m : ℝ≥0∞) ^ (P - 1) * (n : ℝ≥0∞) ^ (P - 1)
  set t := (3 : ℝ≥0∞) ^ (P - 1)
  have hc : growthConst m n P = cm * t := rfl
  have h1 := ofReal_density_le hα hP hx ((shellGlueMap hρ hN s u v).gradient x)
  have h2 : ∑ a, ∑ i, ‖(shellGlueMap hρ hN s u v).gradient x a i‖ₑ ^ P ≤
      t * (gradEPow P v x + gradEPow P u x + K' * diffEPow P v u x) := by
    calc ∑ a, ∑ i, ‖(shellGlueMap hρ hN s u v).gradient x a i‖ₑ ^ P
        ≤ ∑ a, ∑ i, t * (‖(v a).grad x i‖ₑ ^ P + ‖(u a).grad x i‖ₑ ^ P +
            K' * ‖(v a).toFun x - (u a).toFun x‖ₑ ^ P) := by
          gcongr with a _ i _
          refine (ENNReal.rpow_le_rpow (enorm_shellGlueMap_grad_le hρ hN s u v x a i)
            (by linarith)).trans ?_
          refine (add_three_rpow_le _ _ _ hP).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
      _ = t * (gradEPow P v x + gradEPow P u x + K' * diffEPow P v u x) := by
          simp only [gradEPow, diffEPow, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  calc ENNReal.ofReal (g.toFun x ((shellGlueMap hρ hN s u v).gradient x))
      ≤ ENNReal.ofReal α * (1 + cm * (t * (gradEPow P v x + gradEPow P u x +
          K' * diffEPow P v u x))) := by
        refine h1.trans ?_
        gcongr
    _ = ENNReal.ofReal α * 1 + ENNReal.ofReal α * (cm * t) * gradEPow P v x +
          ENNReal.ofReal α * (cm * t) * gradEPow P u x +
          ENNReal.ofReal α * (cm * t) * K' * diffEPow P v u x := by ring
    _ ≤ (ENNReal.ofReal α * 1 + ENNReal.ofReal α * (cm * t) * gradEPow P v x +
          ENNReal.ofReal α * (cm * t) * gradEPow P u x +
          ENNReal.ofReal α * (cm * t) * K' * diffEPow P v u x) +
        (ENNReal.ofReal α * (cm * t) + ENNReal.ofReal α * gradEPow P v x +
          ENNReal.ofReal α * gradEPow P u x) := le_self_add
    _ = _ := by rw [hc]; ring

/-- Pointwise bound for the energy density of `u`. -/
lemma ofReal_density_le_gradEPow {m n : ℕ} {p : ℝ≥0∞} {P : ℝ} (hP : 1 ≤ P)
    {g : PeriodicDensity m n} {x : Vec n} {α : ℝ} (hα : 0 ≤ α)
    (hx : ∀ A, g.toFun x A ≤ α * (1 + frobeniusNorm A ^ P)) (u : SobolevMap m n (cube n 1) p) :
    ENNReal.ofReal (g.toFun x (u.gradient x)) ≤
      ENNReal.ofReal α * (1 + growthConst m n P) * (1 + gradEPow P u x) := by
  set cm := (m : ℝ≥0∞) ^ (P - 1) * (n : ℝ≥0∞) ^ (P - 1)
  set t := (3 : ℝ≥0∞) ^ (P - 1)
  have hc : growthConst m n P = cm * t := rfl
  have ht : 1 ≤ t := by
    calc (1 : ℝ≥0∞) = 1 ^ (P - 1) := (ENNReal.one_rpow _).symm
      _ ≤ t := ENNReal.rpow_le_rpow (by norm_num) (by linarith)
  have hcm : cm ≤ cm * t := le_mul_of_one_le_right' ht
  have h1 := ofReal_density_le hα hP hx (u.gradient x)
  calc ENNReal.ofReal (g.toFun x (u.gradient x))
      ≤ ENNReal.ofReal α * (1 + cm * t * gradEPow P u x) := by
        refine h1.trans ?_
        gcongr
        exact le_rfl
    _ = ENNReal.ofReal α * 1 + ENNReal.ofReal α * (cm * t) * gradEPow P u x := by ring
    _ ≤ (ENNReal.ofReal α * 1 + ENNReal.ofReal α * (cm * t) * gradEPow P u x) +
        (ENNReal.ofReal α * (cm * t) + ENNReal.ofReal α * gradEPow P u x) := le_self_add
    _ = _ := by rw [hc]; ring

/-! ## 6. Energy of a shell-glued map -/

/-- **Energy estimate for the shell gluing (the glued map $\widetilde w_k = u + \tau_k (w_k - u)$ in
the proof of Lemma 5.2).** The energy of
`u + ϑ_s (v - u)` is at most the energy of `v`, plus the shell energy of `v`, twice the collar
energy of `u`, and the cutoff error `(64 N/ρ)^p ∫_{Q_{ρ/2}} |v - u|^p` (up to constants). -/
theorem functional_shellGlueMap_le {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {g : PeriodicDensity m n} {α : ℝ} (hα : 0 ≤ α) (hg : HasUpperPGrowth g p α)
    {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N) (s : Fin N) (u v : SobolevMap m n (cube n 1) p) :
    functional g (cube n 1) (shellGlueMap hρ hN s u v) ≤
      functional g (cube n 1) v +
        ENNReal.ofReal α * (1 + growthConst m n p.toReal) *
          (∫⁻ x in shellSet n ρ N s, (1 + gradEPow p.toReal v x)) +
        (ENNReal.ofReal α * (1 + growthConst m n p.toReal) *
            (∫⁻ x in cube n 1 \ innerClosedCube n ρ, (1 + gradEPow p.toReal u x)) +
          ENNReal.ofReal α * (1 + growthConst m n p.toReal) *
            (∫⁻ x in cube n 1 \ innerClosedCube n ρ, (1 + gradEPow p.toReal u x))) +
        ENNReal.ofReal α * growthConst m n p.toReal * ENNReal.ofReal (64 * N / ρ) ^ p.toReal *
          (∫⁻ x in innerClosedCube n (ρ / 2), diffEPow p.toReal v u x) := by
  have hP : 1 ≤ p.toReal := one_le_toReal_of_fact hp_top
  set P := p.toReal with hPdef
  have hc := growthConst_ne_top m n hP
  set Λ := ENNReal.ofReal α * (1 + growthConst m n P) with hΛdef
  set Λ₂ := ENNReal.ofReal α * growthConst m n P * ENNReal.ofReal (64 * N / ρ) ^ P with hΛ₂def
  have hΛ : Λ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨by simp, hc⟩)
  have hΛ₂ : Λ₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  set w := shellGlueMap hρ hN s u v with hwdef
  set I := innerClosedCube n (shellRadius ρ N s) with hIdef
  set I' := innerClosedCube n (shellRadius ρ N s - ρ / (4 * N)) with hI'def
  set A := shellSet n ρ N s with hAdef
  set Col := cube n 1 \ innerClosedCube n ρ with hColdef
  have hQ : MeasurableSet (cube n 1) := measurableSet_supercellOpen n 1
  have hI : MeasurableSet I := measurableSet_Icc
  have hcover : cube n 1 ⊆ (cube n 1 ∩ I) ∪ A ∪ (cube n 1 \ I') := by
    intro x hx
    by_cases h1 : x ∈ I
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    by_cases h2 : x ∈ I'
    · exact Or.inl (Or.inr ⟨⟨hx, h2⟩, h1⟩)
    · exact Or.inr ⟨hx, h2⟩
  have hOut : cube n 1 \ I' ⊆ Col := fun x hx =>
    ⟨hx.1, fun h => hx.2 (innerClosedCube_anti
      (by linarith [shellRadius_le hρ s, (by positivity : (0 : ℝ) ≤ ρ / (4 * N))]) h)⟩
  have hXu : AEMeasurable (gradEPow P u) (volume.restrict (cube n 1)) := aemeasurable_gradEPow P u
  have hXv : AEMeasurable (gradEPow P v) (volume.restrict (cube n 1)) := aemeasurable_gradEPow P v
  have hAQ : A ⊆ cube n 1 := shellSet_subset_cube n ρ N s
  -- 1. inner part
  have h1 : ∫⁻ x in cube n 1 ∩ I, ENNReal.ofReal (g.toFun x (w.gradient x)) ≤
      ∫⁻ x in cube n 1, ENNReal.ofReal (g.toFun x (v.gradient x)) := by
    calc ∫⁻ x in cube n 1 ∩ I, ENNReal.ofReal (g.toFun x (w.gradient x))
        = ∫⁻ x in cube n 1 ∩ I, ENNReal.ofReal (g.toFun x (v.gradient x)) := by
          refine setLIntegral_congr_fun (hQ.inter hI) fun x hx => ?_
          rw [hwdef, shellGlueMap_grad_inner hρ hN s u v hx.2]
      _ ≤ _ := lintegral_mono_set inter_subset_left
  -- 2. the shell
  have h2 : ∫⁻ x in A, ENNReal.ofReal (g.toFun x (w.gradient x)) ≤
      Λ * (∫⁻ x in A, (1 + gradEPow P v x)) + Λ * (∫⁻ x in Col, (1 + gradEPow P u x)) +
        Λ₂ * (∫⁻ x in innerClosedCube n (ρ / 2), diffEPow P v u x) := by
    have hXvA : AEMeasurable (fun x => Λ * (1 + gradEPow P v x)) (volume.restrict A) :=
      ((aemeasurable_const.add hXv).const_mul Λ).mono_set hAQ
    have hXuA : AEMeasurable (fun x => Λ * gradEPow P u x) (volume.restrict A) :=
      (hXu.const_mul Λ).mono_set hAQ
    calc ∫⁻ x in A, ENNReal.ofReal (g.toFun x (w.gradient x))
        ≤ ∫⁻ x in A, (Λ * (1 + gradEPow P v x) + Λ * gradEPow P u x +
            Λ₂ * diffEPow P v u x) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hg] with x hx
          exact ofReal_density_shellGlueMap_le hP hα hx hρ hN s u v
      _ = Λ * (∫⁻ x in A, (1 + gradEPow P v x)) + Λ * (∫⁻ x in A, gradEPow P u x) +
            Λ₂ * (∫⁻ x in A, diffEPow P v u x) := by
          have hsum : AEMeasurable (fun x => Λ * (1 + gradEPow P v x) + Λ * gradEPow P u x)
              (volume.restrict A) := hXvA.add hXuA
          rw [lintegral_add_left' hsum, lintegral_add_left' hXvA,
            lintegral_const_mul' _ _ hΛ, lintegral_const_mul' _ _ hΛ,
            lintegral_const_mul' _ _ hΛ₂]
      _ ≤ _ := by
          refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le))
            (mul_le_mul_of_nonneg_left ?_ zero_le)
          · exact (lintegral_mono fun x => le_add_self).trans
              (lintegral_mono_set (shellSet_subset_collar hρ s))
          · exact lintegral_mono_set (shellSet_subset_half hρ hN s)
  -- 3. the outer part
  have h3 : ∫⁻ x in cube n 1 \ I', ENNReal.ofReal (g.toFun x (w.gradient x)) ≤
      Λ * (∫⁻ x in Col, (1 + gradEPow P u x)) := by
    calc ∫⁻ x in cube n 1 \ I', ENNReal.ofReal (g.toFun x (w.gradient x))
        = ∫⁻ x in cube n 1 \ I', ENNReal.ofReal (g.toFun x (u.gradient x)) := by
          refine setLIntegral_congr_fun (hQ.diff measurableSet_Icc) fun x hx => ?_
          congr 2
          ext a i
          exact (shellGlueMap_eq_outer hρ hN s u v a hx.2).2 i
      _ ≤ ∫⁻ x in cube n 1 \ I', Λ * (1 + gradEPow P u x) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hg] with x hx
          exact ofReal_density_le_gradEPow hP hα hx u
      _ = Λ * (∫⁻ x in cube n 1 \ I', (1 + gradEPow P u x)) := lintegral_const_mul' _ _ hΛ
      _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_mono_set hOut) zero_le
  unfold functional integralEnergy
  calc ∫⁻ x in cube n 1, ENNReal.ofReal (g.toFun x (w.gradient x))
      ≤ ∫⁻ x in (cube n 1 ∩ I) ∪ A ∪ (cube n 1 \ I'),
          ENNReal.ofReal (g.toFun x (w.gradient x)) := lintegral_mono_set hcover
    _ ≤ (∫⁻ x in cube n 1 ∩ I, ENNReal.ofReal (g.toFun x (w.gradient x))) +
          (∫⁻ x in A, ENNReal.ofReal (g.toFun x (w.gradient x))) +
          ∫⁻ x in cube n 1 \ I', ENNReal.ofReal (g.toFun x (w.gradient x)) :=
        (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
    _ ≤ (∫⁻ x in cube n 1, ENNReal.ofReal (g.toFun x (v.gradient x))) +
          (Λ * (∫⁻ x in A, (1 + gradEPow P v x)) + Λ * (∫⁻ x in Col, (1 + gradEPow P u x)) +
            Λ₂ * (∫⁻ x in innerClosedCube n (ρ / 2), diffEPow P v u x)) +
          Λ * (∫⁻ x in Col, (1 + gradEPow P u x)) := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- The `Lᵖ` distance on the unit cube between a shell-glued map and the outer map `u` is
controlled by the `Lᵖ` distance between `v` and `u` on `[ρ/2, 1 - ρ/2]ⁿ`. -/
lemma setIntegral_shellGlueMap_sub_le {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hN : 1 ≤ N)
    (s : Fin N) (u v : SobolevMap m n (cube n 1) p) (a : Fin m) :
    ∫ x in cube n 1, |(shellGlueMap hρ hN s u v a).toFun x - (u a).toFun x| ^ p.toReal ≤
      ∫ x in innerClosedCube n (ρ / 2), |(v a).toFun x - (u a).toFun x| ^ p.toReal := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hI2 : innerClosedCube n (ρ / 2) ⊆ cube n 1 :=
    innerClosedCube_subset_cube (by linarith)
  have hint1 : Integrable
      (fun x => |(shellGlueMap hρ hN s u v a).toFun x - (u a).toFun x| ^ p.toReal)
      (volume.restrict (cube n 1)) := by
    have := ((shellGlueMap hρ hN s u v a).memLp.sub (u a).memLp).integrable_norm_rpow hp0 hp_top
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using this
  have hint2 : IntegrableOn ((innerClosedCube n (ρ / 2)).indicator
      fun x => |(v a).toFun x - (u a).toFun x| ^ p.toReal) (cube n 1) := by
    have := ((v a).memLp.sub (u a).memLp).integrable_norm_rpow hp0 hp_top
    simp only [Real.norm_eq_abs, Pi.sub_apply] at this
    exact this.indicator measurableSet_Icc
  calc ∫ x in cube n 1, |(shellGlueMap hρ hN s u v a).toFun x - (u a).toFun x| ^ p.toReal
      ≤ ∫ x in cube n 1, (innerClosedCube n (ρ / 2)).indicator
          (fun x => |(v a).toFun x - (u a).toFun x| ^ p.toReal) x := by
        refine setIntegral_mono hint1 hint2 fun x => ?_
        by_cases hx : x ∈ innerClosedCube n (ρ / 2)
        · rw [Set.indicator_of_mem hx]
          have hθ := shellCutoff_mem_Icc n ρ N s x
          have heq : (shellGlueMap hρ hN s u v a).toFun x - (u a).toFun x =
              shellCutoff n ρ N s x * ((v a).toFun x - (u a).toFun x) := by
            show (W1pFunction.glueWithCutoff _ _ _ _ _).toFun x - _ = _
            rw [W1pFunction.glueWithCutoff_toFun]
            show _ * (v a).toFun x + (1 - _) * (u a).toFun x - (u a).toFun x = _
            ring
          rw [heq, abs_mul, abs_of_nonneg hθ.1]
          refine Real.rpow_le_rpow (mul_nonneg hθ.1 (abs_nonneg _)) ?_ hP.le
          exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
        · rw [Set.indicator_of_notMem hx, (shellGlueMap_eq_outer hρ hN s u v a
            (fun h => hx (innerClosedCube_anti (shellRadius_sub_ge hρ hN s) h))).1, sub_self,
            abs_zero, Real.zero_rpow hP.ne']
    _ = ∫ x in innerClosedCube n (ρ / 2), |(v a).toFun x - (u a).toFun x| ^ p.toReal := by
        have hm : MeasurableSet (innerClosedCube n (ρ / 2)) := measurableSet_Icc
        rw [setIntegral_indicator hm,
          inter_eq_right.2 hI2]

/-! ## 7. Lemma 5.2: boundary modification of a recovery sequence -/

/-- **Lemma 5.2 (`lem:boundary`), fixed-tile boundary modification, with strong convergence.**
If `fSeq k` Γ-converges to `f` and the `fSeq k` satisfy the common growth bounds, then for every
`u ∈ W^{1,p}(Q)` and `σ > 0` there are `0 < δ < 1/4` and maps `w k` which coincide with `u`
(value and weak gradient) on `Q \ [δ/2, 1 - δ/2]ⁿ`, satisfy, for all large `k`,
`F_k(w k) ≤ F(u) + σ`, and converge to `u` strongly in `Lᵖ(Q)`. -/
theorem exists_boundary_modified_recovery_strong {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤)
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {α₁ α₂ α₃ : ℝ}
    (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) (hΓ : SequentialGammaConverges p fSeq f)
    (u : SobolevMap m n (cube n 1) p) {σ : ℝ} (hσ : 0 < σ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ w : ℕ → SobolevMap m n (cube n 1) p,
      (∀ k a, ∀ x ∈ cube n 1, x ∉ innerClosedCube n (δ / 2) →
        (w k a).toFun x = (u a).toFun x) ∧
      (∀ k a i, ∀ x ∈ cube n 1, x ∉ innerClosedCube n (δ / 2) →
        (w k a).grad x i = (u a).grad x i) ∧
      (∀ᶠ k in atTop, functional (fSeq k) (cube n 1) (w k) ≤
        functional f (cube n 1) u + ENNReal.ofReal σ) ∧
      (∀ a, Tendsto (fun k => ∫ x in cube n 1,
        |(w k a).toFun x - (u a).toFun x| ^ p.toReal) atTop (𝓝 0)) := by
  classical
  have hP : 1 ≤ p.toReal := one_le_toReal_of_fact hp_top
  have hα₃ : 0 < α₃ := (hf 0).alpha3_pos
  have hc := growthConst_ne_top m n hP
  set Λ := ENNReal.ofReal α₃ * (1 + growthConst m n p.toReal) with hΛdef
  have hΛ : Λ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨by simp, hc⟩)
  have hσ4 : 0 < σ / 4 := by linarith
  have hσ8 : 0 < σ / 8 := by linarith
  have hvol : volume (cube n 1) = 1 := by rw [volume_supercellOpen n zero_le_one]; simp
  -- the recovery sequence and its uniform bound
  obtain ⟨v, hv, hlim⟩ := hΓ.recovery u
  obtain ⟨Cb, hCb0, hCb⟩ := hv.exists_bound hp_top
  set Br : ℝ := 1 + ∑ _a : Fin m, ∑ _i : Fin n, Cb with hBrdef
  have hBr : ∀ k, ∫⁻ x in cube n 1, (1 + gradEPow p.toReal (v k) x) ≤ ENNReal.ofReal Br := by
    intro k
    rw [lintegral_add_left' aemeasurable_const, setLIntegral_const, hvol, one_mul,
      lintegral_gradEPow_eq hp_top, hBrdef, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one]
    gcongr
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun _ : Fin m => ∑ _i : Fin n, Cb)
      (fun _ _ => by positivity)]
    gcongr with a
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun _ : Fin n => Cb)
      (fun _ _ => hCb0)]
    gcongr with i
    exact (hCb k a).2 i
  -- the collar width `ρ`
  have hu_fin : ∫⁻ x in cube n 1, (1 + gradEPow p.toReal u x) ≠ ⊤ := by
    rw [lintegral_add_left' aemeasurable_const, setLIntegral_const, hvol, one_mul,
      lintegral_gradEPow_eq hp_top]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun a _ =>
      ENNReal.sum_ne_top.2 fun i _ => ENNReal.ofReal_ne_top⟩
  obtain ⟨ε₁, hε₁pos, hε₁⟩ := exists_pos_mul_le_ofReal hΛ hσ8
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := exists_pos_setLIntegral_lt_of_measure_lt hu_fin hε₁pos.ne'
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ₀
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr1
  set ρ : ℝ := min (1 / 8) (r / (2 * n + 1)) with hρdef
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ8 : ρ ≤ 1 / 8 := min_le_left _ _
  have hcol : ∫⁻ x in cube n 1 \ innerClosedCube n ρ, (1 + gradEPow p.toReal u x) < ε₁ := by
    have hmeasC : MeasurableSet (cube n 1 \ innerClosedCube n ρ) :=
      (measurableSet_supercellOpen n 1).diff measurableSet_Icc
    have hvolC : volume (cube n 1 \ innerClosedCube n ρ) < δ₀ := by
      refine (volume_cube_sdiff_innerClosedCube_le hρ (by linarith)).trans_lt
        (lt_of_le_of_lt ?_ hr2)
      apply ENNReal.ofReal_le_ofReal
      have h1 : ρ ≤ r / (2 * n + 1) := min_le_right _ _
      have h2 : (2 * n : ℝ) * (r / (2 * n + 1)) ≤ r := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      have h3 : (2 * n : ℝ) * ρ ≤ (2 * n : ℝ) * (r / (2 * n + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have h := hδ₀' (cube n 1 \ innerClosedCube n ρ) (by
      rw [Measure.restrict_apply hmeasC, inter_eq_left.2 sdiff_subset]; exact hvolC)
    rwa [Measure.restrict_restrict hmeasC, inter_eq_left.2 sdiff_subset] at h
  -- the number of shells `N`
  have hΛB : Λ * ENNReal.ofReal Br ≠ ⊤ := ENNReal.mul_ne_top hΛ ENNReal.ofReal_ne_top
  obtain ⟨η₂, hη₂, hη₂'⟩ := exists_pos_mul_le_ofReal hΛB hσ4
  obtain ⟨N₀, hN₀⟩ := ENNReal.exists_inv_nat_lt hη₂.ne'
  set N : ℕ := max N₀ 1 with hNdef
  have hN : 1 ≤ N := le_max_right _ _
  have hNinv : (N : ℝ≥0∞)⁻¹ ≤ η₂ :=
    (ENNReal.inv_le_inv.2 (by exact_mod_cast le_max_left N₀ 1)).trans hN₀.le
  -- pigeonhole choice of the shell, for every `k`
  have hshell : ∀ k, ∃ s : Fin N, ∫⁻ x in shellSet n ρ N s, (1 + gradEPow p.toReal (v k) x) ≤
      ENNReal.ofReal Br * (N : ℝ≥0∞)⁻¹ := by
    intro k
    set a : Fin N → ℝ≥0∞ := fun s => ∫⁻ x in shellSet n ρ N s, (1 + gradEPow p.toReal (v k) x)
      with hadef
    have hsum : ∑ s, a s ≤ ENNReal.ofReal Br := by
      calc ∑ s, a s = ∫⁻ x in ⋃ s, shellSet n ρ N s, (1 + gradEPow p.toReal (v k) x) := by
            rw [lintegral_iUnion (measurableSet_shellSet n ρ N)
              (pairwise_disjoint_shellSet n hρ hN), tsum_fintype]
        _ ≤ ∫⁻ x in cube n 1, (1 + gradEPow p.toReal (v k) x) :=
            lintegral_mono_set (iUnion_subset fun s => shellSet_subset_cube n ρ N s)
        _ ≤ _ := hBr k
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    refine ⟨s₀, ?_⟩
    have hNa : a s₀ * (N : ℝ≥0∞) ≤ ENNReal.ofReal Br := by
      calc a s₀ * (N : ℝ≥0∞) = ∑ _s : Fin N, a s₀ := by simp [mul_comm]
        _ ≤ ∑ s, a s := Finset.sum_le_sum fun s _ => hs₀ s (Finset.mem_univ s)
        _ ≤ _ := hsum
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (by omega : N ≠ 0)))
      (Or.inl (ENNReal.natCast_ne_top N))]
    exact hNa
  choose sk hsk using hshell
  refine ⟨ρ, hρ, by linarith, fun k => shellGlueMap hρ hN (sk k) u (v k), ?_, ?_, ?_, ?_⟩
  · intro k a x _ hx
    exact (shellGlueMap_eq_outer hρ hN (sk k) u (v k) a
      (fun h => hx (innerClosedCube_anti (shellRadius_sub_ge hρ hN (sk k)) h))).1
  · intro k a i x _ hx
    exact (shellGlueMap_eq_outer hρ hN (sk k) u (v k) a
      (fun h => hx (innerClosedCube_anti (shellRadius_sub_ge hρ hN (sk k)) h))).2 i
  -- the cutoff error tends to zero
  have hρ2 : 0 < ρ / 2 := by linarith
  have hρ2' : ρ / 2 < 1 / 4 := by linarith
  have hI2 : innerClosedCube n (ρ / 2) ⊆ cube n 1 := innerClosedCube_subset_cube hρ2
  swap
  · intro a
    refine squeeze_zero (fun k => integral_nonneg fun x => by positivity)
      (fun k => setIntegral_shellGlueMap_sub_le hp_top hρ hN (sk k) u (v k) a)
      (hv.tendsto_setIntegral_rpow_innerClosedCube hp_top (by linarith) (by linarith) a)
  have hZ : Tendsto (fun k => ∫⁻ x in innerClosedCube n (ρ / 2), diffEPow p.toReal (v k) u x)
      atTop (𝓝 0) := by
    refine Tendsto.congr (fun k => (lintegral_diffEPow_eq hp_top (v k) u hI2).symm) ?_
    have h0 : (0 : ℝ≥0∞) = ∑ _a : Fin m, ∑ _i : Fin n, ENNReal.ofReal 0 := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun i _ => ?_
    exact ENNReal.tendsto_ofReal (hv.tendsto_setIntegral_rpow_innerClosedCube hp_top hρ2 hρ2' a)
  set Λ₂ := ENNReal.ofReal α₃ * growthConst m n p.toReal *
    ENNReal.ofReal (64 * N / ρ) ^ p.toReal with hΛ₂def
  have hΛ₂ : Λ₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  have hZ' : ∀ᶠ k in atTop,
      Λ₂ * (∫⁻ x in innerClosedCube n (ρ / 2), diffEPow p.toReal (v k) u x) ≤
        ENNReal.ofReal (σ / 4) := by
    have h := ENNReal.Tendsto.const_mul hZ (Or.inr hΛ₂)
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hσ4))).mono fun k hk => hk.le
  -- the recovery energies
  have hrec : ∀ᶠ k in atTop, functional (fSeq k) (cube n 1) (v k) ≤
      functional f (cube n 1) u + ENNReal.ofReal (σ / 4) := by
    by_cases htop : functional f (cube n 1) u = ⊤
    · exact Eventually.of_forall fun k => by rw [htop, top_add]; exact le_top
    · have hlt : limsup (fun k => functional (fSeq k) (cube n 1) (v k)) atTop <
          functional f (cube n 1) u + ENNReal.ofReal (σ / 4) :=
        hlim.trans_lt (ENNReal.lt_add_right htop (ENNReal.ofReal_pos.2 hσ4).ne')
      exact (eventually_lt_of_limsup_lt hlt).mono fun k hk => hk.le
  filter_upwards [hrec, hZ'] with k hk1 hk2
  have hE := functional_shellGlueMap_le hp_top hα₃.le (hf k).upper hρ hN (sk k) u (v k)
  have hA : Λ * (∫⁻ x in shellSet n ρ N (sk k), (1 + gradEPow p.toReal (v k) x)) ≤
      ENNReal.ofReal (σ / 4) := by
    calc Λ * (∫⁻ x in shellSet n ρ N (sk k), (1 + gradEPow p.toReal (v k) x))
        ≤ Λ * (ENNReal.ofReal Br * (N : ℝ≥0∞)⁻¹) := mul_le_mul_of_nonneg_left (hsk k) zero_le
      _ = Λ * ENNReal.ofReal Br * (N : ℝ≥0∞)⁻¹ := (mul_assoc _ _ _).symm
      _ ≤ Λ * ENNReal.ofReal Br * η₂ := mul_le_mul_of_nonneg_left hNinv zero_le
      _ ≤ _ := hη₂'
  have hC : Λ * (∫⁻ x in cube n 1 \ innerClosedCube n ρ, (1 + gradEPow p.toReal u x)) ≤
      ENNReal.ofReal (σ / 8) :=
    (mul_le_mul_of_nonneg_left hcol.le zero_le).trans hε₁
  have hsum : ENNReal.ofReal (σ / 4) + ENNReal.ofReal (σ / 4) +
      (ENNReal.ofReal (σ / 8) + ENNReal.ofReal (σ / 8)) + ENNReal.ofReal (σ / 4) =
        ENNReal.ofReal σ := by
    rw [← ENNReal.ofReal_add hσ4.le hσ4.le, ← ENNReal.ofReal_add hσ8.le hσ8.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hσ4.le]
    congr 1
    ring
  calc functional (fSeq k) (cube n 1) (shellGlueMap hρ hN (sk k) u (v k)) ≤ _ := hE
    _ ≤ functional f (cube n 1) u + ENNReal.ofReal (σ / 4) + ENNReal.ofReal (σ / 4) +
          (ENNReal.ofReal (σ / 8) + ENNReal.ofReal (σ / 8)) + ENNReal.ofReal (σ / 4) :=
        add_le_add (add_le_add (add_le_add hk1 hA) (add_le_add hC hC)) hk2
    _ = functional f (cube n 1) u + ENNReal.ofReal σ := by rw [← hsum]; ring

/-- **Lemma 5.2 (`lem:boundary`), fixed-tile boundary modification.** If `fSeq k` Γ-converges to
`f` and the `fSeq k` satisfy the common growth bounds, then for every `u ∈ W^{1,p}(Q)` and
`σ > 0` there are `0 < δ < 1/4` and maps `w k` which coincide with `u` (value and weak gradient)
on `Q \ [δ/2, 1 - δ/2]ⁿ` and satisfy, for all large `k`, `F_k(w k) ≤ F(u) + σ`. -/
theorem exists_boundary_modified_recovery {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {α₁ α₂ α₃ : ℝ}
    (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) (hΓ : SequentialGammaConverges p fSeq f)
    (u : SobolevMap m n (cube n 1) p) {σ : ℝ} (hσ : 0 < σ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ w : ℕ → SobolevMap m n (cube n 1) p,
      (∀ k a, ∀ x ∈ cube n 1, x ∉ innerClosedCube n (δ / 2) →
        (w k a).toFun x = (u a).toFun x) ∧
      (∀ k a i, ∀ x ∈ cube n 1, x ∉ innerClosedCube n (δ / 2) →
        (w k a).grad x i = (u a).grad x i) ∧
      ∀ᶠ k in atTop, functional (fSeq k) (cube n 1) (w k) ≤
        functional f (cube n 1) u + ENNReal.ofReal σ := by
  obtain ⟨δ, hδ, hδ', w, h1, h2, h3, -⟩ :=
    exists_boundary_modified_recovery_strong hp_top hf hΓ u hσ
  exact ⟨δ, hδ, hδ', w, h1, h2, h3⟩

/-! ## 8. Proposition 5.3, upper bound -/

/-- Tile identity: the supercell energy of a corrector is the average of the energies of its
(un-anchored) tile maps. -/
lemma supercellEnergy_eq_average_tileMap {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
    (g : PeriodicDensity m n) (ξ : Mat m n) (Φ : PeriodicCorrector m n p L) :
    supercellEnergy g L ξ Φ = (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ *
      ∑ z : Fin n → Fin L, functional g (cube n 1) (Φ.tileMap ξ z) := by
  unfold supercellEnergy functional integralEnergy
  congr 1
  rw [lintegral_cube_eq_sum_tiles]
  refine Finset.sum_congr rfl fun z _ => lintegral_congr fun y => ?_
  rw [PeriodicDensity.apply_add_latVec]
  congr 2
  ext a i
  show ξ a i + Φ.gradient (y + latVec (natVec z)) a i = (Φ.tileMap ξ z a).grad y i
  rw [PeriodicCorrector.tileMap_grad, add_latVec_natVec]

/-- **Upper comparison (upper bound in Proposition 5.3, `prop:fixed`).** If `fSeq k`
Γ-converges to `f`, the densities `fSeq k` satisfy the common growth bounds
`HasPGrowth (fSeq k) p α₁ α₂ α₃` and `f` has upper `p`-growth, then for every period `L ≥ 1`
and `ε > 0`, eventually `c_L(f_k, ξ) ≤ c_L(f, ξ) + ε`. -/
theorem upperComparison_of_gammaConverges {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (_hp : 1 < p) (hp_top : p ≠ ⊤)
    {fSeq : ℕ → PeriodicDensity m n} {f : PeriodicDensity m n} {α₁ α₂ α₃ C_f : ℝ}
    (hf : ∀ k, HasPGrowth (fSeq k) p α₁ α₂ α₃) (hf_up : HasUpperPGrowth f p C_f)
    (hΓ : SequentialGammaConverges p fSeq f) (ξ : Mat m n) :
    UpperComparison p fSeq f ξ := by
  classical
  intro L hL ε hε
  have hε2 : 0 < ε / 2 := by linarith
  -- a nearly optimal corrector for `c_L(f, ξ)`
  have hfin := cellEnergy_ne_top_of_upper_growth p f hf_up hL ξ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : PeriodicCorrector m n p L,
      supercellEnergy f L ξ Φ < cellEnergy p f L ξ + ENNReal.ofReal (ε / 2) :=
    iInf_lt_iff.mp (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 hε2).ne')
  -- Lemma 5.2 on every tile
  have htile := fun z : Fin n → Fin L =>
    exists_boundary_modified_recovery hp_top hf hΓ (Φ.tileMap ξ z) hε2
  choose δz hδz hδz' w hw_val hw_grad hw_en using htile
  have hne : (Finset.univ : Finset (Fin n → Fin L)).Nonempty :=
    ⟨fun _ => ⟨0, hL⟩, Finset.mem_univ _⟩
  set δ := Finset.univ.inf' hne δz with hδdef
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).2 fun z _ => hδz z
  have hδle : ∀ z, δ ≤ δz z := fun z => Finset.inf'_le _ (Finset.mem_univ z)
  have hδ' : δ < 1 / 4 := (hδle fun _ => ⟨0, hL⟩).trans_lt (hδz' _)
  have hev : ∀ᶠ k in atTop, ∀ z, functional (fSeq k) (cube n 1) (w z k) ≤
      functional f (cube n 1) (Φ.tileMap ξ z) + ENNReal.ofReal (ε / 2) :=
    Filter.eventually_all.2 hw_en
  filter_upwards [hev] with k hk
  have hout : ∀ z, ∀ x, x ∉ innerClosedCube n (δ / 2) → x ∉ innerClosedCube n (δz z / 2) :=
    fun z x hx h => hx (innerClosedCube_anti (by linarith [hδle z]) h)
  have hval : ∀ z a, ∀ x ∈ cube n 1, x ∉ innerClosedCube n (δ / 2) →
      (w z k a).toFun x = (∑ i, ξ a i * (x i + (z i : ℕ))) +
        Φ.value (fun i => x i + ((z i : ℕ) : ℝ)) a := by
    intro z a x hx hxI
    rw [hw_val z k a x hx (hout z x hxI), PeriodicCorrector.tileMap_toFun]
  have hgrad : ∀ z a i, ∀ x ∈ cube n 1, x ∉ innerClosedCube n (δ / 2) →
      (w z k a).grad x i = ξ a i + Φ.gradient (fun i => x i + ((z i : ℕ) : ℝ)) a i := by
    intro z a i x hx hxI
    rw [hw_grad z k a i x hx (hout z x hxI), PeriodicCorrector.tileMap_grad]
  obtain ⟨Φ', hΦ', -, -⟩ :=
    exists_periodicCorrector_of_tile_maps hp_top hL ξ Φ hδ hδ' (fun z => w z k) hval hgrad
  calc cellEnergy p (fSeq k) L ξ ≤ supercellEnergy (fSeq k) L ξ Φ' :=
        cellEnergy_le_competitor _ _ _ _
    _ = (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ *
          ∑ z : Fin n → Fin L, functional (fSeq k) (cube n 1) (w z k) := hΦ' _
    _ ≤ (ENNReal.ofReal ((L : ℝ) ^ n))⁻¹ *
          ∑ z : Fin n → Fin L,
            (functional f (cube n 1) (Φ.tileMap ξ z) + ENNReal.ofReal (ε / 2)) := by
        gcongr with z
        exact hk z
    _ = supercellEnergy f L ξ Φ + ENNReal.ofReal (ε / 2) := by
        rw [average_tiles_add_const hL, ← supercellEnergy_eq_average_tileMap]
    _ ≤ cellEnergy p f L ξ + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add hΦ.le le_rfl
    _ = cellEnergy p f L ξ + ENNReal.ofReal ε := by
        rw [add_assoc, ← ENNReal.ofReal_add hε2.le hε2.le]
        congr 2
        ring

end GClosure.Homogenization.Variational
