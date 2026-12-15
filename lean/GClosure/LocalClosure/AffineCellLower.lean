module

public import GClosure.Homogenization.HomogeneousScaling
public import GClosure.Homogenization.RegistryStatement

@[expose] public section

/-!
# Unit-cell lower bound at an affine weak limit

Shell gluing makes the sequence agree with the affine limit near the boundary. The shell
is chosen using uniform bounds on the gradients, and interior strong convergence controls
the cutoff error. The glued maps give unit-periodic correctors.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GClosure.Registry

open GClosure.Foundations GClosure.Homogenization
open GClosure.Homogenization.Variational hiding Mat Vec HasPGrowth HasUpperPGrowth cellEnergy

private theorem exists_uniform_gradient_energy_bound {m n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {w : ℕ → SobolevMap m n (cube n 1) p}
    {u : SobolevMap m n (cube n 1) p} (hw : WeaklyConverges w u) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ k, ∫⁻ x in cube n 1, (1 + gradEPow p.toReal (w k) x) ≤ B := by
  obtain ⟨C, -, hC⟩ := hw.exists_bound hpt
  let B : ℝ≥0∞ := 1 + ∑ _a : Fin m, ∑ _i : Fin n, ENNReal.ofReal C
  refine ⟨B, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2
    fun _ _ => ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top⟩, fun k => ?_⟩
  have hvol : volume (cube n 1) = 1 := by rw [volume_supercellOpen n zero_le_one]; simp
  rw [lintegral_add_left' aemeasurable_const, setLIntegral_const, hvol, one_mul,
    lintegral_gradEPow_eq hpt]
  exact add_le_add le_rfl (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
    ENNReal.ofReal_le_ofReal ((hC k a).2 i))

private theorem exists_affine_collar {m n : ℕ} {p : ℝ≥0∞} (ξ : Mat m n)
    {Λ : ℝ≥0∞} (hΛ : Λ ≠ ⊤) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      Λ * (∫⁻ x in cube n 1 \ innerClosedCube n ρ,
        (1 + gradEPow p.toReal (affineSobolevMap p ξ) x)) ≤ ENNReal.ofReal σ := by
  let D : ℝ≥0∞ := 1 + ∑ a, ∑ i, ‖ξ a i‖ₑ ^ p.toReal
  have hD : D ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2
    fun _ _ => ENNReal.sum_ne_top.2 fun _ _ =>
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg enorm_ne_top⟩
  obtain ⟨η, hη, hησ⟩ := exists_pos_mul_le_ofReal (ENNReal.mul_ne_top hΛ hD) hσ
  obtain ⟨r, -, hr, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  have hr0 : 0 < r := ENNReal.ofReal_pos.1 hr
  let ρ : ℝ := min (1 / 8) (r / (2 * n + 1))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ' : ρ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hρr : (2 * n : ℝ) * ρ ≤ r := by
    calc
      _ ≤ (2 * n : ℝ) * (r / (2 * n + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ r := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  have hvol : volume (cube n 1 \ innerClosedCube n ρ) ≤ η :=
    (volume_cube_sdiff_innerClosedCube_le hρ (by linarith)).trans
      ((ENNReal.ofReal_le_ofReal hρr).trans hrη.le)
  refine ⟨ρ, hρ, hρ', ?_⟩
  change Λ * (∫⁻ _x in cube n 1 \ innerClosedCube n ρ, D) ≤ _
  rw [setLIntegral_const, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hvol zero_le).trans hησ

private theorem exists_number_of_shells {m n : ℕ} {p : ℝ≥0∞}
    {w : ℕ → SobolevMap m n (cube n 1) p} {ρ : ℝ} (hρ : 0 < ρ)
    {Λ B : ℝ≥0∞} (hΛB : Λ * B ≠ ⊤)
    (hB : ∀ k, ∫⁻ x in cube n 1, (1 + gradEPow p.toReal (w k) x) ≤ B)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ k, ∃ s : Fin N,
      Λ * (∫⁻ x in shellSet n ρ N s, (1 + gradEPow p.toReal (w k) x)) ≤ ENNReal.ofReal σ := by
  classical
  obtain ⟨η, hη, hησ⟩ := exists_pos_mul_le_ofReal hΛB hσ
  obtain ⟨N₀, hN₀⟩ := ENNReal.exists_inv_nat_lt hη.ne'
  let N := max N₀ 1
  have hN : 1 ≤ N := le_max_right _ _
  have hNinv : (N : ℝ≥0∞)⁻¹ ≤ η :=
    (ENNReal.inv_le_inv.2 (by exact_mod_cast le_max_left N₀ 1)).trans hN₀.le
  refine ⟨N, hN, fun k => ?_⟩
  let a : Fin N → ℝ≥0∞ := fun s => ∫⁻ x in shellSet n ρ N s, (1 + gradEPow p.toReal (w k) x)
  have hsum : ∑ s, a s ≤ B := by
    calc
      _ = ∫⁻ x in ⋃ s, shellSet n ρ N s, (1 + gradEPow p.toReal (w k) x) := by
        rw [lintegral_iUnion (measurableSet_shellSet n ρ N)
          (pairwise_disjoint_shellSet n hρ hN), tsum_fintype]
      _ ≤ ∫⁻ x in cube n 1, (1 + gradEPow p.toReal (w k) x) :=
        lintegral_mono_set (iUnion_subset fun s => shellSet_subset_cube n ρ N s)
      _ ≤ _ := hB k
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hNas : a s * (N : ℝ≥0∞) ≤ B := by
    calc
      _ = ∑ _t : Fin N, a s := by simp [mul_comm]
      _ ≤ ∑ t, a t := Finset.sum_le_sum fun t _ => hs t (Finset.mem_univ t)
      _ ≤ _ := hsum
  have has : a s ≤ B * (N : ℝ≥0∞)⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (by omega : N ≠ 0)))
      (Or.inl (ENNReal.natCast_ne_top N))]
    exact hNas
  refine ⟨s, ?_⟩
  calc
    Λ * a s ≤ Λ * (B * (N : ℝ≥0∞)⁻¹) := mul_le_mul_of_nonneg_left has zero_le
    _ = Λ * B * (N : ℝ≥0∞)⁻¹ := (mul_assoc _ _ _).symm
    _ ≤ Λ * B * η := mul_le_mul_of_nonneg_left hNinv zero_le
    _ ≤ _ := hησ

private theorem tendsto_gluing_difference {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) {w : ℕ → SobolevMap m n (cube n 1) p} {u : SobolevMap m n (cube n 1) p}
    (hw : WeaklyConverges w u) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) :
    Tendsto (fun k => ∫⁻ x in innerClosedCube n (ρ / 2), diffEPow p.toReal (w k) u x)
      atTop (𝓝 0) := by
  have hρ2 : 0 < ρ / 2 := by linarith
  have hρ2' : ρ / 2 < 1 / 4 := by linarith
  have hI : innerClosedCube n (ρ / 2) ⊆ cube n 1 := innerClosedCube_subset_cube hρ2
  refine Tendsto.congr (fun k => (lintegral_diffEPow_eq hpt (w k) u hI).symm) ?_
  have h0 : (0 : ℝ≥0∞) = ∑ _a : Fin m, ∑ _i : Fin n, ENNReal.ofReal 0 := by simp
  rw [h0]
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun _ _ => ?_
  exact ENNReal.tendsto_ofReal (hw.tendsto_setIntegral_rpow_innerClosedCube hpt hρ2 hρ2' a)

private theorem cellEnergy_le_boundary_affine {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (ξ : Mat m n) (f : PeriodicDensity m n) (w : SobolevMap m n (cube n 1) p)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    (hw : ∀ a x, x ∉ innerClosedCube n (ρ / 2) →
      (w a).toFun x = (affineSobolevMap p ξ a).toFun x ∧
        ∀ i, (w a).grad x i = (affineSobolevMap p ξ a).grad x i) :
    Variational.cellEnergy p f 1 ξ ≤ functional f (cube n 1) w := by
  classical
  obtain ⟨Φ, hΦ, -, -⟩ := exists_periodicCorrector_of_tile_maps hpt (le_refl 1) ξ
    (PeriodicCorrector.zero m n p 1) hρ hρ' (fun _ => w)
    (fun _ a x _ hx => by rw [(hw a x hx).1]; simp [PeriodicCorrector.zero])
    (fun _ a i x _ hx => by rw [(hw a x hx).2 i]; simp [PeriodicCorrector.zero])
  refine (cellEnergy_le_competitor f 1 ξ Φ).trans_eq ?_
  simpa [Fintype.sum_unique, functional] using hΦ f

/-- The unit-cell energy is eventually bounded by the energy along any sequence converging
weakly to the affine map, up to an arbitrarily small error. -/
theorem eventual_cell_le_affine_energy {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α₁ α₂ α₃ : ℝ} (hpt : p ≠ ⊤) (ξ : Mat m n)
    {F : ℕ → GClosure.Homogenization.Variational.PeriodicDensity m n}
    (hF : ∀ k, GClosure.Homogenization.Variational.HasPGrowth (F k) p α₁ α₂ α₃)
    {v : ℕ → SobolevPair m n (supercellOpen n 1) p}
    (hv : SobolevWeaklyConverges v (SobolevPair.ofSobolevMap
      (GClosure.Homogenization.Variational.affineSobolevMap p ξ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, GClosure.Homogenization.Variational.cellEnergy p (F k) 1 ξ ≤
      integralFunctional (F k).toFun (supercellOpen n 1) (v k).val.2 + ENNReal.ofReal ε := by
  let w := fun k => (v k).toSobolevMap
  let u := affineSobolevMap p ξ
  have hw : WeaklyConverges w u := hv
  have hP := one_le_toReal_of_fact hpt
  have hC := growthConst_ne_top m n hP
  let Λ := ENNReal.ofReal α₃ * (1 + growthConst m n p.toReal)
  have hΛ : Λ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩)
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨ρ, hρ, hρ', hcollar⟩ := exists_affine_collar (p := p) ξ hΛ hε4
  obtain ⟨B, hB, hBound⟩ := exists_uniform_gradient_energy_bound hpt hw
  obtain ⟨N, hN, hShell⟩ := exists_number_of_shells hρ (ENNReal.mul_ne_top hΛ hB) hBound hε4
  let Λ₂ := ENNReal.ofReal α₃ * growthConst m n p.toReal *
    ENNReal.ofReal (64 * N / ρ) ^ p.toReal
  have hΛ₂ : Λ₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
  have hcutoff : ∀ᶠ k in atTop,
      Λ₂ * (∫⁻ x in innerClosedCube n (ρ / 2), diffEPow p.toReal (w k) u x) ≤
        ENNReal.ofReal (ε / 4) := by
    have h := ENNReal.Tendsto.const_mul (tendsto_gluing_difference hpt hw hρ hρ') (Or.inr hΛ₂)
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε4))).mono fun _ hk => hk.le
  filter_upwards [hcutoff] with k hk
  obtain ⟨s, hs⟩ := hShell k
  let glued := shellGlueMap hρ hN s u (w k)
  have hcell := cellEnergy_le_boundary_affine hpt ξ (F k) glued hρ hρ' (fun a x hx =>
    shellGlueMap_eq_outer hρ hN s u (w k) a
      (fun h => hx (innerClosedCube_anti (shellRadius_sub_ge hρ hN s) h)))
  have henergy := functional_shellGlueMap_le hpt (hF k).alpha3_pos.le (hF k).upper
    hρ hN s u (w k)
  let e := ENNReal.ofReal (ε / 4)
  have he : e + (e + e) + e = ENNReal.ofReal ε := by
    dsimp only [e]
    rw [← ENNReal.ofReal_add hε4.le hε4.le,
      ← ENNReal.ofReal_add hε4.le (add_nonneg hε4.le hε4.le),
      ← ENNReal.ofReal_add (add_nonneg hε4.le (add_nonneg hε4.le hε4.le)) hε4.le]
    congr 1
    ring
  refine hcell.trans (henergy.trans ?_)
  calc
    _ ≤ functional (F k) (cube n 1) (w k) + e + (e + e) + e :=
      add_le_add (add_le_add (add_le_add le_rfl hs) (add_le_add hcollar hcollar)) hk
    _ = functional (F k) (cube n 1) (w k) + (e + (e + e) + e) := by ac_rfl
    _ = _ := by rw [he]; rfl

end GClosure.Registry
