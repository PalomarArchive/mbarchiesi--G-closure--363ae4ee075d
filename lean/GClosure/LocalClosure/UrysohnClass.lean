module

public import GClosure.LocalClosure.Literature
public import GClosure.LocalClosure.StrongRecovery
public import GClosure.LocalClosure.GammaUrysohn
public import GClosure.LocalClosure.GammaBasics

@[expose] public section

/-!
# Urysohn property of `Γ`-convergence in the growth class, with strong recovery

* Section 1: elementary estimates for densities of `𝓕(α, p, U)`: finiteness of the energy
  (`integralFunctional_lt_top_of_inGrowthClassOn`), `L^p` bounds on gradients from the energy
  (`lintegral_matNorm_rpow_le`) and the resulting bound on `‖lpData‖`
  (`norm_lpData_le_of_energy_le`).
* Section 2: transfer lemmas for `StrongRecovery`.
* Section 3: the Urysohn property for densities in `𝓕(α, p, U)` when the recovery sequences of
  the subsequences converge strongly in `L^p`
  (`gammaConvergesOn_of_forall_subseq_strongRecovery`), and its packaging with the literature
  hypothesis `LocalizedGammaCompactnessStrong` (`gammaConvergesOn_of_forall_subseq_ae_eq`).

The lower growth bound together with the strong `L^p` convergence gives recovery sequences that
are bounded in `W^{1,p}(U)` uniformly in the subsequence; this is the hypothesis of the abstract
argument of `GammaUrysohn.lean` (`exists_recovery_of_forall_subseq`). Strong convergence of the
recovery sequence for the full sequence is obtained by adding the `L^p` distance to `u` to the
energies: the `Γ`-liminf inequality then forces this distance to vanish in the limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

/-! ## 1. Estimates in the growth class -/

section Estimates

variable {m n : ℕ} {p : ℝ≥0∞} {α₁ α₂ α₃ : ℝ} {U : Set (Vec n)}

/-- An `L^p` norm bound from a bound on `∫ |g|^p`. -/
theorem norm_toLp_le_of_lintegral_le {μ : Measure (Vec n)} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {g : Vec n → ℝ} (hg : MemLp g p μ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∫⁻ x, ENNReal.ofReal (|g x| ^ p.toReal) ∂μ ≤ ENNReal.ofReal M) :
    ‖hg.toLp g‖ ≤ M ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hg.aestronglyMeasurable]
  have heq : ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ = ∫⁻ x, ENNReal.ofReal (|g x| ^ p.toReal) ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  rw [heq]
  have h1 : (∫⁻ x, ENNReal.ofReal (|g x| ^ p.toReal) ∂μ) ^ (1 / p.toReal) ≤
      ENNReal.ofReal (M ^ (1 / p.toReal)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hM0 (by positivity)]
    exact ENNReal.rpow_le_rpow hM (by positivity)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

/-- The energy of a Sobolev map for a density of `𝓕(α, p, U)` is finite (`U` of finite
measure, `p < ∞`). -/
theorem integralFunctional_lt_top_of_inGrowthClassOn [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (hU : volume U ≠ ⊤) {f : Vec n → Mat m n → ℝ} (hf : InGrowthClassOn p α₁ α₂ α₃ U f)
    (u : SobolevPair m n U p) : integralFunctional f U u.val.2 < ⊤ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hP : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    simpa using this
  set K : ℝ≥0∞ := (m : ℝ≥0∞) ^ (p.toReal - 1) * (n : ℝ≥0∞) ^ (p.toReal - 1) with hK_def
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top m))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top n))
  have hfin : ∀ a i, ∫⁻ x in U, ‖u.val.2 x a i‖ₑ ^ p.toReal < ⊤ := fun a i =>
    lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top (u.property.2.1 a i).eLpNorm_lt_top
  have hmeas : ∀ a i, AEMeasurable (fun x => ‖u.val.2 x a i‖ₑ ^ p.toReal) (volume.restrict U) :=
    fun a i => (u.property.2.1 a i).aestronglyMeasurable.enorm.pow_const _
  calc integralFunctional f U u.val.2
      ≤ ∫⁻ x in U, ENNReal.ofReal α₃ * (1 + K * ∑ a, ∑ i, ‖u.val.2 x a i‖ₑ ^ p.toReal) := by
        refine lintegral_mono_ae (hf.2.mono fun x hx => ?_)
        refine (ENNReal.ofReal_le_ofReal (hx.2.2.2.2 (u.val.2 x)).2.2).trans ?_
        rw [ENNReal.ofReal_mul hx.2.2.1.le, ENNReal.ofReal_add zero_le_one
          (Real.rpow_nonneg (matNorm_nonneg _) _), ENNReal.ofReal_one,
          ← ENNReal.ofReal_rpow_of_nonneg (matNorm_nonneg _) (by linarith)]
        gcongr
        exact GClosure.Homogenization.Variational.ofReal_frobeniusNorm_rpow_le _ hP
    _ = ENNReal.ofReal α₃ *
          (volume U + K * ∑ a, ∑ i, ∫⁻ x in U, ‖u.val.2 x a i‖ₑ ^ p.toReal) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const_mul' _ _ hK]
        congr 2
        · simp
        · congr 1
          rw [lintegral_finsetSum' (f := fun a x => ∑ i, ‖u.val.2 x a i‖ₑ ^ p.toReal) _
            (fun a _ => Finset.aemeasurable_fun_sum _ fun i _ => hmeas a i)]
          refine Finset.sum_congr rfl fun a _ => ?_
          exact lintegral_finsetSum' (f := fun i x => ‖u.val.2 x a i‖ₑ ^ p.toReal) _
            fun i _ => hmeas a i
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hU.lt_top,
        ENNReal.mul_lt_top hK.lt_top (ENNReal.sum_lt_top.2 fun a _ =>
          ENNReal.sum_lt_top.2 fun i _ => hfin a i)⟩)

/-- **Coercivity**: the energy bounds `∫_U |∇v|^p`. -/
theorem lintegral_matNorm_rpow_le (hU : volume U ≠ ⊤) {g : Vec n → Mat m n → ℝ}
    (hg : InGrowthClassOn p α₁ α₂ α₃ U g) (G : Vec n → Mat m n) {C : ℝ} (hC : 0 ≤ C)
    (hGC : integralFunctional g U G ≤ ENNReal.ofReal C) :
    ∫⁻ x in U, ENNReal.ofReal (matNorm (G x) ^ p.toReal) ≤
      ENNReal.ofReal (max ((C + α₂ * (volume U).toReal) / α₁) 0) := by
  by_cases hμ : volume.restrict U = 0
  · rw [hμ, lintegral_zero_measure]; exact zero_le
  have : (ae (volume.restrict U)).NeBot := ae_neBot.mpr hμ
  obtain ⟨x₀, hx₀⟩ := hg.2.exists
  have hα₁ : 0 < α₁ := hx₀.1
  have hα₂ : 0 < α₂ := hx₀.2.1
  have hkey : ENNReal.ofReal α₁ * ∫⁻ x in U, ENNReal.ofReal (matNorm (G x) ^ p.toReal) ≤
      ENNReal.ofReal (C + α₂ * (volume U).toReal) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ x in U, ENNReal.ofReal α₁ * ENNReal.ofReal (matNorm (G x) ^ p.toReal)
        ≤ ∫⁻ x in U, (ENNReal.ofReal (g x (G x)) + ENNReal.ofReal α₂) := by
          refine lintegral_mono_ae (hg.2.mono fun x hx => ?_)
          rw [← ENNReal.ofReal_mul hα₁.le]
          refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
          linarith [(hx.2.2.2.2 (G x)).2.1]
      _ = integralFunctional g U G + ENNReal.ofReal α₂ * volume U := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]; rfl
      _ ≤ ENNReal.ofReal C + ENNReal.ofReal (α₂ * (volume U).toReal) := by
          rw [ENNReal.ofReal_mul hα₂.le, ENNReal.ofReal_toReal hU]; gcongr
      _ = _ := (ENNReal.ofReal_add hC (by positivity)).symm
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  rw [ENNReal.ofReal_div_of_pos hα₁,
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hα₁)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact hkey

/-- **Uniform bound in `W^{1,p}`**: a Sobolev pair `w` with energy at most `C` and with
`∫_U |w - u|^p ≤ 1` componentwise is bounded in norm by a constant depending only on `u`, `C`,
`α₁`, `α₂`, `|U|` and `p`. -/
theorem norm_lpData_le_of_energy_le [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (hU : volume U ≠ ⊤)
    {g : Vec n → Mat m n → ℝ} (hg : InGrowthClassOn p α₁ α₂ α₃ U g)
    (u w : SobolevPair m n U p) {C : ℝ} (hC : 0 ≤ C)
    (hE : integralFunctional g U w.val.2 ≤ ENNReal.ofReal C)
    (hD : ∀ a, ∫⁻ x in U, ENNReal.ofReal (|w.val.1 x a - u.val.1 x a| ^ p.toReal) ≤ 1) :
    ‖w.lpData‖ ≤ max (‖u.lpData‖ + 1)
      ((max ((C + α₂ * (volume U).toReal) / α₁) 0) ^ (1 / p.toReal)) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [Prod.norm_def]
  refine max_le_max ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have hsub := (w.property.1 a).sub (u.property.1 a)
    have h1 : ‖(w.lpData).1 a - (u.lpData).1 a‖ ≤ 1 := by
      have heq : (w.lpData).1 a - (u.lpData).1 a =
          hsub.toLp ((fun x => w.val.1 x a) - fun x => u.val.1 x a) :=
        (MemLp.toLp_sub (w.property.1 a) (u.property.1 a)).symm
      rw [heq]
      have := norm_toLp_le_of_lintegral_le hp_top hsub zero_le_one
        (by simpa only [Pi.sub_apply, ENNReal.ofReal_one] using hD a)
      simpa using this
    have h2 : ‖(u.lpData).1 a‖ ≤ ‖u.lpData‖ :=
      (norm_le_pi_norm (u.lpData).1 a).trans (norm_fst_le _)
    calc ‖(w.lpData).1 a‖ ≤ ‖(u.lpData).1 a‖ + ‖(w.lpData).1 a - (u.lpData).1 a‖ :=
          norm_le_insert' _ _
      _ ≤ ‖u.lpData‖ + 1 := add_le_add h2 h1
  · have hgrad := lintegral_matNorm_rpow_le hU hg w.val.2 hC hE
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine norm_toLp_le_of_lintegral_le hp_top (w.property.2.1 a i) (le_max_right _ _) ?_
    refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) hgrad
    exact Real.rpow_le_rpow (abs_nonneg _)
      (GClosure.Homogenization.Variational.abs_entry_le_frobeniusNorm (w.val.2 x) a i) hr.le

end Estimates

/-- If `limsup (G + D) ≤ c ≤ liminf G` with `c` finite, then `D → 0`. -/
theorem tendsto_zero_of_limsup_add_le {G D : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h1 : limsup (fun k => G k + D k) atTop ≤ c) (h2 : c ≤ liminf G atTop) :
    Tendsto D atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with hεt | hεt
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  have hδ : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  have hδt : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεt two_ne_zero
  have hA : ∀ᶠ k in atTop, G k + D k < c + ε / 2 :=
    eventually_lt_of_limsup_lt (h1.trans_lt (ENNReal.lt_add_right hc hδ))
  have hB : ∀ᶠ k in atTop, c ≤ G k + ε / 2 := by
    rcases eq_or_ne c 0 with hc0 | hc0
    · exact Eventually.of_forall fun _ => hc0 ▸ zero_le
    have : c - ε / 2 < liminf G atTop := (ENNReal.sub_lt_self hc hc0 hδ).trans_le h2
    filter_upwards [eventually_lt_of_lt_liminf this] with k hk
    exact tsub_le_iff_right.mp hk.le
  filter_upwards [hA, hB] with k hk1 hk2
  have hG : G k ≠ ⊤ := ne_top_of_lt ((le_self_add).trans_lt
    (hk1.trans (ENNReal.add_lt_top.2 ⟨hc.lt_top, hδt.lt_top⟩)))
  have : G k + D k < G k + ε := by
    calc G k + D k < c + ε / 2 := hk1
      _ ≤ G k + ε / 2 + ε / 2 := by gcongr
      _ = G k + ε := by rw [add_assoc, ENNReal.add_halves]
  exact ((ENNReal.add_lt_add_iff_left hG).mp this).le

/-! ## 2. Transfer lemmas for `StrongRecovery` -/

section Transfer

variable {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec n)}

/-- The limit density of a strong recovery property may be replaced by a density that agrees
with it almost everywhere on `U`. -/
theorem StrongRecovery.congr_limit {fSeq : ℕ → Vec n → Mat m n → ℝ}
    {f g : Vec n → Mat m n → ℝ} (hfg : ∀ᵐ x ∂volume.restrict U, ∀ ξ, f x ξ = g x ξ)
    (h : StrongRecovery p U fSeq f) : StrongRecovery p U fSeq g := by
  intro u
  obtain ⟨v, hv, hs, hle⟩ := h u
  exact ⟨v, hv, hs, by rwa [← integralFunctional_congr_ae hfg]⟩

/-- Strong recovery passes to subsequences. -/
theorem StrongRecovery.subseq {fSeq : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (h : StrongRecovery p U fSeq f) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    StrongRecovery p U (fun k => fSeq (σ k)) f := by
  intro u
  obtain ⟨v, hv, hs, hle⟩ := h u
  refine ⟨fun k => v (σ k), hv.comp hσ.tendsto_atTop, fun a => (hs a).comp hσ.tendsto_atTop, ?_⟩
  refine le_trans ?_ hle
  exact Tendsto.limsup_comp_le_limsup
    (u := fun k => integralFunctional (fSeq k) U (v k).val.2) hσ.tendsto_atTop

/-- Strong recovery only depends on the functionals of the sequence. -/
theorem StrongRecovery.congr {fSeq gSeq : ℕ → Vec n → Mat m n → ℝ} {f : Vec n → Mat m n → ℝ}
    (hE : ∀ k G, integralFunctional (gSeq k) U G = integralFunctional (fSeq k) U G)
    (h : StrongRecovery p U fSeq f) : StrongRecovery p U gSeq f := by
  intro u
  obtain ⟨v, hv, hs, hle⟩ := h u
  refine ⟨v, hv, hs, ?_⟩
  simpa only [hE] using hle

/-- If `limsup_k F_k(u) ≤ F(u)` for every `u`, constant sequences are strong recovery
sequences. -/
theorem strongRecovery_of_limsup_le (hp_top : p ≠ ⊤) {fSeq : ℕ → Vec n → Mat m n → ℝ}
    {f : Vec n → Mat m n → ℝ}
    (h : ∀ u : SobolevPair m n U p,
      limsup (fun k => integralFunctional (fSeq k) U u.val.2) atTop ≤
        integralFunctional f U u.val.2) :
    StrongRecovery p U fSeq f := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  intro u
  refine ⟨fun _ => u, tendsto_const_nhds, fun a => ?_, h u⟩
  simp [Real.zero_rpow hr.ne']

/-- A constant sequence of densities has the strong recovery property towards itself. -/
theorem strongRecovery_const (hp_top : p ≠ ⊤) (f : Vec n → Mat m n → ℝ) :
    StrongRecovery p U (fun _ => f) f :=
  strongRecovery_of_limsup_le hp_top fun _ => by rw [limsup_const]

end Transfer

/-! ## 3. Urysohn property in the growth class -/

/-- **Urysohn property of `Γ`-convergence in `𝓕(α, p, U)` with strong recovery**,
`1 < p < ∞`, `U` bounded. If every subsequence of `fSeq` has a further subsequence that
`Γ`-converges to `f` on `U` with recovery sequences converging strongly in `L^p(U)`, then the whole
sequence `Γ`-converges to `f` on `U`, again with strongly converging recovery sequences.

(The lower growth bound and the strong convergence bound the recovery sequences of the
subsequences in `W^{1,p}(U)` uniformly; the abstract argument `exists_recovery_of_forall_subseq`
is applied to the energies augmented by the `L^p` distance to `u`.) -/
theorem gammaConvergesOn_of_forall_subseq_strongRecovery {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ} {U : Set (Vec n)}
    (hUb : Bornology.IsBounded U)
    {fSeq : ℕ → Vec n → Mat m n → ℝ} (hf : ∀ k, InGrowthClassOn p α₁ α₂ α₃ U (fSeq k))
    {f : Vec n → Mat m n → ℝ} (hfc : InGrowthClassOn p α₁ α₂ α₃ U f)
    (hsub : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      GammaConvergesOn p U (fun k => fSeq (σ (τ k))) f ∧
      StrongRecovery p U (fun k => fSeq (σ (τ k))) f) :
    GammaConvergesOn p U fSeq f ∧ StrongRecovery p U fSeq f := by
  have hp_top' : p ≠ ⊤ := hp_top.ne
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hliminf := gammaLiminf_of_forall_subseq (p := p) (U := U) (fSeq := fSeq) (f := f)
    (fun σ hσ => (hsub σ hσ).imp fun τ h => ⟨h.1, h.2.1⟩)
  have key : StrongRecovery p U fSeq f := by
    intro u
    set c := integralFunctional f U u.val.2 with hc_def
    have hc : c ≠ ⊤ := (integralFunctional_lt_top_of_inGrowthClassOn hp_top' hU hfc u).ne
    let D : SobolevPair m n U p → ℝ≥0∞ := fun x =>
      ∑ a, ∫⁻ y in U, ENNReal.ofReal (|x.val.1 y a - u.val.1 y a| ^ p.toReal)
    set C : ℝ := c.toReal + 1 with hC_def
    have hC0 : 0 ≤ C := by positivity
    have hcC : c + 1 = ENNReal.ofReal C := by
      rw [hC_def, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hc,
        ENNReal.ofReal_one]
    set R : ℝ := max (‖u.lpData‖ + 1)
      ((max ((C + α₂ * (volume U).toReal) / α₁) 0) ^ (1 / p.toReal)) with hR_def
    have hR : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∃ w : ℕ → SobolevPair m n U p,
        Tendsto (fun k => toWeakSpace ℝ (SobolevLpData m n U p) (w k).lpData) atTop
          (𝓝 (toWeakSpace ℝ (SobolevLpData m n U p) u.lpData)) ∧
        (∀ k, ‖(w k).lpData‖ ≤ R) ∧
        limsup (fun k => integralFunctional (fSeq (σ (τ k))) U (w k).val.2 + D (w k)) atTop
          ≤ c := by
      intro σ hσ
      obtain ⟨τ, hτ, -, hrec⟩ := hsub σ hσ
      obtain ⟨w, hw, hstr, hlim⟩ := hrec u
      have hev1 : ∀ᶠ k in atTop,
          integralFunctional (fSeq (σ (τ k))) U (w k).val.2 < c + 1 :=
        eventually_lt_of_limsup_lt (hlim.trans_lt (ENNReal.lt_add_right hc one_ne_zero))
      have hev2 : ∀ᶠ k in atTop, ∀ a,
          ∫⁻ y in U, ENNReal.ofReal (|(w k).val.1 y a - u.val.1 y a| ^ p.toReal) ≤ 1 :=
        Filter.eventually_all.2 fun a => (hstr a).eventually (ge_mem_nhds zero_lt_one)
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hev1.and hev2)
      have hshift : StrictMono fun k : ℕ => k + K := strictMono_id.add_const K
      refine ⟨fun k => τ (k + K), hτ.comp hshift, fun k => w (k + K),
        hw.comp (tendsto_add_atTop_nat K), fun k => ?_, ?_⟩
      · have hk := hK (k + K) (Nat.le_add_left K k)
        exact norm_lpData_le_of_energy_le hp_top' hU (hf (σ (τ (k + K)))) u (w (k + K)) hC0
          (hcC ▸ hk.1.le) hk.2
      · have hD0 : Tendsto (fun k => D (w k)) atTop (𝓝 0) := by
          have := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun a _ => hstr a
          simpa [D] using this
        calc limsup (fun k => integralFunctional (fSeq (σ (τ (k + K)))) U (w (k + K)).val.2 +
                D (w (k + K))) atTop
            ≤ limsup (fun k => integralFunctional (fSeq (σ (τ k))) U (w k).val.2 +
                D (w k)) atTop :=
              Tendsto.limsup_comp_le_limsup
                (u := fun k => integralFunctional (fSeq (σ (τ k))) U (w k).val.2 + D (w k))
                (tendsto_add_atTop_nat K)
          _ = limsup (fun k => integralFunctional (fSeq (σ (τ k))) U (w k).val.2) atTop :=
              ENNReal.limsup_add_of_right_tendsto_zero hD0 _
          _ ≤ c := hlim
    have := separableSpace_strongDual_sobolevLpData (m := m) hp hp_top' hUb
    obtain ⟨v, hv, -, hlim⟩ := exists_recovery_of_forall_subseq
      (TopologicalSpace.denseRange_denseSeq (StrongDual ℝ (SobolevLpData m n U p)))
      (fun x : SobolevPair m n U p => x.lpData)
      (fun k x => integralFunctional (fSeq k) U x.val.2 + D x) u c R hR
    have hlow : c ≤ liminf (fun k => integralFunctional (fSeq k) U (v k).val.2) atTop :=
      hliminf u v id strictMono_id hv
    have hDv : Tendsto (fun k => D (v k)) atTop (𝓝 0) :=
      tendsto_zero_of_limsup_add_le hc hlim hlow
    refine ⟨v, hv, fun a => ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDv
        (fun k => zero_le) (fun k => ?_)
      exact Finset.single_le_sum
        (f := fun a => ∫⁻ y in U, ENNReal.ofReal (|(v k).val.1 y a - u.val.1 y a| ^ p.toReal))
        (fun _ _ => zero_le) (Finset.mem_univ a)
    · exact (limsup_le_limsup (Eventually.of_forall fun k => le_self_add)).trans hlim
  exact ⟨⟨hliminf, fun u => (key u).imp fun v h => ⟨h.1, h.2.2⟩⟩, key⟩

/-- **Identification of the `Γ`-limit through subsequences** (relative to the literature
hypothesis `LocalizedGammaCompactnessStrong`). If every localized `Γ`-limit on `Ω` of a
subsequence of `fSeq` agrees almost everywhere on `Ω` with `g`, then the whole sequence
`Γ`-converges to `g`, with strongly converging recovery sequences, on every open `A ⊆ Ω`. -/
theorem gammaConvergesOn_of_forall_subseq_ae_eq {m n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ⊤) {α₁ α₂ α₃ : ℝ}
    (hcomp : LocalizedGammaCompactnessStrong m n p α₁ α₂ α₃)
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {fSeq : ℕ → Vec n → Mat m n → ℝ} (hf : ∀ k, InGrowthClassOn p α₁ α₂ α₃ Ω (fSeq k))
    {g : Vec n → Mat m n → ℝ} (hg : InGrowthClassOn p α₁ α₂ α₃ Ω g)
    (hid : ∀ (σ τ : ℕ → ℕ) (f' : Vec n → Mat m n → ℝ), StrictMono σ → StrictMono τ →
      InGrowthClassOn p α₁ α₂ α₃ Ω f' →
      (∀ A, IsOpen A → A ⊆ Ω → GammaConvergesOn p A (fun k => fSeq (σ (τ k))) f') →
      ∀ᵐ x ∂volume.restrict Ω, ∀ ξ, f' x ξ = g x ξ) :
    ∀ A, IsOpen A → A ⊆ Ω → GammaConvergesOn p A fSeq g ∧ StrongRecovery p A fSeq g := by
  intro A hA hAΩ
  refine gammaConvergesOn_of_forall_subseq_strongRecovery hp hp_top (hΩb.subset hAΩ)
    (fun k => (hf k).mono hAΩ) (hg.mono hAΩ) fun σ hσ => ?_
  obtain ⟨τ, f', hτ, hf', hΓ⟩ := hcomp hp hp_top Ω hΩ hΩb (fun k => fSeq (σ k)) (fun k => hf (σ k))
  have hae := hid σ τ f' hσ hτ hf' fun B hB hBΩ => (hΓ B hB hBΩ).1
  have hae' := ae_restrict_of_subset hAΩ hae
  exact ⟨τ, hτ, (hΓ A hA hAΩ).1.congr_limit hae', (hΓ A hA hAΩ).2.congr_limit hae'⟩

end GClosure.Registry
