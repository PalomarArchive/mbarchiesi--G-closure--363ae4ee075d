module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Diagonal selection on bounded sets

The metric tests `T` need only detect convergence on norm-bounded sequences.
On each fixed ball, sequential compactness makes the lower comparison uniform.
For the upper comparison one needs a common bound for recoveries of points
with bounded norm and bounded energy. A single recovery at a nearby point
then rules out a sequence of counterexamples.
-/

open Filter Topology
open scoped ENNReal

namespace GClosure.Registry

section

variable {X Y : Type*} [MetricSpace Y] {T : X → Y} {N : X → ℝ}
  {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞}

private theorem uniform_lower_comparison
    (compact : ∀ (x : ℕ → X) (r : ℝ), (∀ k, N (x k) ≤ r) →
      ∃ (τ : ℕ → ℕ) (u : X), StrictMono τ ∧ N u ≤ r ∧
        Tendsto (fun k => T (x (τ k))) atTop (𝓝 (T u)))
    (fin : ∀ u, G u ≠ ⊤)
    (low : ∀ (x : ℕ → X) (u : X) (σ : ℕ → ℕ), StrictMono σ →
      (∃ r, ∀ k, N (x k) ≤ r) → Tendsto (fun k => T (x k)) atTop (𝓝 (T u)) →
      G u ≤ liminf (fun k => F (σ k) (x k)) atTop)
    (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, N x ≤ r → ∃ y, N y ≤ r ∧ dist (T x) (T y) ≤ ε ∧
      G y ≤ F j x + ENNReal.ofReal ε := by
  by_contra h
  obtain ⟨σ, hσ, bad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  simp only [not_forall] at bad
  choose x hx hb using bad
  obtain ⟨τ, y, hτ, hy, ht⟩ := compact x r hx
  obtain ⟨c, φ, hφ, hc⟩ := CompactSpace.tendsto_subseq (fun k => F (σ (τ k)) (x (τ k)))
  have hc' : G y ≤ c := by
    rw [← hc.liminf_eq]
    exact low _ y _ (hσ.comp (hτ.comp hφ)) ⟨r, fun k => hx (τ (φ k))⟩
      (ht.comp hφ.tendsto_atTop)
  have he : G y < c + ENNReal.ofReal ε :=
    (ENNReal.lt_add_right (fin y) (ENNReal.ofReal_pos.mpr hε).ne').trans_le
      (add_le_add_left hc' _)
  obtain ⟨k, hk, hk'⟩ := ((hφ.tendsto_atTop.eventually (Metric.tendsto_nhds.mp ht ε hε)).and
    ((hc.add_const (ENNReal.ofReal ε)).eventually (lt_mem_nhds he))).exists
  exact hb (τ (φ k)) ⟨y, hy, hk.le, hk'.le⟩

private theorem uniform_upper_comparison
    (compact : ∀ (x : ℕ → X) (r : ℝ), (∀ k, N (x k) ≤ r) →
      ∃ (τ : ℕ → ℕ) (u : X), StrictMono τ ∧ N u ≤ r ∧
        Tendsto (fun k => T (x (τ k))) atTop (𝓝 (T u)))
    (r : ℕ) (R : ℝ)
    (recov : ∀ y, N y ≤ r → G y ≤ r → ∃ v : ℕ → X,
      (∀ᶠ k in atTop, N (v k) ≤ R) ∧ Tendsto (fun k => T (v k)) atTop (𝓝 (T y)) ∧
      limsup (fun k => F k (v k)) atTop ≤ G y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y, N y ≤ r → G y ≤ r → ∃ x, N x ≤ R ∧ dist (T y) (T x) ≤ ε ∧
      F j x ≤ G y + ENNReal.ofReal ε := by
  by_contra h
  obtain ⟨σ, hσ, bad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  simp only [not_forall] at bad
  choose y hy hg hb using bad
  obtain ⟨τ, u, hτ, -, ht⟩ := compact y r hy
  obtain ⟨c, φ, hφ, hc⟩ := CompactSpace.tendsto_subseq (fun k => G (y (τ k)))
  have hc' : c ≤ r := le_of_tendsto hc (.of_forall fun k => hg (τ (φ k)))
  have he : c < c + ENNReal.ofReal ε :=
    ENNReal.lt_add_right (ne_top_of_le_ne_top (by simp) hc') (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨b, hb₁, hb₂⟩ := exists_between he
  obtain ⟨k₀, hk₀, hk₀'⟩ := ((hφ.tendsto_atTop.eventually (Metric.tendsto_nhds.mp ht ε hε)).and
    (hc.eventually (gt_mem_nhds hb₁))).exists
  let i := τ (φ k₀)
  obtain ⟨v, hN, hv, hlim⟩ := recov (y i) (hy i) (hg i)
  have hs := (hσ.comp (hτ.comp hφ)).tendsto_atTop
  have hd : dist (T u) (T (y i)) < ε := by rw [dist_comm]; exact hk₀
  have ha : ∀ᶠ k in atTop, F k (v k) < b :=
    eventually_lt_of_limsup_lt (hlim.trans_lt hk₀')
  obtain ⟨k, h1, h2, h3, h4⟩ := ((hs.eventually hN).and ((hs.eventually ha).and
    ((((ht.comp hφ.tendsto_atTop).dist (hv.comp hs)).eventually (gt_mem_nhds hd)).and
      ((hc.add_const (ENNReal.ofReal ε)).eventually (lt_mem_nhds hb₂))))).exists
  exact hb (τ (φ k)) ⟨_, h1, h3.le, (h2.trans h4).le⟩

/-- Transfer a sequence of comparison points to a new sequence. The comparisons
only need to hold eventually. The errors in the tests and the energy both vanish. -/
private theorem follow_comparisons {x : ℕ → X} {u : X} {A : ℕ → ℝ≥0∞}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {R : ℝ}
    (ht : Tendsto (fun k => T (x k)) atTop (𝓝 (T u)))
    (hev : ∀ᶠ k in atTop, ∃ y, N y ≤ R ∧ dist (T (x k)) (T y) ≤ ε k ∧
      F k y ≤ A k + ENNReal.ofReal (ε k)) :
    ∃ y : ℕ → X, (∃ r, ∀ k, N (y k) ≤ r) ∧ Tendsto (fun k => T (y k)) atTop (𝓝 (T u)) ∧
      (∀ᶠ k in atTop, F k (y k) ≤ A k + ENNReal.ofReal (ε k)) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  let y (k : ℕ) := if hk : K ≤ k then (hK k hk).choose else u
  have good (k : ℕ) (hk : K ≤ k) :
      N (y k) ≤ R ∧ dist (T (x k)) (T (y k)) ≤ ε k ∧
        F k (y k) ≤ A k + ENNReal.ofReal (ε k) := by
    simpa only [y, dite_eq_left hk] using (hK k hk).choose_spec
  refine ⟨y, ⟨max R (N u), fun k => ?_⟩, ht.congr_dist ?_, ?_⟩
  · by_cases hk : K ≤ k
    · exact le_max_of_le_left (good k hk).1
    · simpa only [y, dite_eq_right hk] using le_max_right R (N u)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
      (.of_forall fun _ => dist_nonneg)
      ((eventually_ge_atTop K).mono fun k hk => (good k hk).2.1)
  · exact (eventually_ge_atTop K).mono fun k hk => (good k hk).2.2

/-- Diagonal stability for sequential Γ-convergence. The size function `N` controls
the sets on which convergence is detected by `T`. Recoveries are required to be
uniformly bounded in each fixed norm and energy range, across all rows. -/
theorem exists_gamma_diagonal_threshold
    (T : X → Y) (N : X → ℝ) (F : ℕ → ℕ → X → ℝ≥0∞) (G : ℕ → X → ℝ≥0∞) (H : X → ℝ≥0∞)
    (compact : ∀ (x : ℕ → X) (r : ℝ), (∀ k, N (x k) ≤ r) →
      ∃ (τ : ℕ → ℕ) (u : X), StrictMono τ ∧ N u ≤ r ∧
        Tendsto (fun k => T (x (τ k))) atTop (𝓝 (T u)))
    (gfin : ∀ l u, G l u ≠ ⊤) (hfin : ∀ u, H u ≠ ⊤)
    (low : ∀ l (x : ℕ → X) (u : X) (σ : ℕ → ℕ), StrictMono σ →
      (∃ r, ∀ k, N (x k) ≤ r) → Tendsto (fun k => T (x k)) atTop (𝓝 (T u)) →
      G l u ≤ liminf (fun k => F l (σ k) (x k)) atTop)
    (recov : ∀ r : ℕ, ∃ R : ℝ, ∀ l y, N y ≤ r → G l y ≤ r → ∃ v : ℕ → X,
      (∀ᶠ k in atTop, N (v k) ≤ R) ∧ Tendsto (fun k => T (v k)) atTop (𝓝 (T y)) ∧
      limsup (fun k => F l k (v k)) atTop ≤ G l y)
    (glow : ∀ (x : ℕ → X) (u : X) (σ : ℕ → ℕ), StrictMono σ →
      (∃ r, ∀ k, N (x k) ≤ r) → Tendsto (fun k => T (x k)) atTop (𝓝 (T u)) →
      H u ≤ liminf (fun k => G (σ k) (x k)) atTop)
    (grec : ∀ u, ∃ v : ℕ → X, (∃ r, ∀ k, N (v k) ≤ r) ∧
      Tendsto (fun k => T (v k)) atTop (𝓝 (T u)) ∧ limsup (fun k => G k (v k)) atTop ≤ H u) :
    ∃ J : ℕ → ℕ, ∀ j : ℕ → ℕ, (∀ᶠ l in atTop, J l ≤ j l) →
      (∀ (x : ℕ → X) (u : X) (σ : ℕ → ℕ), StrictMono σ →
        (∃ r, ∀ k, N (x k) ≤ r) → Tendsto (fun k => T (x k)) atTop (𝓝 (T u)) →
        H u ≤ liminf (fun k => F (σ k) (j (σ k)) (x k)) atTop) ∧
      (∀ u, ∃ v : ℕ → X, (∃ r, ∀ k, N (v k) ≤ r) ∧
        Tendsto (fun k => T (v k)) atTop (𝓝 (T u)) ∧
        limsup (fun k => F k (j k) (v k)) atTop ≤ H u) := by
  let ε (l : ℕ) : ℝ := 1 / (l + 1 : ℝ)
  have he (l : ℕ) : 0 < ε l := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto (fun k => ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
  choose R hR using recov
  -- In row l, impose both comparisons for the finitely many radii 0,...,l.
  choose K hK using fun l (r : ℕ) => eventually_atTop.mp
    ((uniform_lower_comparison compact (gfin l) (low l) r (he l)).and
      (uniform_upper_comparison compact r (R r) (hR r l) (he l)))
  refine ⟨fun l => (Finset.range (l + 1)).sup (K l), fun j hj => ?_⟩
  have ev (r : ℕ) : ∀ᶠ l in atTop, K l r ≤ j l := by
    filter_upwards [hj, eventually_ge_atTop r] with l hjl hrl
    exact (Finset.le_sup (f := K l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hrl))).trans hjl
  constructor
  · rintro x u σ hσ ⟨B, hB⟩ hx
    obtain ⟨r, hr⟩ := exists_nat_ge B
    let A (k : ℕ) := F (σ k) (j (σ k)) (x k)
    obtain ⟨y, hy, hty, hcost⟩ := follow_comparisons (N := N) (R := r) (A := A)
      (F := fun k => G (σ k)) (ht.comp hσ.tendsto_atTop) hx
      ((hσ.tendsto_atTop.eventually (ev r)).mono fun k hk =>
        (hK (σ k) r _ hk).1 (x k) ((hB k).trans hr))
    exact (glow y u σ hσ hy hty).trans ((liminf_le_liminf hcost).trans_eq
      (ENNReal.liminf_add_of_right_tendsto_zero (ht'.comp hσ.tendsto_atTop) A))
  · intro u
    obtain ⟨x, ⟨B, hB⟩, hx, hc⟩ := grec u
    obtain ⟨r, hr, hru⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).and
      (ENNReal.tendsto_nat_nhds_top.eventually (lt_mem_nhds (lt_top_iff_ne_top.mpr (hfin u))))).exists
    let A (k : ℕ) := G k (x k)
    have hA : ∀ᶠ k in atTop, A k < r := eventually_lt_of_limsup_lt (hc.trans_lt hru)
    obtain ⟨y, hy, hty, hcost⟩ := follow_comparisons (N := N) (R := R r) (A := A)
      (F := fun k => F k (j k)) ht hx
      (((ev r).and hA).mono fun k hk =>
        (hK k r _ hk.1).2 (x k) ((hB k).trans hr) hk.2.le)
    exact ⟨y, hy, hty, (limsup_le_limsup hcost).trans
      ((ENNReal.limsup_add_of_right_tendsto_zero ht' A).trans_le hc)⟩

end
end GClosure.Registry
