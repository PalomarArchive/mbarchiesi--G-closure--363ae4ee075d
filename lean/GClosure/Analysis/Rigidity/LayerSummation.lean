module

public import GClosure.Analysis.Rigidity.LayerIntegral

@[expose] public section

/-! # Summation of the dyadic boundary estimates -/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace GClosure.Analysis.Rigidity.Layers

/-- The factor 9/10 absorbs the contributions transported to deeper layers.
The five terms in B account for the range of radii from s/2 to 16s. -/
private def potential (A B : ℝ → ℝ) (K s : ℝ) :=
  A s - (9/10)*A (4*s) - K*(B (s/2) + B s + B (2*s) + B (4*s) + B (8*s))

private theorem sum_bound (A B : ℝ → ℝ) (K D T : ℝ) (hk : 0 ≤ K)
    (hbase : A (1/128) ≤ D*T)
    (ha : ∀ s, 0 < s → s ≤ 1/128 → 0 ≤ A (4*s) ∧ A (4*s) ≤ A s)
    (hb : ∀ s, 0 < s → s ≤ 1 → 0 ≤ B s ∧ B s ≤ T)
    (hstep : ∀ s, 0 < s → s ≤ 1/128 →
        A s - A (2*s) ≤ (9/10)*(A (4*s) - A (8*s)) + K*(B (s/2) - B (16*s))) (n : ℕ) :
    A (scale n) ≤ 10*(D+5*K)*T := by
  have limits (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1/128) :
      0 ≤ K*(B (s/2) + B s + B (2*s) + B (4*s) + B (8*s)) ∧
        K*(B (s/2) + B s + B (2*s) + B (4*s) + B (8*s)) ≤ K*(5*T) := by
    have h₀ := hb (s/2) (by linarith) (by linarith)
    have h₁ := hb s hs (by linarith)
    have h₂ := hb (2*s) (by linarith) (by linarith)
    have h₃ := hb (4*s) (by linarith) (by linarith)
    have h₄ := hb (8*s) (by linarith) (by linarith)
    exact ⟨mul_nonneg hk (by linarith), mul_le_mul_of_nonneg_left (by linarith) hk⟩
  have hp (k : ℕ) : potential A B K (scale k) ≤ D*T := by
    induction k with
    | zero =>
      have h := (limits (1/128) (by norm_num) le_rfl).1
      have h' := (ha (1/128) (by norm_num) le_rfl).1
      rw [show scale 0 = 1/128 by simp [scale], potential]
      linarith
    | succ k ih =>
      apply le_trans _ ih
      rw [← twice_scale k]
      generalize hs : scale (k+1) = s
      have H := hstep s (hs ▸ scale_pos (k+1)) (hs ▸ scale_le (k+1))
      unfold potential
      rw [show 4*(2*s)=8*s by ring, show 2*s/2=s by ring, show 2*(2*s)=4*s by ring,
        show 8*(2*s)=16*s by ring]
      linarith
  have H := hp n
  unfold potential at H
  linarith only [H, (ha _ (scale_pos n) (scale_le n)).2, (limits _ (scale_pos n) (scale_le n)).2]

variable {V : Set ℂ} {o : ℂ} {R K D : ℝ} {F G : ℂ → ℝ}

theorem sum_layers (hV : IsOpen V) (hc : Convex ℝ V) (hi : ball o R ⊆ V) (hr : 0 < R)
    (hF : IntegrableOn F V) (hG : IntegrableOn G V)
    (hnF : ∀ z, 0 ≤ F z) (hnG : ∀ z, 0 ≤ G z) (hk : 0 ≤ K)
    (hbase : (∫ x in inside V o (1/128), F x) ≤ D * ∫ x in V, G x)
    (hstep : ∀ s : ℝ, 0 < s → s ≤ 1/128 →
      (∫ x in layer V o s, F x) ≤ (9/10)*(∫ x in layer V o (4*s), F x) +
        K * ∫ x in inside V o (s/2) \ inside V o (16*s), G x) :
    (∫ x in V, F x) ≤ 10*(D + 5*K) * ∫ x in V, G x := by
  let sets := fun n => inside V o (scale n)
  have he : (⋃ n, sets n) = V := exhaust hc hi hr hV
  have hmo : Monotone sets := by
    refine monotone_nat_of_le_succ fun n => nested hc hi hr (scale_pos (n+1)).le
      (show scale (n+1) ≤ scale n by linarith [twice_scale n, scale_pos (n+1)])
      (by linarith [scale_le n])
  have ht := tendsto_setIntegral_of_monotone
    (fun n => (inside_open hV o (show scale n < 1 by linarith [scale_le n])).measurableSet)
    hmo (show IntegrableOn F (⋃ n, sets n) by rwa [he])
  rw [he] at ht
  apply le_of_tendsto ht
  refine Eventually.of_forall fun n => sum_bound (fun s => ∫ x in inside V o s, F x)
    (fun s => ∫ x in inside V o s, G x) K D (∫ x in V, G x) hk hbase ?_ ?_ ?_ n
  · intro s hs hs'
    exact ⟨integral_nonneg hnF, mono (hF.mono_set (inside_sub hc hi hr hs.le (by linarith)))
      hnF (nested hc hi hr hs.le (by linarith) (by linarith))⟩
  · intro s hs hs'
    exact ⟨integral_nonneg hnG, mono hG hnG (inside_sub hc hi hr hs.le hs')⟩
  · intro s hs hs'
    have h := hstep s hs hs'
    unfold layer at h
    rw [show 2*(4*s)=8*s by ring,
      setIntegral_sdiff (inside_open hV o (show 2*s < 1 by linarith)).measurableSet
        (hF.mono_set (inside_sub hc hi hr hs.le (by linarith)))
        (nested hc hi hr hs.le (by linarith) (by linarith)),
      setIntegral_sdiff (inside_open hV o (show 8*s < 1 by linarith)).measurableSet
        (hF.mono_set (inside_sub hc hi hr (by linarith : 0 ≤ 4*s) (by linarith)))
        (nested hc hi hr (by linarith) (by linarith) (by linarith)),
      setIntegral_sdiff (inside_open hV o (show 16*s < 1 by linarith)).measurableSet
        (hG.mono_set (inside_sub hc hi hr (by linarith : 0 ≤ s/2) (by linarith)))
        (nested hc hi hr (by linarith) (by linarith) (by linarith))] at h
    exact h

end GClosure.Analysis.Rigidity.Layers

