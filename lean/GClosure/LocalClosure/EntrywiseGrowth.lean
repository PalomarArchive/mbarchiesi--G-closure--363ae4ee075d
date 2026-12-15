module

public import GClosure.LocalClosure.LiteratureLocal
public import GClosure.LocalClosure.MidpointGrowth
public import Mathlib.Data.Matrix.Basis

@[expose] public section

/-!
# Lipschitz estimates from midpoint inequalities along matrix entries

The scalar growth estimate bounds each increment obtained by replacing one entry.
Summing these bounds over the entries gives the estimate in the Frobenius norm.
-/

open scoped BigOperators ENNReal NNReal

namespace GClosure.Registry

open GClosure.Foundations

variable {m n : ℕ}

private lemma matNorm_sq_eq_sum_entries (A : Mat m n) :
    matNorm A ^ 2 = ∑ k : Fin m × Fin n, (A k.1 k.2) ^ 2 := by
  rw [Fintype.sum_prod_type, matNorm_sq]

private lemma abs_entry_le_matNorm (A : Mat m n) (k : Fin m × Fin n) :
    |A k.1 k.2| ≤ matNorm A := by
  apply abs_le_of_sq_le_sq _ (matNorm_nonneg A)
  rw [matNorm_sq_eq_sum_entries]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (A j.1 j.2)) (Finset.mem_univ k)

private noncomputable def matrixEuclidean (A : Mat m n) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 (fun k => A k.1 k.2)

private lemma matNorm_eq_euclidean (A : Mat m n) : matNorm A = ‖matrixEuclidean A‖ := by
  rw [EuclideanSpace.norm_eq, matNorm, Fintype.sum_prod_type]
  simp [matrixEuclidean, Real.norm_eq_abs, sq_abs]

private lemma matNorm_add_bound (A B : Mat m n) : matNorm (A + B) ≤ matNorm A + matNorm B := by
  simp only [matNorm_eq_euclidean]
  exact norm_add_le (matrixEuclidean A) (matrixEuclidean B)

private lemma matNorm_single_eq (k : Fin m × Fin n) (t : ℝ) :
    matNorm (Matrix.single k.1 k.2 t) = |t| := by
  have hs : matNorm (Matrix.single k.1 k.2 t) ^ 2 = t ^ 2 := by
    rw [matNorm_sq_eq_sum_entries, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      have hne : ¬ (k.1 = j.1 ∧ k.2 = j.2) := fun h => hj (Prod.ext h.1.symm h.2.symm)
      simp [hne]
    · simp
  simpa only [Real.sqrt_sq (matNorm_nonneg _), Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hs

private lemma matNorm_sub_comm (A B : Mat m n) : matNorm (A - B) = matNorm (B - A) := by
  unfold matNorm
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.sub_apply]
  ring

/-- Replace the entries of `η` indexed by `S` with the corresponding entries of `ξ`. -/
private def replaceEntries (ξ η : Mat m n) (S : Finset (Fin m × Fin n)) : Mat m n :=
  Matrix.of fun a i => if (a, i) ∈ S then ξ a i else η a i

private lemma replaceEntries_insert (ξ η : Mat m n) (S : Finset (Fin m × Fin n))
    (k : Fin m × Fin n) (hk : k ∉ S) :
    replaceEntries ξ η (insert k S) =
      replaceEntries ξ η S + Matrix.single k.1 k.2 (ξ k.1 k.2 - η k.1 k.2) := by
  ext a i
  by_cases heq : k = (a, i)
  · subst k
    simp [replaceEntries, hk, Matrix.add_apply]
  · have hne : ¬ (k.1 = a ∧ k.2 = i) := fun h => heq (Prod.ext h.1 h.2)
    simp [replaceEntries, Ne.symm heq, Matrix.add_apply, hne]

private lemma replaceEntries_norm_bound (ξ η : Mat m n) (S : Finset (Fin m × Fin n))
    {R : ℝ} (hR : 0 ≤ R) (hξ : matNorm ξ ≤ R) (hη : matNorm η ≤ R) :
    matNorm (replaceEntries ξ η S) ≤ 2 * R := by
  apply (sq_le_sq₀ (matNorm_nonneg _) (by positivity)).mp
  calc
    matNorm (replaceEntries ξ η S) ^ 2 ≤ matNorm ξ ^ 2 + matNorm η ^ 2 := by
      simp only [matNorm_sq_eq_sum_entries, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k ∈ S <;> simp [replaceEntries, hk, sq_nonneg]
    _ ≤ R ^ 2 + R ^ 2 :=
      add_le_add (pow_le_pow_left₀ (matNorm_nonneg _) hξ 2)
        (pow_le_pow_left₀ (matNorm_nonneg _) hη 2)
    _ ≤ (2 * R) ^ 2 := by nlinarith [sq_nonneg R]

private def ScalarGrowthBound (q M C : ℝ) : Prop :=
  ∀ (R d : ℝ) (g : ℝ → ℝ), 1 ≤ R → |d| ≤ 2 * R → (∀ t, 0 ≤ g t) →
    (∀ t, |t| ≤ 2 * R → g t ≤ M * (1 + (5 * R) ^ q)) →
    (∀ s t, 2 * g s ≤ g (s + t) + g (s - t)) → g d - g 0 ≤ C * R ^ (q - 1) * |d|

private lemma entrywise_sub_le {q M C R : ℝ} (hq : 0 ≤ q) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hscalar : ScalarGrowthBound q M C) {V : Mat m n → ℝ}
    (hV : ∀ ζ, 0 ≤ V ζ ∧ V ζ ≤ M * (1 + matNorm ζ ^ q))
    (hmid : ∀ (ζ : Mat m n) (a : Fin m) (i : Fin n) (t : ℝ),
      2 * V ζ ≤ V (ζ + Matrix.single a i t) + V (ζ - Matrix.single a i t))
    (ξ η : Mat m n) (hR : 1 ≤ R) (hξ : matNorm ξ ≤ R) (hη : matNorm η ≤ R) :
    V ξ - V η ≤ (Fintype.card (Fin m × Fin n) : ℝ) *
      (C * R ^ (q - 1) * matNorm (ξ - η)) := by
  let L := C * R ^ (q - 1) * matNorm (ξ - η)
  have hstep (S : Finset (Fin m × Fin n)) (k : Fin m × Fin n) (hk : k ∉ S) :
      V (replaceEntries ξ η (insert k S)) - V (replaceEntries ξ η S) ≤ L := by
    let A := replaceEntries ξ η S
    let d := ξ k.1 k.2 - η k.1 k.2
    let g : ℝ → ℝ := fun t => V (A + Matrix.single k.1 k.2 t)
    have hd : |d| ≤ 2 * R := by
      calc
        |d| ≤ |ξ k.1 k.2| + |η k.1 k.2| := by
          simpa only [d, sub_eq_add_neg, abs_neg] using abs_add_le (ξ k.1 k.2) (-η k.1 k.2)
        _ ≤ matNorm ξ + matNorm η :=
          add_le_add (abs_entry_le_matNorm ξ k) (abs_entry_le_matNorm η k)
        _ ≤ 2 * R := by linarith
    have hg (t : ℝ) (ht : |t| ≤ 2 * R) : g t ≤ M * (1 + (5 * R) ^ q) := by
      have hA : matNorm A ≤ 2 * R := replaceEntries_norm_bound ξ η S (by linarith) hξ hη
      have hn : matNorm (A + Matrix.single k.1 k.2 t) ≤ 5 * R := by
        calc
          _ ≤ matNorm A + |t| := by
            simpa only [matNorm_single_eq k t] using matNorm_add_bound A (Matrix.single k.1 k.2 t)
          _ ≤ 5 * R := by linarith
      exact (hV _).2.trans <| mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.rpow_le_rpow (matNorm_nonneg _) hn hq)) hM
    have hgm (s t : ℝ) : 2 * g s ≤ g (s + t) + g (s - t) := by
      have hplus : A + Matrix.single k.1 k.2 (s + t) =
          (A + Matrix.single k.1 k.2 s) + Matrix.single k.1 k.2 t := by
        rw [Matrix.single_add, add_assoc]
      have hminus : A + Matrix.single k.1 k.2 (s - t) =
          (A + Matrix.single k.1 k.2 s) - Matrix.single k.1 k.2 t := by
        apply eq_sub_of_add_eq
        rw [add_assoc, ← Matrix.single_add, sub_add_cancel]
      simpa only [g, hplus, hminus] using hmid (A + Matrix.single k.1 k.2 s) k.1 k.2 t
    have hs := hscalar R d g hR hd (fun t => (hV _).1) hg hgm
    have hentry : |d| ≤ matNorm (ξ - η) := abs_entry_le_matNorm (ξ - η) k
    rw [replaceEntries_insert ξ η S k hk]
    exact (by simpa only [g, Matrix.single_zero, add_zero] using hs :
      V (A + Matrix.single k.1 k.2 d) - V A ≤ C * R ^ (q - 1) * |d|).trans
      (mul_le_mul_of_nonneg_left hentry (by positivity))
  have htel (S : Finset (Fin m × Fin n)) :
      V (replaceEntries ξ η S) - V η ≤ (S.card : ℝ) * L := by
    induction S using Finset.induction_on with
    | empty =>
      have he : replaceEntries ξ η ∅ = η := by ext a i; simp [replaceEntries]
      simp [he]
    | @insert k S hk ih =>
      rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [hstep S k hk, ih]
  have hu : replaceEntries ξ η Finset.univ = ξ := by ext a i; simp [replaceEntries]
  simpa only [hu, Finset.card_univ] using htel Finset.univ

/-- Entrywise midpoint convexity gives the uniform local Lipschitz estimate under `p`-growth. -/
theorem quasiconvexLocallyLipschitz_of_midpoint (m n : ℕ) (p : ℝ≥0∞)
    (mid : ∀ (V : Mat m n → ℝ), Continuous V → IsQuasiconvex V →
      ∀ (ξ : Mat m n) (a : Fin m) (i : Fin n) (t : ℝ),
        2 * V ξ ≤ V (ξ + Matrix.single a i t) + V (ξ - Matrix.single a i t)) :
    QuasiconvexLocallyLipschitz m n p := by
  intro hp hp_top α₃
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top.ne).mpr hp
  let M := max α₃ 0
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨C, hC, hscalar⟩ := midpoint_growth_bound p.toReal M hq hM
  let K : ℝ := (Fintype.card (Fin m × Fin n) : ℝ) * C
  have hK : 0 ≤ K := by positivity
  refine ⟨K, hK, ?_⟩
  intro V hcont hqc hV ξ η
  have hVM (ζ : Mat m n) : 0 ≤ V ζ ∧ V ζ ≤ M * (1 + matNorm ζ ^ p.toReal) :=
    ⟨(hV ζ).1, (hV ζ).2.trans <| mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg zero_le_one (Real.rpow_nonneg (matNorm_nonneg ζ) _))⟩
  let R := max 1 (max (matNorm ξ) (matNorm η))
  have hR : 1 ≤ R := le_max_left _ _
  have hξ : matNorm ξ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hη : matNorm η ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hforward := entrywise_sub_le (by linarith) hM hC hscalar hVM (mid V hcont hqc) ξ η hR hξ hη
  have hreverse := entrywise_sub_le (by linarith) hM hC hscalar hVM (mid V hcont hqc) η ξ hR hη hξ
  rw [matNorm_sub_comm η ξ] at hreverse
  have habs := abs_sub_le_iff.mpr ⟨hforward, hreverse⟩
  have hq' : 0 ≤ p.toReal - 1 := by linarith
  have hweight : R ^ (p.toReal - 1) ≤ 1 + matNorm ξ ^ (p.toReal - 1) + matNorm η ^ (p.toReal - 1) := by
    have hξp := Real.rpow_nonneg (matNorm_nonneg ξ) (p.toReal - 1)
    have hηp := Real.rpow_nonneg (matNorm_nonneg η) (p.toReal - 1)
    dsimp only [R]
    rw [Real.rpow_max zero_le_one ((matNorm_nonneg ξ).trans (le_max_left _ _)) hq',
      Real.rpow_max (matNorm_nonneg ξ) (matNorm_nonneg η) hq', Real.one_rpow]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  calc
    |V ξ - V η| ≤ (Fintype.card (Fin m × Fin n) : ℝ) *
        (C * R ^ (p.toReal - 1) * matNorm (ξ - η)) := habs
    _ = K * R ^ (p.toReal - 1) * matNorm (ξ - η) := by dsimp only [K]; ring
    _ ≤ K * (1 + matNorm ξ ^ (p.toReal - 1) + matNorm η ^ (p.toReal - 1)) * matNorm (ξ - η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hK) (matNorm_nonneg _)

end GClosure.Registry
