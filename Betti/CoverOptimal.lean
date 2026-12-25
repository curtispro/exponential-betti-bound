import Betti.CoverSplit

/-! # The one-leaf comparison is a consequence of global minimality -/

noncomputable section
namespace Betti.Tree
open Real Finset Metric Mixed
open scoped Classical
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K]
variable (T : Tree n M)

namespace Split

private theorem weight {j m : ℕ} (hj : j ≤ m) :
    q ^ m * Mixed.K q 0 j m * T.s j = q ^ j * T.s m := by
  rw [Mixed.K, if_pos (by omega)]
  generalize he : m - j = d
  rw [show m = j + d by omega, pow_add]
  have hk : q ^ d * q ^ d = 1 / (2:ℝ)^d := by
    rw [← sq, ← pow_mul, mul_comm d 2, pow_mul, q_sq, div_pow, one_pow]
  unfold s
  rw [pow_add, mul_assoc (q ^ j), hk]
  ring

private theorem weight_sq {j m : ℕ} (hj : j ≤ m) (x y : ℝ) :
    q ^ j * ((x / T.s j)^2 - (y / T.s j)^2) =
    q ^ m * (Mixed.K q 0 j m * ((x^2 - y^2) / (T.s j * T.s m))) := by
  have h := weight T hj
  have h₁ := T.s_pos j
  have h₂ := T.s_pos m
  field_simp
  linear_combination (y^2 - x^2) * h

variable (a : Label n) (P : Label n → M × ℝ)
    (hP : ∀ i, 0 ≤ (P i).2 ∧ (P i).2 ≤ T.D)
    (hout : ∀ i ∉ T.Z T.N a, P i = (T.X i, T.r i))

private def token (i : Label n) :=
  log (T.Z T.N a).card - log ((T.Z T.N a).filter (fun k => P k = P i)).card

private def gainAt (S : Trial n M) (j : ℕ) (i : Label n) :=
  log (S.Z j i).card - log (S.Z (j+1) i).card

private theorem gain_change (j : ℕ) {i : Label n} (hi : i ∈ T.Z T.N a) :
    gainAt (trial T a P hP hout) j i - gainAt T.asTrial j i =
      if j = T.stop a then token T a P i else 0 := by
  change (log (zcell T a P j i).card - log (zcell T a P (j+1) i).card) -
    (log (T.Z j i).card - log (T.Z (j+1) i).card) = _
  rcases lt_trichotomy j (T.stop a) with h|h|h
  · simp [zcell, h.ne, not_lt.mpr h.le, not_lt.mpr (show j+1 ≤ T.stop a from h)]
  · subst j
    simp [zcell, hi, token, after T a hi (le_refl _), after T a hi (Nat.le_succ _)]
  · simp [zcell, hi, h, h.ne', h.trans (Nat.lt_succ_self _), after T a hi h.le,
      after T a hi (h.trans (Nat.lt_succ_self _)).le]

private def devAt (S : Trial n M) (j : ℕ) (i : Label n) :=
  (dist (S.X i) (S.z j i) / T.s j)^2

private def delta (i : Label n) (j : ℕ) :=
  Mixed.K q 0 j (T.stop a) *
    ((dist (P i).1 (T.z j a) ^ 2 - dist (T.X a) (T.z j a) ^ 2) /
      (T.s j * T.s (T.stop a)))

private theorem dev_change (j : ℕ) {i : Label n} (hi : i ∈ T.Z T.N a) :
    q ^ j * (devAt T (trial T a P hP hout) j i - devAt T T.asTrial j i) ≤
    q ^ T.stop a * delta T a P i j := by
  change q ^ j * ((dist (P i).1 (center T a P j i) / T.s j)^2 -
    (dist (T.X i) (T.z j i) / T.s j)^2) ≤ _
  by_cases h : T.stop a < j
  · rw [center, if_pos ⟨h,hi⟩, dist_self, zero_div, zero_pow (by decide : 2 ≠ 0)]
    rw [delta, Mixed.K, if_neg (by omega), zero_mul, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg q_nonneg _)
      (sub_nonpos.mpr (sq_nonneg _))
  · have hle : j ≤ T.stop a := le_of_not_gt h
    have hk : i ∈ T.Z j a := T.nested _ _ (hle.trans (T.horizon a).le) a hi
    rw [center, if_neg (fun h' => h h'.1), ← T.onCell j a i hk, (term T a hi).2.1]
    exact (weight_sq T hle _ _).le

private theorem charge_change {i : Label n} (hi : i ∈ T.Z T.N a) :
    (∑ j ∈ range (T.N+1),
      ((trial T a P hP hout).charge T j i - T.asTrial.charge T j i)) ≤
      q ^ T.stop a * T.ancestorChange a (P i).1 +
      q ^ T.stop a * (q / (1-q) * token T a P i) := by
  let m := T.stop a
  have hterm : ∀ j ∈ range (T.N+1),
      (trial T a P hP hout).charge T j i - T.asTrial.charge T j i ≤
      q ^ m * delta T a P i j +
      (if j = m then q ^ m * (q / (1-q) * token T a P i) else 0) := by
    intro j _
    change q ^ j * (devAt T (trial T a P hP hout) j i +
        q / (1-q) * gainAt (trial T a P hP hout) j i) -
      q ^ j * (devAt T T.asTrial j i + q / (1-q) * gainAt T.asTrial j i) ≤ _
    rw [← mul_sub, add_sub_add_comm, ← mul_sub, gain_change T a P hP hout j hi, mul_add]
    refine add_le_add (dev_change T a P hP hout j hi) ?_
    by_cases hj : j = T.stop a
    · simp only [m, hj, if_true, le_refl]
    · simp [m, hj]
  apply (sum_le_sum hterm).trans
  have hh : m < T.N := T.horizon a
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr (Nat.lt_succ_of_lt hh)),
    ← mul_sum, sum_range_succ]
  have hd : delta T a P i T.N = 0 := by
    rw [delta, Mixed.K, if_neg (by dsimp [m] at hh; omega), zero_mul]
  rw [hd, add_zero]
  exact le_rfl


private theorem terminal_change {i : Label n} (hi : i ∈ T.Z T.N a) :
    (trial T a P hP hout).terminalCharge T i - T.asTrial.terminalCharge T i =
    q ^ T.stop a * (4 * q * L * ((P i).2 / T.s (T.stop a)) ^ 2 -
      ((1-q)*128*n + L * T.R a ^ 2)) := by
  change q ^ stop T a i * (128 * n + L * ((P i).2 / T.s (stop T a i))^2) -
    q ^ T.stop i * (128 * n + L * (T.r i / T.s (T.stop i))^2) = _
  obtain ⟨hs, _, hr⟩ := term T a hi
  have hscale : T.s (T.stop a + 1) = T.s (T.stop a) / 2 := by
    rw [s, s, pow_succ (2:ℝ) (T.stop a)]
    ring
  rw [stop, if_pos hi, pow_succ, hs, hr, hscale, div_div_eq_mul_div, R]
  ring

private theorem off {i : Label n} (hi : i ∉ T.Z T.N a) :
    (trial T a P hP hout).score T (T.N+1) i - T.asTrial.score T (T.N+1) i = 0 := by
  apply sub_eq_zero.mpr
  unfold Trial.score
  congr 1
  · apply sum_congr rfl
    intro j _
    change q ^ j * ((dist (P i).1 (center T a P j i) / T.s j)^2 +
      q / (1-q) * (log (zcell T a P j i).card - log (zcell T a P (j+1) i).card)) = _
    simp only [center, hi, and_false, if_false, zcell, hout i hi]
    rfl
  · change q ^ stop T a i * (128 * n + L * ((P i).2 / T.s (stop T a i))^2) = _
    rw [stop, if_neg hi, hout i hi]
    rfl

theorem score_change :
    (∑ i, ((trial T a P hP hout).score T (T.N+1) i - T.asTrial.score T (T.N+1) i)) ≤
      q ^ T.stop a * ((∑ i ∈ T.Z T.N a, T.ancestorChange a (P i).1) +
        q / (1-q) * splitEntropy (T.Z T.N a) P +
        (4 * q * L * (∑ i ∈ T.Z T.N a, ((P i).2 / T.s (T.stop a)) ^ 2) -
        (T.Z T.N a).card * ((1-q)*128*n + L * T.R a ^ 2))) := by
  let S := trial T a P hP hout
  have h : ∀ i ∈ T.Z T.N a, S.score T (T.N+1) i - T.asTrial.score T (T.N+1) i ≤
      q ^ T.stop a * T.ancestorChange a (P i).1 +
      q ^ T.stop a * (q / (1-q) * token T a P i) +
      q ^ T.stop a * (4 * q * L * ((P i).2 / T.s (T.stop a)) ^ 2 -
        ((1-q)*128*n + L * T.R a ^ 2)) := by
    intro i hi
    rw [Trial.score, Trial.score, add_sub_add_comm, ← sum_sub_distrib]
    exact add_le_add (charge_change T a P hP hout hi) (terminal_change T a P hP hout hi).le
  rw [← sum_subset (subset_univ (T.Z T.N a)) (fun i _ hi => off T a P hP hout hi)]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  unfold splitEntropy token
  conv_rhs => rw [mul_add, mul_add]
  apply le_of_eq
  congr!

end Split

/-- Derive the leaf comparison from global minimality by extending the
tree by one level. The terminal labels remain individually identified.
Only those in the selected leaf can move. -/
theorem oneLeaf_of_minimal [CompactSpace M] [Nonempty M]
    (proj : H₂ K M →ₗ[K] Space n K) (hm : T.Minimal proj) : T.OneLeafMinimal proj := by
  intro a b P A hb hP hout
  let S := Split.trial T a P hP hout
  have hscore := T.trialCompare proj hm S b hb (T.N+1)
    (fun i => Nat.lt_succ_of_lt (T.horizon i)) S.horizon
  have hq : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  have hh := nonneg_of_mul_nonneg_right (hscore.trans (Split.score_change T a P hP hout))
    (pow_pos hq (T.stop a))
  unfold A
  linarith only [hh]

end Betti.Tree
