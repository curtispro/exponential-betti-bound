import Mathlib.Analysis.Complex.ExponentialBounds
import Betti.CoverExchange
import Betti.TreeBounds

/-!
# One-leaf comparisons from Section 6

The comparison tests a feasible replacement at a single extra depth.
The proof constructs the replacement from actual supported basis vectors.
Its entropy is evaluated on the fibers of the assigned center-radius pairs.
-/

noncomputable section
namespace Betti
open Real Finset Metric
open Mixed (q q_bound q_lt q_nonneg)

private theorem exp_one_lower : 27 / 10 ≤ exp 1 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_coverN {n : ℕ} (hn : 1 ≤ n) :
    log ((coverN n : ℝ) + 1) ≤ 12 * n := by
  have he : (102402 : ℝ) ≤ exp 12 := by
    rw [show (12:ℝ) = ↑(12:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_lower 12)
  have h : coverN n + 1 ≤ 102402 ^ n :=
    Nat.pow_lt_pow_left (by decide : 102401 < 102402) (by omega)
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [mul_comm, exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) he n)
  exact_mod_cast h

/-- The threshold needed to pay for the exceptional labels. This weaker
form of the large-leaf test works also for dimension one. -/
theorem coverError_budget {n : ℕ} (hn : 1 ≤ n) :
    100 * (coverError n : ℝ) ≤ exp (40 * n) := by
  have h3n : (3:ℝ) ^ n ≤ coverN n := by
    exact_mod_cast Nat.pow_le_pow_left (by decide : 3 ≤ 102401) n
  have hE : 100 * (coverError n : ℝ) ≤ 200 * (coverN n : ℝ) ^ 3 := by
    unfold coverError
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h3n (sq_nonneg (coverN n : ℝ))]
  have he : (200:ℝ) * 102401 ^ 3 ≤ exp 40 := by
    rw [show (40:ℝ) = ↑(40:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
      (show (2.718 : ℝ) ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 40)
  rw [mul_comm 40, exp_nat_mul]
  apply hE.trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) he n)
  rw [mul_pow, ← pow_mul, mul_comm 3 n, pow_mul]
  unfold coverN
  push_cast
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)

open scoped Classical in
def splitEntropy {ι Y : Type*} (A : Finset ι) (f : ι → Y) : ℝ :=
  ∑ i ∈ A, (log A.card - log (A.filter (fun j => f j = f i)).card)

/-- Unnormalized entropy of a partition with all its codes in a finite set. -/
theorem splitEntropy_le {ι Y : Type*} (A : Finset ι) (f : ι → Y) (D : Finset Y)
    (ha : 0 < A.card) (hd : ∀ i ∈ A, f i ∈ D) :
    splitEntropy A f ≤ A.card * log D.card := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp ha
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast ha
  have hk : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨f x, hd x hx⟩)
  let t := fun y => ((A.filter (fun i => f i = y)).card : ℝ)
  have hsum : ∑ i ∈ A, (t (f i))⁻¹ ≤ (D.card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to hd]
    have h : ∀ y ∈ D, ∑ i ∈ A with f i = y, (t (f i))⁻¹ ≤ (1:ℝ) := by
      intro y _
      rw [sum_congr rfl (g := fun _ => (t y)⁻¹)
        (fun i hi => by rw [(mem_filter.mp hi).2]), sum_const, nsmul_eq_mul]
      change t y * (t y)⁻¹ ≤ 1
      by_cases he : t y = 0
      · simp [he]
      · rw [mul_inv_cancel₀ he]
    simpa using sum_le_sum h
  have hterm : ∀ i ∈ A, log A.card - log (t (f i)) ≤
      log D.card + ((A.card : ℝ) / D.card * (t (f i))⁻¹ - 1) := by
    intro i hi
    have ht : 0 < t (f i) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩)
    have h := Real.log_le_sub_one_of_pos
      (show 0 < (A.card : ℝ) / D.card * (t (f i))⁻¹ by positivity)
    rw [log_mul (by positivity) (by positivity), log_div hp.ne' hk.ne', log_inv] at h
    linarith
  have hh := sum_le_sum hterm
  conv_rhs at hh =>
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
  refine hh.trans ?_
  have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (A.card:ℝ) / D.card by positivity)
  rw [div_mul_cancel₀ _ hk.ne'] at h
  linarith


namespace Tree
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M] (T : Tree n M)
  {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (proj : H₂ K M →ₗ[K] V)

/-- Change of the unoptimized spread evaluated at the old centers, divided
by the weight u at the leaf. For j ≤ m the prefactor equals wⱼ/uₘ. -/
def ancestorChange (a : Label n) (y : M) : ℝ :=
  ∑ j ∈ range T.N, Mixed.K q 0 j (T.stop a) *
    ((dist y (T.z j a) ^ 2 - dist (T.X a) (T.z j a) ^ 2) /
      (T.s j * T.s (T.stop a)))

/-- Comparison against all one-step replacements at one leaf with one new
group per distinct center-radius pair. This is a minimality hypothesis.
The common factor is the weight of the original stopping depth, with no
normalization by the number of labels. -/
def OneLeafMinimal : Prop :=
  ∀ (a : Label n) (b : Module.Basis (Label n) K V) (P : Label n → M × ℝ),
    let A := T.Z T.N a
    (∀ i, b i ∈ Wplus proj (P i).1 (P i).2) →
    (∀ i, 0 ≤ (P i).2 ∧ (P i).2 ≤ T.D) →
    (∀ i ∉ A, P i = (T.X i, T.r i)) →
    (A.card : ℝ) * ((1-q)*128*n + L * T.R a ^ 2) ≤
      q / (1-q) * splitEntropy A P +
      4 * q * L * (∑ i ∈ A, ((P i).2 / T.s (T.stop a)) ^ 2) +
      ∑ i ∈ A, T.ancestorChange a (P i).1

theorem ancestorChange_le (a : Label n) (y : M) (hy : dist y (T.X a) ≤ 2 * T.r a) :
    T.ancestorChange a y ≤ leafCost T.N (T.stop a) (T.R a) (fun j => T.dev j a) := by
  apply sum_le_sum
  intro j _
  by_cases hj : j ≤ T.stop a
  · apply mul_le_mul_of_nonneg_left _ (Mixed.K_nonneg q_nonneg _ _ _)
    have hs : T.s (T.stop a) ≤ T.s j := by
      unfold s
      have := T.Dpos
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hj)
    have ht := (dist_triangle y (T.X a) (T.z j a)).trans (add_le_add_right hy _)
    have ht' := pow_le_pow_left₀ dist_nonneg ht 2
    have hp := T.s_pos j
    have hp' := T.s_pos (T.stop a)
    unfold R dev
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ht' hp'.le,
      mul_le_mul_of_nonneg_left hs (sq_nonneg (T.r a))]
  · simp [Mixed.K, hj]

private theorem price_drop {ι : Type*} (A : Finset ι) (B : Set ι) (p : ι → ℝ) (R : ℝ)
    (hB : 100 * B.ncard ≤ A.card) (hBA : B ⊆ (A : Set ι))
    [DecidablePred (· ∈ B)] (hp : ∀ i ∈ A, p i = if i ∈ B then R else R / 100) :
    4 * q * L * (∑ i ∈ A, p i ^ 2) ≤ (A.card : ℝ) * (L * R ^ 2) := by
  have hsum : ∑ i ∈ A, p i ^ 2 ≤ ∑ i ∈ A, (R ^ 2 / 10000 +
      (if i ∈ B then (1:ℝ) else 0) * R ^ 2) := by
    apply sum_le_sum
    intro i hi
    rw [hp i hi]
    split <;> nlinarith [sq_nonneg R]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_boole] at hsum
  have he : (A.filter (fun i => i ∈ B)).card = B.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp only [mem_coe, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hBA h, h⟩⟩
  rw [he] at hsum
  have hc : 100 * (B.ncard : ℝ) ≤ A.card := by exact_mod_cast hB
  have hnn : 0 ≤ ∑ i ∈ A, p i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold L
  linarith only [hsum, hnn, mul_le_mul_of_nonneg_right hc (sq_nonneg R),
    mul_le_mul_of_nonneg_right q_bound hnn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (sq_nonneg R)]


private theorem split_bound {m n : ℕ} {E P D R C : ℝ}
    (hm : 0 < (m:ℝ)) (he : E ≤ m * (12 * (n:ℝ)))
    (hp : 4 * q * L * P ≤ m * (L * R ^ 2)) (hd : D ≤ m * C)
    (h : m * ((1-q) * 128 * n + L * R ^ 2) ≤ q / (1-q) * E + 4 * q * L * P + D) :
    (n : ℝ) ≤ C := by
  have hq : q / (1-q) ≤ 5/2 := by
    rw [div_le_iff₀ (sub_pos.mpr q_lt)]
    linarith only [q_bound]
  have hq' := div_nonneg q_nonneg (sub_nonneg.mpr q_lt.le)
  have hmn : 0 ≤ (m:ℝ) * n := by positivity
  apply le_of_mul_le_mul_left _ hm
  linarith only [mul_le_mul_of_nonneg_left he hq', mul_le_mul_of_nonneg_right hq hmn, hmn,
    hp, hd, h, mul_le_mul_of_nonneg_right q_bound hmn]

/-- Section 6. Besides the standard cover inputs, the hypothesis is
minimality against arbitrary one-leaf replacements, with the old tree
feasible and its terminal radii positive. No rank or entropy comparison
is assumed for a large leaf. -/
theorem splitLeaf_of_cover (hn : 1 ≤ n)
    (low : LowHomology K M) (geom : LiftedBallGeometry M n)
    (mv : OpenCoverMV K M) (conn : ∀ (x : M) (t : ℝ), 0 < t → IsPathConnected (ball x t))
    (cmp : ∀ x : M, ComparisonAt x n)
    (b : Module.Basis (Label n) K V) (hfeas : ∀ i, b i ∈ Wplus proj (T.X i) (T.r i))
    (hpos : ∀ i, 0 < T.r i) (hmin : T.OneLeafMinimal proj)
    (a : Label n) (hlarge : 40 * (n:ℝ) < T.logsize T.N a) :
    (n:ℝ) ≤ leafCost T.N (T.stop a) (T.R a) (fun j => T.dev j a) := by
  classical
  let A := T.Z T.N a
  have ha : 0 < A.card := T.card_pos' _ _
  have hx : ∀ i ∈ A, T.X a = T.X i ∧ T.r a = T.r i := by
    intro i hi
    have hh : i ∈ T.Z (T.stop a) a := (T.repeated a T.N (T.horizon a).le) ▸ hi
    exact (T.leaf a i hh).2
  have hA : ∀ i ∈ (A : Set (Label n)), b i ∈ Wplus proj (T.X a) (T.r a) := by
    intro i hi
    rw [(hx i hi).1, (hx i hi).2]
    exact hfeas i
  obtain ⟨s, b', B, hs, hN, hBA, hB, hfix, hold, hnew⟩ :=
    coverExchange proj low geom mv conn (T.X a) (hpos a) (cmp _) b A hA
  have hbudget : 100 * B.ncard ≤ A.card := by
    have h1 : 100 * (B.ncard : ℝ) ≤ exp (40 * n) :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB) (by norm_num)).trans (coverError_budget hn)
    have h2 : exp (40 * n) < A.card := (lt_log_iff_exp_lt (Nat.cast_pos.mpr ha)).mp hlarge
    exact_mod_cast (h1.trans h2.le)
  let J : Set (Label n) := (A : Set (Label n)) \ B
  have hex : ∀ i, ∃ p : M × ℝ, b' i ∈ Wplus proj p.1 p.2 ∧
      (i ∈ J → p.1 ∈ s ∧ p.2 = T.r a / 100) ∧ (i ∉ J → p = (T.X i, T.r i)) := by
    intro i
    by_cases hj : i ∈ J
    · obtain ⟨y, hy, hw⟩ := hnew i hj
      exact ⟨(y, T.r a / 100), hw, fun _ => ⟨hy, rfl⟩, fun hn => (hn hj).elim⟩
    · refine ⟨(T.X i, T.r i), ?_, fun h => (hj h).elim, fun _ => rfl⟩
      by_cases hi : i ∈ A
      · have hiB : i ∈ B := Classical.byContradiction fun h => hj ⟨hi, h⟩
        rw [← (hx i hi).1, ← (hx i hi).2]
        exact hold i hiB
      · rw [hfix i hi]
        exact hfeas i
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice hex
  have hprice : ∀ i, 0 ≤ (P i).2 ∧ (P i).2 ≤ T.D := by
    intro i
    by_cases hi : i ∈ J
    · rw [((hP i).2.1 hi).2]
      constructor <;> linarith [T.rnn a, T.rle a]
    · rw [(hP i).2.2 hi]
      exact ⟨T.rnn i, T.rle i⟩
  have hcomp := hmin a b' P (fun i => (hP i).1) hprice
    (fun i hi => (hP i).2.2 (fun h => hi h.1))
  refine split_bound (m := A.card) (n := n) (Nat.cast_pos.mpr ha) ?_ ?_ ?_ hcomp
  · let D := insert (T.X a, T.r a) (s.image fun y => (y, T.r a / 100))
    have hd : ∀ i ∈ A, P i ∈ D := by
      intro i hi
      by_cases hj : i ∈ J
      · obtain ⟨h, e⟩ := (hP i).2.1 hj
        exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨(P i).1, h, Prod.ext rfl e.symm⟩))
      · rw [(hP i).2.2 hj, ← (hx i hi).1, ← (hx i hi).2]
        exact mem_insert_self _ _
    have hc : D.card ≤ coverN n + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hN) _)
    have hp : 0 < D.card := Finset.card_pos.mpr ⟨_, hd a (T.mem _ _)⟩
    refine (splitEntropy_le A P D ha hd).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact (log_le_log (Nat.cast_pos.mpr hp) (by exact_mod_cast hc)).trans (log_coverN hn)
  · apply price_drop A B _ _ hbudget hBA
    intro i hi
    split
    next h =>
      rw [(hP i).2.2 (fun hj => hj.2 h), ← (hx i hi).2]
      rfl
    next h =>
      rw [((hP i).2.1 ⟨hi, h⟩).2, R]
      ring
  · rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i hi
    apply T.ancestorChange_le
    by_cases hj : i ∈ J
    · exact (mem_ball.mp (hs ((hP i).2.1 hj).1)).le
    · rw [(hP i).2.2 hj, ← (hx i hi).1]
      simp [T.rnn a]

end Tree
end Betti
