import Betti.MixedRows

/-! # Recovering the normalized variation from a nonnegative trial slope -/
noncomputable section
namespace Betti.Tree
open Finset Mixed
variable {n : ℕ} {M : Type*} [MetricSpace M] (T : Tree n M)

def chargeR (u : Label n) := q^(T.stop u) * (L * T.R u ^ 2)

theorem stop_in_child {a u : Label n} {k : ℕ} (hk : k < T.stop a)
    (hu : u ∈ T.Z (k+1) a) : k < T.stop u := by
  by_contra! he
  have ha : a ∈ T.Z (T.stop u) u := by
    rw [← T.repeated u (k+1) (by omega), T.same _ _ _ hu]
    exact T.mem _ _
  have h := (T.leaf _ _ ha).1
  omega

theorem fee_mass {a : Label n} {k : ℕ} (hk : k < T.stop a) :
    q^k * T.costs.fee T.toCells k a = avg (T.toCells.T (k+1) a) T.chargeR := by
  unfold Costs.fee
  rw [← avg_mul]
  apply T.toCells.T_congr
  intro u hu
  have he := T.stop_in_child hk hu
  change q^k * (K q 1 k (T.stop u) * (L * T.R u ^ 2)) = _
  rw [← mul_assoc, K, if_pos (show k+1 ≤ T.stop u from he), q_diff he.le]
  rfl

theorem upper_mass {a : Label n} (b : Label n) {i k : ℕ} (hi : i ≤ k)
    (hk : k < T.stop a) :
    (∑ j ∈ range T.N, T.upper i k j a b) + 2 * avg (T.toCells.T (k+1) a) T.chargeR =
      T.units i k * T.costs.localError T.toCells i k a b := by
  unfold upper Costs.localError
  rw [mul_add (T.units _ _), ← mul_assoc (T.units _ _), ← mul_assoc (T.units _ _),
    T.units_q hi, T.units_half hi, mul_left_comm (q^k), T.fee_mass hk,
    ← mul_sum, sum_add_distrib, ← mul_sum]

theorem discrepancy_sum {a : Label n} (b : Label n) {i k : ℕ} (hi : i ≤ k)
    (hk : k < T.stop a) :
    (∑ j ∈ range T.N, T.discrepancy i k j a b) =
      T.units i k * denom i k * (mean i (T.F i a b) k - 1/2 * T.F i a b (k+1)) := by
  have hs : (range T.N).filter (fun j => i ≤ j ∧ j ≤ k) = Icc i k := by
    have hN := T.horizon a
    ext j
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  unfold discrepancy
  rw [← sum_filter, hs, T.mean_mass hi, T.F_eq, T.scale_step]
  have hp := T.s_pos i
  have hp' := T.s_pos k
  field_simp

def derivative (i k : ℕ) (a b : Label n) :=
  (∑ j ∈ range T.N, T.row i k j a b) + 2 * avg (T.toCells.T (k+1) a) T.chargeR

theorem variation_of_derivative (C : ∀ x : M, ComparisonAt x n)
    (h : ∀ i k a b, i ≤ k → k < T.stop a → b ∈ T.Z i a → 0 ≤ T.derivative i k a b) :
    T.Variation := by
  intro i k a b hi hk hb
  have hd := h i k a b hi hk hb
  have hr := sum_le_sum (s := range T.N) fun j _ => T.row_bound C hi hb j
  rw [sum_add_distrib, T.discrepancy_sum b hi hk] at hr
  have he := T.upper_mass b hi hk
  unfold derivative at hd
  have hu := T.units_pos i k
  rw [mul_assoc] at hr
  have hx : denom i k * (mean i (T.F i a b) k - 1/2 * T.F i a b (k+1)) ≤
      T.costs.localError T.toCells i k a b := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [hr, he, hd]
  apply le_of_mul_le_mul_left _ (denom_pos i k)
  exact hx.trans (le_mul_of_one_le_left (T.costs.localError_nn _ _ _ _ _) (denom_one _ _))

end Betti.Tree
