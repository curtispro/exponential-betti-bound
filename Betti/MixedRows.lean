import Betti.MixedWeights

/-! # The contribution of each level in the subtree variation -/
noncomputable section
namespace Betti
open Finset Mixed

theorem Mixed.Cells.tower {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Cells ι)
    {i j : ℕ} (hi : i ≤ j) (a : ι) (v : ι → ℝ) :
    avg (Z.T i a) (fun b => avg (Z.T j b) v) = avg (Z.T i a) v := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  calc
    _ = ∑ b, Z.T j u b * (Z.T i a u * v u) := by
      apply sum_congr rfl
      intro b _
      rw [Z.T_comm j b u]
      by_cases hb : b ∈ Z.Z j u
      · rw [Z.T_comm i a b, Z.T_same hi hb, Z.T_comm i u a, mul_left_comm]
      · simp [Cells.T, hb]
    _ = _ := by rw [← sum_mul, Z.T_sum, one_mul]

theorem Mixed.Cells.avg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Cells ι) (j : ℕ) (a : ι) (v : ι → ℝ) :
    avg (Z.T j a) v = (1 / (Z.Z j a).card) * ∑ u ∈ Z.Z j a, v u := by
  unfold avg Cells.T
  simp only [ite_mul, zero_mul, ← sum_filter, mul_sum]
  congr 1
  ext u
  simp

namespace Tree
variable {n : ℕ} {M : Type*} [MetricSpace M] (T : Tree n M)

theorem node_compare (C : ∀ x : M, ComparisonAt x n) (j : ℕ)
    (a : Label n) (y : M) :
    T.A j a y ≤ T.A j a (T.z j a) + dist (T.z j a) y ^ 2 := by
  have h := (C (T.z j a)).frechet (T.Z j a) T.X (T.best j a) y
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (T.card_pos' j a)
  rw [dist_comm y] at h
  unfold A
  rw [Cells.avg_eq, Cells.avg_eq, one_div, inv_mul_le_iff₀ hp,
    mul_add, mul_inv_cancel_left₀ hp.ne']
  exact h

def slopeAt (i k j : ℕ) (y : M) (u : Label n) : ℝ :=
  if j < i then 2 * dist (T.X u) (T.z j u) * dist (T.X u) y
  else if j ≤ k then Motion.slope (T.X u) y (T.z j u)
  else 2 * dist (T.X u) (T.z j u) ^ 2

def row (i k j : ℕ) (a b : Label n) :=
  T.w j * avg (T.toCells.T (k+1) a) (T.slopeAt i k j (T.X b))

def discrepancy (i k j : ℕ) (a b : Label n) :=
  if i ≤ j ∧ j ≤ k then T.w j * (T.A j a (T.X b) - T.A (k+1) a (T.X b)) else 0

def upper (i k j : ℕ) (a b : Label n) :=
  q^i * (2 * (K q 1 j i * T.costs.product T.toCells j i k a b)
        + K q 0 i j * T.costs.spread T.toCells j k a)

theorem early_row {i k j : ℕ} {a b : Label n} (hi : i ≤ k) (hj : j < i)
    (hb : b ∈ T.Z i a) :
    T.row i k j a b + T.discrepancy i k j a b ≤ T.upper i k j a b := by
  unfold row discrepancy upper
  rw [if_neg (by omega : ¬ (i ≤ j ∧ j ≤ k)), add_zero,
    show K q 0 i j = 0 by simp [K, hj.not_ge], zero_mul, add_zero]
  unfold Costs.product
  rw [← avg_mul, ← avg_mul, ← avg_mul, ← avg_mul]
  apply T.toCells.T_le
  intro u hu
  have hu' := T.nested i (k+1) (by omega) a hu
  have ht : dist (T.X u) (T.X b) ≤ (T.dev i u + T.dev i b) * T.s i := by
    unfold dev
    rw [← add_div, div_mul_cancel₀ _ (T.s_pos _).ne', ← T.onCell _ _ _ hu', ← T.onCell _ _ _ hb]
    exact dist_triangle_right _ _ _
  have hl := mul_le_mul_of_nonneg_left ht (mul_nonneg (T.w_pos j).le
    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (dist_nonneg (x := T.X u) (y := T.z j u))))
  rw [slopeAt, if_pos hj]
  change T.w j * _ ≤ q^i * (2 * (K q 1 j i * (T.dev j u * (T.dev i u + T.dev i b))))
  have he : T.w j * dist (T.X u) (T.z j u) * T.s i =
      q^i * K q 1 j i * T.dev j u := by
    rw [T.early_weight hj, dev]
    have hp := T.s_pos j
    field_simp
  linarith only [hl, congrArg (fun r => r * (T.dev i u + T.dev i b)) he]

theorem normalized_sq (j : ℕ) (a : Label n) :
    q^j * (T.dev j a)^2 = T.w j * dist (T.X a) (T.z j a) ^ 2 := by
  unfold dev w
  rw [div_pow]
  ring

theorem mass_spread (j : ℕ) (a : Label n) :
    q^j * T.costs.V T.toCells j a = T.w j * T.A j a (T.z j a) := by
  unfold Costs.V A
  rw [← avg_mul, ← avg_mul]
  apply T.toCells.T_congr
  intro b hb
  change q^j * (T.dev j b)^2 = _
  rw [T.normalized_sq, T.onCell _ _ _ hb]

theorem central_row (C : ∀ x : M, ComparisonAt x n) {i k j : ℕ}
    (a b : Label n) (h1 : i ≤ j) (h2 : j ≤ k) :
    T.row i k j a b + T.discrepancy i k j a b ≤ T.upper i k j a b := by
  unfold row discrepancy upper
  have hpos := T.w_pos j
  rw [if_pos (And.intro h1 h2), show K q 1 j i = 0 by simp [K, show ¬ j+1 ≤ i by omega],
    zero_mul, mul_zero, zero_add, ← mul_assoc, K, if_pos (show i+0 ≤ j by omega), q_diff h1,
    Costs.spread, if_pos h2, mul_add, T.mass_spread]
  have hz (u : Label n) (hu : u ∈ T.Z (k+1) a) : T.z j a = T.z j u :=
    T.onCell j a u (T.nested j (k+1) (by omega) a hu)
  have hsq : q^j * avg (T.toCells.T (k+1) a) (fun u => T.costs.r j u ^ 2) =
      T.w j * T.A (k+1) a (T.z j a) := by
    unfold A
    rw [← avg_mul, ← avg_mul]
    apply T.toCells.T_congr
    intro u hu
    change q^j * T.dev j u ^ 2 = _
    rw [T.normalized_sq, hz u hu]
  have he : avg (T.toCells.T (k+1) a) (T.slopeAt i k j (T.X b)) =
      T.A (k+1) a (T.X b) - dist (T.z j a) (T.X b) ^ 2 + T.A (k+1) a (T.z j a) := by
    unfold A
    conv_rhs =>
      lhs
      rhs
      rw [← T.toCells.T_const (k+1) a (dist (T.z j a) (T.X b) ^ 2)]
    rw [← avg_sub, ← avg_add]
    apply T.toCells.T_congr
    intro u hu
    rw [slopeAt, if_neg (by omega), if_pos h2, Motion.slope, hz u hu]
  rw [he, hsq]
  linarith only [mul_le_mul_of_nonneg_left (T.node_compare C j a (T.X b)) hpos.le]

theorem late_row {i k j : ℕ} (a b : Label n) (hi : i ≤ k) (hj : k < j) :
    T.row i k j a b + T.discrepancy i k j a b ≤ T.upper i k j a b := by
  unfold row discrepancy upper
  rw [if_neg (by omega : ¬ (i ≤ j ∧ j ≤ k)), add_zero,
    show K q 1 j i = 0 by simp [K, show ¬ j+1 ≤ i by omega],
    zero_mul, mul_zero, zero_add, ← mul_assoc, K, if_pos (show i+0 ≤ j by omega),
    q_diff (show i ≤ j by omega), Costs.spread, if_neg (by omega)]
  have hv : avg (T.toCells.T (k+1) a) (T.costs.V T.toCells j) =
      avg (T.toCells.T (k+1) a) (fun u => T.dev j u ^ 2) :=
    T.toCells.tower (show k+1 ≤ j by omega) a (fun u => T.dev j u ^ 2)
  rw [hv, ← avg_mul, ← avg_mul, ← avg_mul]
  apply le_of_eq
  apply T.toCells.T_congr
  intro u _
  rw [slopeAt, if_neg (by omega), if_neg (by omega), mul_left_comm, mul_left_comm (q^j), T.normalized_sq]

theorem row_bound (C : ∀ x : M, ComparisonAt x n) {i k : ℕ}
    {a b : Label n} (hi : i ≤ k) (hb : b ∈ T.Z i a) (j : ℕ) :
    T.row i k j a b + T.discrepancy i k j a b ≤ T.upper i k j a b := by
  rcases lt_or_ge j i with h|h
  · exact T.early_row hi h hb
  rcases le_or_gt j k with g|g
  · exact T.central_row C a b h g
  · exact T.late_row a b hi g

end Tree
end Betti
