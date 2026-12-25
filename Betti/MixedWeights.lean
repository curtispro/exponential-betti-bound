import Betti.MixedGeometry
import Betti.MixedFlow

/-! # Converting the actual dyadic weights to the normalized kernels -/
noncomputable section
namespace Betti.Tree
open Finset Mixed

variable {n : ℕ} {M : Type*} [MetricSpace M] (T : Tree n M)

def w (j : ℕ) := q^j / (T.s j)^2

def units (i k : ℕ) := T.w k * T.s i * T.s k

def A (j : ℕ) (a : Label n) (y : M) : ℝ :=
  avg (T.toCells.T j a) (fun u => dist (T.X u) y ^ 2)

theorem F_eq (i : ℕ) (a b : Label n) (j : ℕ) :
    T.F i a b j = T.A j a (T.X b) / (T.s i * T.s j) := by
  unfold F A delta avg
  simp only [sum_div, mul_div_assoc]

theorem w_pos (j : ℕ) : 0 < T.w j := by
  have hp : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  exact div_pos (pow_pos hp _) (pow_pos (T.s_pos _) _)

theorem units_pos (i k : ℕ) : 0 < T.units i k :=
  mul_pos (mul_pos (T.w_pos _) (T.s_pos _)) (T.s_pos _)

theorem w_succ (k : ℕ) : T.w (k+1) * (q/2) = T.w k := by
  unfold w
  rw [T.scale_step, pow_succ]
  have hs := T.s_pos k
  field_simp
  ring_nf
  rw [q_sq]
  ring

theorem q_diff {i j : ℕ} (h : i ≤ j) : q^i * q^(j-i) = q^j := by
  rw [← pow_add, Nat.add_sub_of_le h]

theorem qsq_diff {i j : ℕ} (h : i ≤ j) :
    (q^(j-i))^2 = T.s j / T.s i := by
  rw [T.ratio h, ← pow_mul, Nat.mul_comm, pow_mul, q_sq]

theorem w_ratio {i k : ℕ} (hi : i ≤ k) :
    T.w k * T.s k * q^(k-i) = T.w i * T.s i := by
  have h := T.qsq_diff hi
  have hp := T.s_pos i
  have hk := T.s_pos k
  unfold w
  rw [← q_diff hi]
  field_simp at h ⊢
  linear_combination q^i * h

theorem units_q {i k : ℕ} (hi : i ≤ k) : T.units i k * K q 0 i k = q^i := by
  unfold K units
  rw [Nat.add_zero, if_pos hi, mul_right_comm (T.w k), mul_right_comm _ (T.s i),
    T.w_ratio hi, w]
  have hp := T.s_pos i
  field_simp

theorem units_half {i k : ℕ} (hi : i ≤ k) :
    T.units i k * K (1/2) 0 i k = q^k := by
  unfold K units w
  rw [Nat.add_zero, if_pos hi, ← T.ratio hi]
  have hp := T.s_pos i
  have hk := T.s_pos k
  field_simp

theorem early_weight {i j : ℕ} (hi : j < i) :
    q^i * K q 1 j i = T.w j * T.s j * T.s i := by
  unfold K
  rw [if_pos (show j+1 ≤ i from hi), ← T.w_ratio hi.le]
  have hp := T.s_pos i
  unfold w
  field_simp

theorem denom_step {i k : ℕ} (hk : i ≤ k) :
    denom i (k+1) = q/2 * denom i k + 1 := by
  unfold denom
  rw [show k+1-i = k-i+1 by omega, geom_sum_succ]

theorem denom_one (i k : ℕ) : 1 ≤ denom i k := by
  have h : (q/2)^0 ≤ denom i k :=
    single_le_sum (f := fun a => (q/2)^a)
      (fun a _ => pow_nonneg (div_nonneg q_nonneg (by norm_num)) a)
      (mem_range.mpr (Nat.zero_lt_succ _))
  simpa only [pow_zero] using h

theorem mean_mass {i k : ℕ} (hk : i ≤ k) (a b : Label n) (u : ℝ) :
    (∑ j ∈ Icc i k, T.w j * (T.A j a (T.X b) - u)) =
      T.units i k * denom i k * (mean i (T.F i a b) k - u / (T.s i * T.s k)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hd : denom i i = 1 := by simp [denom]
    rw [hd, Icc_self, sum_singleton, mean_start, T.F_eq, units]
    have hp := T.s_pos i
    field_simp
  | succ k hk ih =>
    have he : Icc i (k+1) = insert (k+1) (Icc i k) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have hβ : denom i (k+1) * beta i k = q/2 * denom i k := by
      rw [beta, mul_div_cancel₀ _ (denom_pos _ _).ne']
    rw [he, sum_insert (by simp), ih, mean_succ _ hk, T.F_eq]
    have hs := T.s_pos i
    have hs' := T.s_pos k
    have hs'' := T.s_pos (k+1)
    have hd := denom_step hk
    unfold units
    rw [← T.w_succ k, T.scale_step]
    field_simp
    linear_combination (T.w (k+1) * (2 * T.s i * T.s k * mean i (T.F i a b) k -
      2 * T.A (k+1) a (T.X b))) * (-hβ) +
      (T.w (k+1) * (2 * u - 2 * T.A (k+1) a (T.X b))) * hd
