import Betti.Tree

/-! The lower bound for the terminal entropy and the two normalized
budgets from the elementary tree comparisons. -/
noncomputable section
namespace Betti.Tree
open Finset Real Mixed
variable {n : ℕ} {M : Type*} [MetricSpace M] (T : Tree n M)

theorem d_end : T.d T.N = 0 := by
  unfold d avg
  apply sum_eq_zero
  intro a _
  have hb := T.best T.N a (T.X a)
  have he : (∑ b ∈ T.Z T.N a, dist (T.X b) (T.X a) ^ 2) = 0 := by
    apply sum_eq_zero
    intro b h
    rw [T.repeated a _ (T.horizon a).le] at h
    rw [(T.leaf a b h).2.1, dist_self, sq, mul_zero]
  rw [he] at hb
  have hs := (single_le_sum (f := fun b => dist (T.X b) (T.z T.N a) ^ 2)
    (fun _ _ => sq_nonneg _) (T.mem T.N a)).trans hb
  have hz : dist (T.X a) (T.z T.N a) = 0 := by nlinarith
  simp [dev, hz]

theorem d_first : T.d 0 ≤ 1 := by
  have h : ∀ a, T.dev 0 a ^ 2 ≤ (1:ℝ) := by
    intro a
    apply pow_le_one₀ (div_nonneg dist_nonneg (T.s_pos 0).le)
    apply (div_le_iff₀ (T.s_pos 0)).mpr
    rw [s, pow_zero, div_one]
    linarith [T.diam (T.X a) (T.z 0 a), T.Dpos]
  exact (avg_le uniform uniform_nn h).trans_eq (uconst n 1)

theorem p_nn (j : ℕ) : 0 ≤ T.p j := by
  unfold p avg
  apply sum_nonneg
  intro a _
  apply mul_nonneg (uniform_nn a)
  dsimp only
  split <;> norm_num

theorem p_sum : ∑ j ∈ range T.N, T.p j = 1 := by
  unfold p
  rw [← avg_sum]
  simp [mem_range, T.horizon, uconst]

theorem terminal_eq : T.terminal = avg uniform (fun a => L * T.R a ^ 2) := by
  unfold terminal t
  rw [← avg_sum]
  simp [mem_range, T.horizon]

theorem spread_eq : T.spread = avg uniform (fun a => ∑ j ∈ range T.N, T.dev j a ^ 2) := by
  rw [avg_sum]
  rfl

theorem early_le {j : ℕ} (hj : j ≤ 1) : T.t j ≤ 4 * T.p j := by
  unfold t p
  rw [← avg_mul]
  apply avg_le uniform uniform_nn
  intro a
  dsimp only
  split
  next h =>
    have hr : T.R a ≤ 2 / (2:ℝ)^60 := by
      unfold R
      rw [div_le_iff₀ (T.s_pos _), s, ← h]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl <;>
        norm_num <;> linarith [T.rle a, T.Dpos]
    have hr' : 0 ≤ T.R a := div_nonneg (T.rnn a) (T.s_pos _).le
    unfold L
    linarith only [pow_le_pow_left₀ hr' hr 2]
  next => simp

/-- Local advance and stop comparisons. -/
structure Changes : Prop where
  advance : ∀ i < T.N, i ≠ 0 → T.d i ≤ T.gain i + T.d (i+1) / 4
  stop : ∀ i < T.N, 2 ≤ i → (1 - q/2) * T.t i ≤
    (2*q - 1) * 128 * n * T.p i + 2*q*T.gain (i-1)
  splitLeaf : ∀ a, 40 * (n:ℝ) < T.logsize T.N a →
    (n:ℝ) ≤ leafCost T.N (T.stop a) (T.R a) (fun j => T.dev j a)

def levelTests (hc : T.Changes) : LevelTests n T.N T.d T.t where
  h := T.gain
  p := T.p
  early := fun i => if i ≤ 1 then T.t i else 0
  hN := T.gain_end
  dN := T.d_end
  d0 := T.d_first
  h0 := T.gain_nn 0
  hnn := T.gain_nn
  pnn := T.p_nn
  enn := by intro i; split; exact T.t_nn i; exact le_rfl
  hsum := T.gain_sum.le.trans (T.entropy_le _)
  psum := T.p_sum.le
  esum := by
    have h : ∀ i ∈ range T.N, (if i ≤ 1 then T.t i else 0) ≤ 4 * T.p i := by
      intro i _
      split
      · exact T.early_le ‹_›
      · exact mul_nonneg (by norm_num) (T.p_nn _)
    simpa [← mul_sum, T.p_sum] using sum_le_sum h
  advance := hc.advance
  stop := by
    intro i hi _
    split
    · rw [sub_self, mul_zero]
      have hq : 0 ≤ 2*q - 1 := by nlinarith [q_sq, q_nonneg]
      have := T.p_nn i
      have := T.gain_nn (i-1)
      have := q_nonneg
      positivity
    · rw [sub_zero]
      exact hc.stop i hi (by omega)
  first := by simp

theorem leaf_lower (hn : 1 ≤ (n:ℝ)) (hc : T.Changes) :
    H n - 40 * n - (T.spread + T.terminal) / 50 ≤ T.entropy T.N := by
  have h := avg_le uniform uniform_nn (fun a =>
    leaf_log_le hn (T.logsize_le T.N a) (hc.splitLeaf a))
  simp only [div_eq_inv_mul, avg_add, avg_mul, uconst, ← T.spread_eq,
    ← T.terminal_eq] at h
  unfold entropy
  linarith only [h]

theorem budgets (hc : T.Changes) :
    T.spread ≤ 1 + 4/3 * H n ∧ T.terminal ≤ 4 + 128 * n + 3 * H n :=
  ⟨(T.levelTests hc).spread T.d_nn, (T.levelTests hc).radius⟩

end Betti.Tree
