import Betti.Budget
import Betti.MixedLaw
import Betti.Support
import Betti.Hinge

/-! Labeled finite trees with terminal cells repeated at later levels.
Entropy is the mean of the log reciprocal cell probability over labels. -/
noncomputable section
namespace Betti
open Finset Real Mixed

abbrev Label (n : ℕ) := Fin (testRank n)
variable {n : ℕ} {M : Type*} [MetricSpace M]

theorem label_pos (n : ℕ) : 0 < testRank n :=
  lt_of_lt_of_le (by decide : 0 < 2) (testRank_ge_two n)

theorem uconst (n : ℕ) (r : ℝ) : avg uniform (fun _ : Label n => r) = r := by
  have hp : (testRank n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (label_pos n)).ne'
  simp [avg, uniform, Label, hp]

structure Tree (n : ℕ) (M : Type*) [MetricSpace M] extends Cells (Label n) where
  N : ℕ
  stop : Label n → ℕ
  horizon : ∀ a, stop a < N
  root : ∀ a, Z 0 a = univ
  repeated : ∀ a j, stop a ≤ j → Z j a = Z (stop a) a
  X : Label n → M
  r : Label n → ℝ
  rnn : ∀ a, 0 ≤ r a
  leaf : ∀ a b, b ∈ Z (stop a) a →
    stop a = stop b ∧ X a = X b ∧ r a = r b
  z : ℕ → Label n → M
  onCell : ∀ j a b, b ∈ Z j a → z j a = z j b
  best : ∀ j a y, ∑ b ∈ Z j a, dist (X b) (z j a) ^ 2 ≤
    ∑ b ∈ Z j a, dist (X b) y ^ 2
  D : ℝ
  Dpos : 0 < D
  diam : ∀ x y : M, dist x y ≤ D
  rle : ∀ a, r a ≤ D

namespace Tree
variable (T : Tree n M)

def s (j : ℕ) : ℝ := (2:ℝ)^60 * T.D / 2^j
def dev (j : ℕ) (a : Label n) := dist (T.X a) (T.z j a) / T.s j
def R (a : Label n) := T.r a / T.s (T.stop a)
def d (j : ℕ) := avg uniform fun a => T.dev j a ^ 2
def t (j : ℕ) := avg uniform fun a => if j = T.stop a then L * T.R a ^ 2 else 0
def p (j : ℕ) := avg uniform fun a => if j = T.stop a then (1:ℝ) else 0
def logsize (j : ℕ) (a : Label n) : ℝ := log ((T.Z j a).card : ℝ)
def entropy (j : ℕ) := H n - avg uniform (T.logsize j)
def gain (j : ℕ) := T.entropy (j+1) - T.entropy j
def spread := ∑ j ∈ range T.N, T.d j
def terminal := ∑ j ∈ range T.N, T.t j

theorem s_pos (j : ℕ) : 0 < T.s j := by
  have := T.Dpos
  unfold s
  positivity

theorem card_pos' (j : ℕ) (a : Label n) : 0 < (T.Z j a).card :=
  Finset.card_pos.mpr ⟨a, T.mem j a⟩

theorem logsize_nn (j : ℕ) (a : Label n) : 0 ≤ T.logsize j a :=
  log_nonneg (by exact_mod_cast (show 1 ≤ (T.Z j a).card from T.card_pos' j a))

theorem logsize_le (j : ℕ) (a : Label n) : T.logsize j a ≤ H n := by
  apply log_le_log (Nat.cast_pos.mpr (T.card_pos' j a))
  exact Nat.cast_le.mpr (by simpa [Label] using card_le_univ (T.Z j a))

theorem entropy_zero : T.entropy 0 = 0 := by
  have e : T.logsize 0 = fun _ => H n := by
    funext a
    simp [logsize, T.root, H, Label]
  rw [entropy, e, uconst, sub_self]

theorem entropy_le (j : ℕ) : T.entropy j ≤ H n :=
  sub_le_self _ (sum_nonneg fun a _ => mul_nonneg (uniform_nn a) (T.logsize_nn j a))

theorem gain_nn (j : ℕ) : 0 ≤ T.gain j := by
  apply sub_nonneg.mpr
  apply sub_le_sub_left
  apply avg_le uniform uniform_nn
  exact fun a => log_le_log (Nat.cast_pos.mpr (T.card_pos' _ _))
    (Nat.cast_le.mpr (card_le_card (T.nested _ _ (Nat.le_succ j) a)))

theorem gain_sum : ∑ j ∈ range T.N, T.gain j = T.entropy T.N := by
  unfold gain
  rw [sum_range_sub, entropy_zero, sub_zero]

theorem gain_end : T.gain T.N = 0 := by
  have e : T.logsize (T.N+1) = T.logsize T.N := by
    funext a
    rw [logsize, logsize, T.repeated a _ (Nat.le.step (T.horizon a).le),
      T.repeated a _ (T.horizon a).le]
  rw [gain, entropy, entropy, e, sub_self]

theorem d_nn (j : ℕ) : 0 ≤ T.d j :=
  by unfold d avg; exact sum_nonneg fun a _ => mul_nonneg (uniform_nn a) (sq_nonneg _)

theorem t_nn (j : ℕ) : 0 ≤ T.t j := by
  unfold t avg
  refine sum_nonneg fun a _ => mul_nonneg (uniform_nn a) ?_
  dsimp only
  split
  · unfold L; positivity
  · exact le_rfl
end Tree
end Betti
