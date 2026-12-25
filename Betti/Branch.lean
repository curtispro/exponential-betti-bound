import Betti.TreeBounds
import Betti.Marked

/-! Branching entropy from cellwise cost comparisons. Splitting distortion
between the continuing and terminating labels prevents double charging. -/
noncomputable section
namespace Betti
open Finset Real Mixed

/-- The three local inputs are the coding inequality (8), the lattice
charge from Section 13, and one comparison with a repartitioned node (9a).
The terms e₀ and e₁ are squared errors in units of the parent scale.
B includes the probability of stopping and r² denotes the corresponding
truncated mean, measured at the child scale. -/
structure NodeTest (n : ℕ) (branch stop r₂ G : ℝ) where
  Q : ℝ
  e₀ : ℝ
  e₁ : ℝ
  B : ℝ
  Qnn : 0 ≤ Q
  contNN : 0 ≤ e₀
  code : Q + e₀ + e₁ ≤ 11000 * G
  lattice : B ≤ stop * (((n:ℝ) + 1) * log (3 * L) + 2 * (n+1:ℝ)/L^2) +
    8 * e₁ + 2 * r₂
  change : branch ≤ (2 + √2) * Q + binEntropy stop + B + 4 * e₀ +
    (r₂ + 8 * (n:ℝ) * stop)

theorem NodeTest.bound {n : ℕ} {b p R G : ℝ} (z : NodeTest n b p R G)
    (hn : 1 ≤ (n:ℝ)) (hp : 0 ≤ p) :
    b ≤ 88000 * G + binEntropy p + (256 * (n:ℝ)) * p + 3 * R := by
  have hc : ((n:ℝ) + 1) * log (3 * L) + 2 * (n+1:ℝ)/L^2 ≤ 248 * n := by
    have h₁ := mul_le_mul_of_nonneg_left L_log (by linarith : 0 ≤ (n:ℝ) + 1)
    have h₂ := div_le_self (by positivity : 0 ≤ 2 * (n+1:ℝ)) (by unfold L; norm_num : 1 ≤ L^2)
    linarith only [h₁, h₂, hn]
  have h₂ : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
  linarith only [mul_le_mul_of_nonneg_left hc hp, mul_le_mul_of_nonneg_right h₂ z.Qnn,
    z.Qnn, z.contNN, z.code, z.lattice, z.change]

namespace Tree
variable {n : ℕ} {M : Type*} [MetricSpace M] (T : Tree n M)

def stopFreq (j : ℕ) (a : Label n) :=
  Marked.freq (T.Z j a) (fun b => T.stop b = j+1)

def stopRad (j : ℕ) (a : Label n) :=
  avg (T.toCells.T j a) (fun b => if j+1 = T.stop b then T.R b ^ 2 else 0)

def nodeGain (j : ℕ) (a : Label n) :=
  avg (T.toCells.T j a) (fun b => T.logsize j b - T.logsize (j+1) b)

def bits (j : ℕ) := avg uniform fun a => binEntropy (T.stopFreq j a)
def bitSum := ∑ j ∈ range T.N, T.bits j

theorem nodeGain_eq (j : ℕ) : avg uniform (T.nodeGain j) = T.gain j := by
  unfold nodeGain
  rw [Cells.stationary, avg_sub, gain, entropy, entropy]
  ring

theorem stopFreq_eq (j : ℕ) : avg uniform (T.stopFreq j) = T.p (j+1) := by
  have h : T.stopFreq j = fun a => avg (T.toCells.T j a)
      (fun b => if j+1 = T.stop b then (1:ℝ) else 0) := by
    funext a
    unfold stopFreq Marked.freq avg Cells.T
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [sum_const, nsmul_eq_mul, mul_one_div]
    congr 2
    apply congrArg Finset.card
    ext b
    simp [eq_comm, and_comm]
  rw [h, Cells.stationary]
  rfl

theorem stopRad_eq (j : ℕ) : avg uniform (T.stopRad j) = L⁻¹ * T.t (j+1) := by
  unfold stopRad t
  rw [Cells.stationary, ← avg_mul]
  congr 1
  funext b
  dsimp only
  split
  · rw [inv_mul_cancel_left₀ (by unfold L; norm_num : L ≠ 0)]
  · simp

theorem sum_later {f : ℕ → ℝ} (hnn : 0 ≤ f 0) (hend : f T.N = 0) :
    ∑ i ∈ range T.N, f (i+1) ≤ ∑ i ∈ range T.N, f i := by
  have h := (sum_range_succ' f T.N).symm.trans (sum_range_succ f T.N)
  linarith

theorem p_end : T.p T.N = 0 := by
  unfold p
  have h : ∀ a, T.N ≠ T.stop a := fun a => (T.horizon a).ne'
  simp [h, uconst]

theorem t_end : T.t T.N = 0 := by
  unfold t
  have h : ∀ a, T.N ≠ T.stop a := fun a => (T.horizon a).ne'
  simp [h, uconst]

theorem branching (hn : 1 ≤ (n:ℝ)) (G : ℕ → Label n → ℝ)
    (tests : ∀ j < T.N, ∀ a, NodeTest n (T.nodeGain j a)
      (T.stopFreq j a) (T.stopRad j a) (G j a)) :
    T.entropy T.N ≤ 88000 * (∑ j ∈ range T.N, avg uniform (G j)) +
      T.bitSum + 256 * n + 3 * (L⁻¹ * T.terminal) := by
  have h : ∀ j ∈ range T.N, T.gain j ≤ 88000 * avg uniform (G j) +
      T.bits j + 256 * n * T.p (j+1) + 3 * (L⁻¹ * T.t (j+1)) := by
    intro j hj
    have h' := avg_le uniform uniform_nn (fun a =>
      (tests j (mem_range.mp hj) a).bound hn (Marked.freq_mem _ _).1)
    rw [T.nodeGain_eq, avg_add, avg_add, avg_add, avg_mul, avg_mul, avg_mul,
      T.stopFreq_eq, T.stopRad_eq] at h'
    exact h'
  have hs := sum_le_sum h
  rw [T.gain_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  have hp := (T.sum_later (T.p_nn 0) T.p_end).trans_eq T.p_sum
  have ht := T.sum_later (T.t_nn 0) T.t_end
  unfold terminal bitSum
  linarith only [hs, mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left ht (by unfold L; positivity : 0 ≤ L⁻¹)]
end Tree
end Betti
