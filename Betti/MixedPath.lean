import Betti.Mixed

/-!
# The path estimate, including paths already stopped

All entries in columns k of a path are divided by s_i s_k, where i is
the earlier level. This makes the error kernel exactly `pathKernel`.
In particular even after a path stops, its normalized terminal value
doubles at the next step.
-/

open Finset
noncomputable section
namespace Betti.Mixed

/-- The denominator of the weighted mean, divided by the final weight.
Here r = q/2 = 2^(-3/2). -/
def denom (i k : ℕ) : ℝ := ∑ a ∈ range (k-i+1), (q/2)^a

theorem denom_pos (i k : ℕ) : 0 < denom i k := by
  have h : (q/2)^0 ≤ denom i k :=
    single_le_sum (f := fun a => (q/2)^a)
      (fun a _ => pow_nonneg (div_nonneg q_nonneg (by norm_num)) a)
      (mem_range.mpr (Nat.zero_lt_succ _))
  rw [pow_zero] at h
  exact lt_of_lt_of_le zero_lt_one h

/-- Coefficient of the old mean in the next mean, before normalizing. -/
def beta (i k : ℕ) : ℝ := (q/2) * denom i k / denom i (k+1)

theorem beta_nn (i k : ℕ) : 0 ≤ beta i k :=
  div_nonneg (mul_nonneg (div_nonneg q_nonneg (by norm_num)) (denom_pos i k).le)
    (denom_pos i (k+1)).le

theorem beta_le (i k : ℕ) : beta i k ≤ q/2 := by
  unfold beta
  rw [div_le_iff₀ (denom_pos _ _)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg q_nonneg (by norm_num))
  unfold denom
  apply sum_le_sum_of_subset_of_nonneg
  · exact range_mono (by omega)
  · exact fun a _ _ => pow_nonneg (div_nonneg q_nonneg (by norm_num)) a

theorem beta_le_one (i k : ℕ) : beta i k ≤ 1 :=
  (beta_le i k).trans (by linarith only [q_lt])

/-- The normalized running weighted mean starting at level i. -/
def mean (i : ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | k+1 => if i ≤ k then 2 * beta i k * mean i f k + (1 - beta i k) * f (k+1)
           else f (k+1)

theorem mean_start (i : ℕ) (f : ℕ → ℝ) : mean i f i = f i := by
  cases i with
  | zero => rfl
  | succ j => rw [mean, if_neg (by omega)]

theorem mean_succ {i k : ℕ} (f : ℕ → ℝ) (hk : i ≤ k) :
    mean i f (k+1) = 2 * beta i k * mean i f k + (1 - beta i k) * f (k+1) := by
  rw [mean, if_pos hk]

theorem pathKernel_diag (h : ℕ) : pathKernel h h = 1 := by
  simp [pathKernel, K]

theorem pathKernel_step (h k : ℕ) :
    q * pathKernel h k ≤ pathKernel (h+1) k := by
  by_cases hk : k ≤ h
  · have he : pathKernel h k = q^(h-k) := by
      rcases hk.eq_or_lt with h' | h'
      · subst k
        simp [pathKernel_diag]
      · simp [pathKernel, K, show ¬ h ≤ k by omega, show k + 1 ≤ h by omega]
    rw [he]
    simp only [pathKernel, K, Nat.add_zero, if_neg (show ¬h+1 ≤ k by omega),
      if_pos (show k+1 ≤ h+1 by omega), zero_add, show h+1-k = h-k+1 by omega,
      pow_succ, mul_comm]
    exact le_rfl
  · have he : pathKernel h k = (1/2)^(k-h) := by
      simp [pathKernel, K, show h ≤ k by omega, show ¬k+1 ≤ h by omega]
    have he' : pathKernel (h+1) k = (1/2)^(k-(h+1)) := by
      simp [pathKernel, K, show h+1 ≤ k by omega, show ¬k ≤ h by omega]
    rw [he, he', show k-h = k-(h+1)+1 by omega, pow_succ]
    have hp : 0 ≤ (1/2 : ℝ)^(k-(h+1)) := pow_nonneg (by norm_num) _
    linarith only [hp, mul_le_mul_of_nonneg_right q_lt.le hp]

def future (N : ℕ) (B : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ k ∈ range N, K (1/2) 0 h k * B k

theorem future_step (N : ℕ) (B : ℕ → ℝ) {h : ℕ} (hh : h < N) :
    future N B h = B h + (1/2) * future N B (h+1) := by
  have single : B h = ∑ k ∈ range N, if h = k then B k else 0 := by
    simp [hh]
  unfold future
  conv_rhs =>
    lhs
    rw [single]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rcases lt_trichotomy k h with hk | hk | hk
  · simp [K, show ¬h ≤ k by omega, show ¬h+1 ≤ k by omega, show h ≠ k by omega]
  · subst k
    simp [K]
  · simp only [K, Nat.add_zero, if_pos hk.le, if_neg hk.ne, if_pos (show h+1 ≤ k by omega),
      zero_add, show k-h = k-(h+1)+1 by omega, pow_succ]
    ring

theorem future_nn (N : ℕ) {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k) (h : ℕ) :
    0 ≤ future N B h :=
  sum_nonneg fun k _ => mul_nonneg (K_nonneg (by norm_num) _ _ _) (hB k)

/-- Normalized data on one path. The variation is only assumed until
the actual stop. No bound on the post-stop difference is assumed. -/
structure Path (N i : ℕ) where
  m : ℕ
  depth : m ≤ N
  f : ℕ → ℝ
  last : ℕ → ℝ
  B : ℕ → ℝ
  error_nn : ∀ k, 0 ≤ B k
  scale : ∀ k, last (k+1) = 2 * last k
  stopped : ∀ k, m ≤ k → f k = last k
  vary : ∀ k, i ≤ k → k < m → mean i f k - (1/2) * f (k+1) ≤ B k

namespace Path
variable {N i : ℕ} (x : Path N i)

def gap (h : ℕ) : ℝ := mean i x.f h - x.last h

theorem move {k : ℕ} (hk : i ≤ k) (hm : k < x.m) :
    x.gap k ≤ x.B k + (1/2) * x.gap (k+1) := by
  unfold gap
  rw [mean_succ _ hk, x.scale]
  have hs := mul_le_mul_of_nonneg_left (x.vary k hk hm)
    (sub_nonneg.mpr (beta_le_one i k))
  linarith only [hs, mul_nonneg (beta_nn i k) (x.error_nn k)]

theorem last_move {k : ℕ} (hk : i ≤ k) (hm : k+1 = x.m) : x.gap k ≤ x.B k := by
  have h := x.vary k hk (by omega)
  rw [x.stopped (k+1) hm.ge, x.scale] at h
  unfold gap
  linarith only [h]

theorem post_stop {k : ℕ} (hk : i ≤ k) (hm : x.m ≤ k+1) :
    x.gap (k+1) = 2 * beta i k * x.gap k := by
  unfold gap
  rw [mean_succ _ hk, x.stopped (k+1) hm, x.scale]
  ring

theorem before {h : ℕ} (hi : i ≤ h) (hm : h < x.m) : x.gap h ≤ future N x.B h := by
  have hle : h ≤ x.m - 1 := by omega
  have hp : 0 < x.m := by omega
  revert hi hm
  induction hle using Nat.decreasingInduction with
  | self =>
    intro hi hm
    rw [future_step N x.B (hm.trans_le x.depth)]
    exact (x.last_move hi (by omega)).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (future_nn N x.error_nn _)))
  | of_succ k hle ih =>
    intro hi hm
    rw [future_step N x.B (hm.trans_le x.depth)]
    exact (x.move hi hm).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) (by norm_num)))


/-- Inequality (14), divided by s_i s_h. The induction goes down to
the stopping level from below and up from the stop thereafter. -/
theorem telescope {h : ℕ} (hi : i ≤ h) :
    x.gap h ≤ ∑ k ∈ range N, pathKernel h k * x.B k := by
  have active : ∀ j, i ≤ j → j < x.m →
      x.gap j ≤ ∑ k ∈ range N, pathKernel j k * x.B k := by
    intro j hi' hm
    refine (x.before hi' hm).trans ?_
    apply sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (K_nonneg q_nonneg _ _ _)) (x.error_nn _)
  induction h, hi using Nat.le_induction with
  | base =>
    by_cases hm : i < x.m
    · exact active i le_rfl hm
    · rw [gap, mean_start, x.stopped _ (le_of_not_gt hm), sub_self]
      exact sum_nonneg fun k _ => mul_nonneg (pathKernel_nn i k) (x.error_nn k)
  | succ h hi ih =>
    by_cases hm : h+1 < x.m
    · exact active (h+1) (by omega) hm
    · rw [x.post_stop hi (le_of_not_gt hm)]
      have hnn : 0 ≤ ∑ k ∈ range N, pathKernel h k * x.B k :=
        sum_nonneg fun k _ => mul_nonneg (pathKernel_nn _ _) (x.error_nn _)
      refine (mul_le_mul_of_nonneg_left ih (mul_nonneg (by norm_num) (beta_nn i h))).trans ?_
      refine (mul_le_mul_of_nonneg_right (show 2 * beta i h ≤ q by
        linarith only [beta_le i h]) hnn).trans ?_
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (pathKernel_step _ _) (x.error_nn _)

end Path

/-- Finite weighted integration. It can be used on the finite joint law of
all the labels because the Gaussian itself never occurs in (14)–(15). -/
def avg {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (v : Ω → ℝ) : ℝ := ∑ ω, μ ω * v ω

section
variable {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)

theorem avg_add (v w : Ω → ℝ) :
    avg μ (fun ω => v ω + w ω) = avg μ v + avg μ w := by
  simp [avg, mul_add, sum_add_distrib]

theorem avg_sub (v w : Ω → ℝ) :
    avg μ (fun ω => v ω - w ω) = avg μ v - avg μ w := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (a : ℝ) (v : Ω → ℝ) :
    avg μ (fun ω => a * v ω) = a * avg μ v := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum {ι : Type*} (s : Finset ι) (v : ι → Ω → ℝ) :
    avg μ (fun ω => ∑ j ∈ s, v j ω) = ∑ j ∈ s, avg μ (v j) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]

theorem avg_le {v w : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (h : ∀ ω, v ω ≤ w ω) :
    avg μ v ≤ avg μ w :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hμ ω)

theorem avg_mixed_mean {N i : ℕ} (x : Ω → Path N i) (base : ℕ → ℝ)
    (scale : ∀ k, base (k+1) = 2 * base k)
    {h : ℕ} (hi : i ≤ h)
    (cancel : ∀ k, i ≤ k → k ≤ h → avg μ (fun ω => (x ω).f k) = base k) :
    avg μ (fun ω => mean i (x ω).f h) = base h := by
  induction h, hi using Nat.le_induction with
  | base =>
    simp only [mean_start]
    exact cancel i le_rfl le_rfl
  | succ h hi ih =>
    simp only [mean_succ _ hi]
    rw [avg_add, avg_mul, avg_mul, ih (fun k hk h' => cancel k hk (by omega)),
      cancel (h+1) (by omega) le_rfl, scale]
    ring

theorem pair_of_paths {N i h : ℕ} {d t : ℕ → ℝ}
    (x : Ω → Path N i) (base : ℕ → ℝ) (off : ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hi : i ≤ h)
    (scale : ∀ k, base (k+1) = 2 * base k)
    (cancel : ∀ k, i ≤ k → k ≤ h → avg μ (fun ω => (x ω).f k) = base k)
    (hinge : off ≤ K (1/2) 1 i h * (4 * d h) + base h -
      avg μ (fun ω => (x ω).last h))
    (err : ∀ k < N, avg μ (fun ω => (x ω).B k) ≤ error N d t i k) :
    off ≤ pairBound N d t i h := by
  have hm := avg_le μ hμ (fun ω => (x ω).telescope hi)
  simp only [Path.gap] at hm
  rw [avg_sub, avg_mixed_mean μ x base scale hi cancel,
    avg_sum μ (range N) (fun k ω => pathKernel h k * (x ω).B k)] at hm
  have hb : base h - avg μ (fun ω => (x ω).last h) ≤
      ∑ k ∈ range N, pathKernel h k * error N d t i k := by
    refine hm.trans (sum_le_sum fun k hk => ?_)
    rw [avg_mul]
    exact mul_le_mul_of_nonneg_left (err k (mem_range.mp hk)) (pathKernel_nn h k)
  unfold pairBound
  linarith only [hinge, hb]

end
end Betti.Mixed
