import Betti.Threshold
import Betti.Mixed

/-! Deterministic estimates for the finite quotient at the first forbidden
rank. We work with normalized level costs and a finite horizon N. In this
file all radii at leaves and all distances at levels are divided by their
corresponding scales. -/
noncomputable section
namespace Betti
open Finset Real
open Mixed (q q_bound q_nonneg q_lt q_sq)
variable {n : ℕ}

/-- Consequences to be obtained by comparing with one-level changes to the
tree. The sequences are normalized as in Section 5, with p the depth law.
The zero sentinel d N accounts for the tail after the last split. -/
structure LevelTests (n N : ℕ) (d t : ℕ → ℝ) where
  h : ℕ → ℝ
  p : ℕ → ℝ
  early : ℕ → ℝ
  hN : h N = 0
  dN : d N = 0
  d0 : d 0 ≤ 1
  h0 : 0 ≤ h 0
  hnn : ∀ i, 0 ≤ h i
  pnn : ∀ i, 0 ≤ p i
  enn : ∀ i, 0 ≤ early i
  hsum : ∑ i ∈ range N, h i ≤ H n
  psum : ∑ i ∈ range N, p i ≤ 1
  esum : ∑ i ∈ range N, early i ≤ 4
  advance : ∀ i < N, i ≠ 0 → d i ≤ h i + d (i+1) / 4
  stop : ∀ i < N, i ≠ 0 → (1 - q/2) * (t i - early i) ≤
    (2*q - 1) * 128 * n * p i + 2*q*h (i-1)
  first : t 0 ≤ early 0

namespace LevelTests
variable {N : ℕ} {d t : ℕ → ℝ} (c : LevelTests n N d t)

include c in
theorem spread (hd : ∀ i, 0 ≤ d i) :
    ∑ i ∈ range N, d i ≤ 1 + 4/3 * H n := by
  have step : ∀ i ∈ range N, d i ≤ (if i = 0 then d 0 else 0) + c.h i + d (i+1)/4 := by
    intro i hi
    split
    · subst i; linarith [c.h0, hd 1]
    · simpa using c.advance i (mem_range.mp hi) ‹_›
  have ha := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, ← sum_div] at ha
  have hs : (∑ i ∈ range N, d (i+1)) + d 0 = (∑ i ∈ range N, d i) + d N :=
    (sum_range_succ' d N).symm.trans (sum_range_succ d N)
  have hz : (∑ i ∈ range N, if i = 0 then d 0 else 0) ≤ d 0 := by
    simp only [sum_ite_eq']
    split
    · exact le_rfl
    · exact hd 0
  linarith only [ha, hs, hz, c.hsum, c.d0, c.dN]

include c in
theorem radius :
    ∑ i ∈ range N, t i ≤ 4 + 128 * n + 3 * H n := by
  let prev (i : ℕ) := if i = 0 then 0 else c.h (i-1)
  have hp : (∑ i ∈ range N, prev i) ≤ H n := by
    have hp' : ∑ i ∈ range (N+1), prev i = ∑ i ∈ range N, c.h i := by
      rw [sum_range_succ']
      simp [prev]
    apply le_trans _ (hp'.le.trans c.hsum)
    apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _))
    intro i _ _
    unfold prev
    split
    · exact le_rfl
    · exact c.hnn _
  have step : ∀ i ∈ range N, t i ≤ c.early i + (128 * (n:ℝ)) * c.p i + 3 * prev i := by
    intro i hi
    by_cases hz : i = 0
    · subst i
      simp only [prev, if_true]
      linarith [c.first, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (c.pnn 0)]
    simp only [prev, if_neg hz]
    apply le_of_mul_le_mul_left _ (show 0 < 1 - q/2 by linarith [q_bound])
    have hp₁ := mul_nonneg (sub_nonneg.mpr q_bound)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (c.pnn i))
    have hh₁ := mul_nonneg (sub_nonneg.mpr q_bound) (c.hnn (i-1))
    linarith only [c.stop i (mem_range.mp hi) hz, hp₁, hh₁,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (c.pnn i), c.hnn (i-1)]
  have ha := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at ha
  linarith only [ha, hp, c.esum, mul_le_mul_of_nonneg_left c.psum (Nat.cast_nonneg (α := ℝ) n)]

end LevelTests

/-- Fixed-parameter version of the large-leaf comparison. The test rank
allows a pointwise Young inequality in place of Cauchy-Schwarz across leaves. -/
def leafCost (N m : ℕ) (R : ℝ) (d : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range N, Mixed.K q 0 j m * (4 * R * d j + 4 * R ^ 2)

theorem leafCost_le (N m : ℕ) (R : ℝ) (d : ℕ → ℝ) :
    10^16 * leafCost N m R d ≤ (∑ j ∈ range N, d j ^ 2) + L * R ^ 2 := by
  have b : (∑ j ∈ range N, Mixed.K q 0 j m) ≤ 4 := by
    refine (Mixed.K_col q_nonneg q_lt 0 N m).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr q_lt), pow_zero]
    linarith [q_bound]
  have hy : ∀ j ∈ range N, 10^16 * (Mixed.K q 0 j m * (4 * R * d j + 4 * R ^ 2)) ≤
      d j ^ 2 + Mixed.K q 0 j m * ((4 * (10:ℝ)^32 + 4 * 10^16) * R^2) := by
    intro j _
    have hk : Mixed.K q 0 j m ≤ 1 := by
      unfold Mixed.K
      split
      · exact pow_le_one₀ q_nonneg q_lt.le
      · exact zero_le_one
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (d j)),
      mul_nonneg (Mixed.K_nonneg q_nonneg 0 j m) (sq_nonneg (d j - 2 * 10^16 * R))]
  unfold leafCost
  rw [mul_sum]
  refine (sum_le_sum hy).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  apply add_le_add_left
  unfold L
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg R), sq_nonneg R]

theorem leaf_log_le {N m : ℕ} {R B : ℝ} {d : ℕ → ℝ}
    (hn : 1 ≤ (n:ℝ)) (hB : B ≤ H n)
    (modify : 40 * (n:ℝ) < B → (n:ℝ) ≤ leafCost N m R d) :
    B ≤ 40 * (n:ℝ) + ((∑ j ∈ range N, d j ^ 2) + L * R ^ 2) / 50 := by
  by_cases h : 40 * (n:ℝ) < B
  · linarith only [hn, hB, (H_bounds n).2, modify h, leafCost_le N m R d]
  · have hs : 0 ≤ ∑ j ∈ range N, d j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    unfold L
    linarith [sq_nonneg R]
