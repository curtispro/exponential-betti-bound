import Betti.Minimum
import Betti.MixedGeometry

/-! The two one-level tests made directly on a global minimizer. -/
noncomputable section
namespace Betti.Tree
open Mixed Finset
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K]
variable (T : Tree n M) (i : ℕ) (e : Bool)

/-- Skip the old partition at depth i+1, leaving all other levels unchanged. -/
def next (i j : ℕ) := if j = i+1 then j+1 else j
def earlier (i : ℕ) (e : Bool) (m : ℕ) := if e = true ∧ m = i+2 then i+1 else m

theorem advance_stop (m : ℕ) : m ≤ next i (earlier i e m) := by
  unfold earlier next
  split_ifs <;> omega

theorem earlier_le (m : ℕ) : earlier i e m ≤ m := by
  unfold earlier
  split <;> omega

theorem next_mono {j k : ℕ} (h : j ≤ k) : next i j ≤ next i k := by
  unfold next
  split_ifs <;> omega

def jump : Tree n M where
  Z j := T.Z (next i j)
  mem _ := T.mem _
  same _ := T.same _
  nested _ _ h := T.nested _ _ (next_mono i h)
  N := T.N
  stop a := earlier i e (T.stop a)
  horizon a := (earlier_le i e _).trans_lt (T.horizon a)
  root a := by simp [next,T.root]
  repeated a j h := by
    have hh := advance_stop i e (T.stop a)
    exact (T.repeated a _ (hh.trans (next_mono i h))).trans (T.repeated a _ hh).symm
  X := T.X
  r := T.r
  rnn := T.rnn
  leaf a b h := by
    rw [T.repeated a _ (advance_stop i e _)] at h
    exact ⟨congrArg _ (T.leaf a b h).1,(T.leaf a b h).2⟩
  z j := T.z (next i j)
  onCell _ := T.onCell _
  best _ := T.best _
  D := T.D
  Dpos := T.Dpos
  diam := T.diam
  rle := T.rle

theorem jump_entropy (j : ℕ) :
    (T.jump i e).entropy j = T.entropy (next i j) := rfl

theorem jump_d {j : ℕ} (hj : j ≠ i+1) : (T.jump i e).d j = T.d j := by
  simp only [d,dev,jump,s,next,if_neg hj]

theorem jump_d_at : (T.jump i e).d (i+1) = T.d (i+2) / 4 := by
  rw [div_eq_inv_mul, d, d, ← avg_mul]
  congr 1
  funext a
  have he : (T.jump i e).z (i+1) a = T.z (i+2) a := by simp [jump,next]
  rw [dev, he, dev]
  change (dist (T.X a) (T.z (i+2) a) / T.s (i+1))^2 = _
  rw [T.scale_step (i+1)]
  ring

def jumpDelta : ℝ := T.gain (i+1) + T.d (i+2) / 4 - T.d (i+1)

theorem q_pos : 0 < q := by unfold q; positivity

theorem jump_costs (hi : i+1 < T.N) :
    (∑ j ∈ range T.N, (T.jump i e).costAt j) - (∑ j ∈ range T.N, T.costAt j) =
      q ^ (i+1) * T.jumpDelta i := by
  let A := q^i * (q/(1-q) * T.gain (i+1))
  let B := q^(i+1) * (T.d (i+2)/4 - T.d (i+1) - q/(1-q) * T.gain (i+1))
  have hp : ∀ j, (T.jump i e).costAt j - T.costAt j =
      (if j = i then A else 0) + (if j = i+1 then B else 0) := by
    intro j
    unfold costAt gain
    rw [jump_entropy,jump_entropy]
    by_cases hj : j = i
    · subst j
      rw [jump_d _ _ _ (by omega)]
      simp [A, next, gain]
      ring
    by_cases hk : j = i+1
    · subst j
      rw [jump_d_at]
      simp [B, next, gain]
      ring
    rw [jump_d _ _ _ hk, if_neg hj, if_neg hk]
    simp [next,hj,hk]
  rw [← sum_sub_distrib]
  simp_rw [hp]
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.mpr (by omega : i < T.N)),
    if_pos (mem_range.mpr hi)]
  unfold A B jumpDelta
  rw [pow_succ]
  have hq := sub_pos.mpr q_lt
  field_simp
  ring

theorem cell_avg (j : ℕ) (a : Label n) (v : Label n → ℝ) :
    avg (T.toCells.T j a) v = 1 / ((T.Z j a).card : ℝ) * (∑ x ∈ T.Z j a, v x) := by
  unfold avg Cells.T
  simp only [ite_mul, zero_mul, ← sum_filter]
  have h : univ.filter (fun b => b ∈ T.Z j a) = T.Z j a := by ext; simp
  rw [h, mul_sum]

theorem refined_spread (j : ℕ) : T.d (j+1) / 4 ≤ T.d j := by
  unfold d
  rw [div_eq_inv_mul, ← avg_mul, ← T.toCells.stationary (j+1) (fun a => 4⁻¹ * T.dev (j+1) a ^ 2),
    ← T.toCells.stationary (j+1) (fun a => T.dev j a ^ 2)]
  apply avg_le _ uniform_nn
  intro a
  rw [cell_avg,cell_avg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := div_le_div_of_nonneg_right (T.best (j+1) a (T.z j a)) (sq_nonneg (T.s j))
  rw [sum_div, sum_div] at h
  apply le_trans _ (le_trans h _)
  · apply sum_le_sum
    intro b hb
    rw [dev, ← T.onCell _ a b hb, T.scale_step]
    exact le_of_eq (by ring)
  · apply sum_le_sum
    intro b hb
    rw [dev, ← T.onCell _ a b (T.nested _ _ (Nat.le_succ j) a hb), div_pow]

def earlyDelta (a : Label n) :=
  ((1-q)*128*n) * (if i+2 = T.stop a then (1:ℝ) else 0) -
    (q-1/4) * (if i+2 = T.stop a then L * T.R a ^ 2 else 0)

theorem jump_price (a : Label n) :
    (T.jump i true).price a - T.price a = q ^ (i+1) * T.earlyDelta i a := by
  have he (j : ℕ) : (T.jump i true).s j = T.s j := rfl
  have hs : (T.jump i true).stop a = earlier i true (T.stop a) := rfl
  have hr : (T.jump i true).r a = T.r a := rfl
  unfold price earlyDelta R
  rw [hs, he, hr]
  by_cases h : i+2 = T.stop a
  · rw [← h, show earlier i true (i+2) = i+1 from by simp [earlier],
      T.scale_step (i+1), pow_succ q (i+1)]
    simp only [if_true]
    ring
  · simp [earlier,h,Ne.symm h]

variable (proj : H₂ K M →ₗ[K] Space n K)

theorem jump_test (h : T.Minimal proj) (hi : i+1 < T.N) :
    0 ≤ q^(i+1) * T.jumpDelta i +
      avg uniform (fun a => (T.jump i e).price a - T.price a) := by
  have hc := h.2 (T.jump i e) rfl h.1
  rw [← T.jump_costs i e hi,avg_sub]
  have hn : (T.jump i e).N = T.N := rfl
  unfold cost at hc
  rw [hn] at hc
  linarith only [hc]

theorem advance_of_minimal (h : T.Minimal proj) (j : ℕ) (hj : j < T.N) (hj0 : j ≠ 0) :
    T.d j ≤ T.gain j + T.d (j+1)/4 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have he : (T.jump i false).price = T.price := by
    funext a
    simp [price,R,s,jump,earlier]
  have ht := T.jump_test i false proj h hj
  simp only [he, sub_self, uconst, add_zero] at ht
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (pow_pos q_pos _))

theorem stop_of_minimal (h : T.Minimal proj) (j : ℕ) (hj : j < T.N) (hj2 : 2 ≤ j) :
    (1 - q/2)*T.t j ≤ (2*q-1) * 128*n*T.p j + 2*q*T.gain (j-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hj2
  have ht := T.jump_test i true proj h (by omega)
  simp_rw [jump_price] at ht
  rw [avg_mul, ← mul_add] at ht
  have hh := nonneg_of_mul_nonneg_right ht (pow_pos q_pos _)
  unfold earlyDelta jumpDelta at hh
  rw [avg_sub,avg_mul,avg_mul] at hh
  change 0 ≤ T.gain (i+1) + T.d (i+2)/4 - T.d (i+1) +
    ((1-q)*128*n*T.p (i+2) - (q-1/4)*T.t (i+2)) at hh
  have hr := T.refined_spread (i+1)
  rw [show i + 2 - 1 = i+1 from rfl]
  linarith only [mul_nonneg q_nonneg hh,
    mul_le_mul_of_nonneg_left hr q_nonneg,
    congrArg (fun t : ℝ => t * n * T.p (i+2)) q_sq,
    congrArg (fun t : ℝ => t * T.t (i+2)) q_sq]

end Betti.Tree
