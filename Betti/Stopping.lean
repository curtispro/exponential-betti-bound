import Betti.Unmarked
import Betti.MixedGeometry
import Betti.Branch

/-!
# Stopping entropy on a labeled tree

The local comparison used is stated explicitly in `Contraction`. It tests
individual possible replacement centers, before conditioning. The bound
sums over all nodes by resampling a label in its cell.
-/
noncomputable section
namespace Betti.Tree
open Finset Real Mixed Marked Unmarked
open scoped Classical

variable {n : ℕ} {M : Type*} [MetricSpace M] (T : Tree n M)

def hit (h : ℕ) (a : Label n) : ℝ :=
  if h ∈ criticalWindows (T.X a) (2^60 * T.D) (radius n) then 1 else 0

def hitProb (h : ℕ) (a : Label n) : ℝ := avg (T.toCells.T h a) (T.hit h)

def cellD (h : ℕ) (a : Label n) (j : ℕ) : ℝ :=
  avg (T.toCells.T h a) fun b => T.dev j b ^ 2

/-- A normalized comparison with contracting the entire node to a chain
ending at the specified admissible center. Both sides use units of u_h.
This hypothesis applies only to nodes with a stopping child. -/
def Contraction : Prop :=
  ∀ h < T.N, ∀ a, 0 < T.stopFreq h a → T.hitProb h a < 1/2^24 →
    ∀ b ∈ T.Z h a, T.hit h b = 0 →
      q * binEntropy (T.stopFreq h a) ≤
        ∑ j ∈ range h, (q^(h-j))⁻¹ * (T.dev j b^2 - T.cellD h a j)

theorem nextStop_mem (h : ℕ) (a : Label n) : T.stopFreq h a ∈ Set.Icc (0:ℝ) 1 :=
  freq_mem _ _

theorem nextStop_sum : (∑ h ∈ range T.N, avg uniform (T.stopFreq h)) ≤ 1 := by
  simp_rw [T.stopFreq_eq]
  exact (T.sum_later (T.p_nn 0) T.p_end).trans_eq T.p_sum

theorem hit_prob_nn (h : ℕ) (a : Label n) : 0 ≤ T.hitProb h a := by
  unfold hitProb avg hit
  apply sum_nonneg
  intro b _
  apply mul_nonneg (T.toCells.T_nn h a b)
  split <;> norm_num

theorem all_hits (hn : 1 ≤ n) (comp : HingeComparison n M) :
    (∑ h ∈ range T.N, avg uniform (T.hitProb h)) ≤ budget n * (1 / 2^24) := by
  have he (h : ℕ) : avg uniform (T.hitProb h) = avg uniform (T.hit h) :=
    T.toCells.stationary h (T.hit h)
  simp_rw [he]
  rw [← avg_sum]
  refine le_trans ?_ (uconst n (budget n * (1 / 2^24))).le
  apply avg_le _ uniform_nn
  intro a
  obtain ⟨c⟩ := comp (T.X a)
  have hp : 0 < 2^60 * T.D := mul_pos (by norm_num) T.Dpos
  obtain ⟨hf,hb⟩ := critical_window_count c hp (radius_ge_one n)
  refine le_trans ?_ (hb.trans (budget_dominates hn))
  rw [Set.ncard_eq_toFinset_card _ hf]
  unfold hit
  rw [sum_boole]
  apply Nat.cast_le.mpr
  exact card_le_card fun i hi => hf.mem_toFinset.mpr (mem_filter.mp hi).2

theorem cellD_nn (h : ℕ) (a : Label n) (j : ℕ) : 0 ≤ T.cellD h a j := by
  unfold cellD avg
  exact sum_nonneg fun b _ => mul_nonneg (T.toCells.T_nn h a b) (sq_nonneg _)

theorem dev_rescale {j h : ℕ} (hj : j ≤ h) (b : Label n) :
    (q^(h-j))^2 * T.dev h b = dist (T.X b) (T.z h b) / T.s j := by
  rw [← pow_mul, mul_comm (h-j), pow_mul, q_sq, ← T.ratio hj, dev]
  have := T.s_pos h
  have := T.s_pos j
  field_simp

theorem cellCharge (hc : T.Contraction) (h : ℕ) (hh : h < T.N) (a : Label n)
    (hs : T.hitProb h a < 1/2^24) :
    binEntropy (T.stopFreq h a) ≤ (1/512) * charge T.N h (T.cellD h a) := by
  have hp := T.nextStop_mem h a
  rcases hp.1.eq_or_lt with he|he
  · rw [← he,Real.binEntropy_zero]
    exact mul_nonneg (by norm_num) (charge_nn _ _ (T.cellD_nn h a))
  let c := fun j => dist (T.z h a) (T.z j a) / T.s j
  refine local_cost T.toCells h a T.N hh (T.hit h) T.dev c
    (Real.binEntropy_nonneg hp.1 hp.2) ?_ hs.le
    (fun j => div_nonneg dist_nonneg (T.s_pos j).le)
    (fun j b => div_nonneg dist_nonneg (T.s_pos j).le) ?_ ?_ (hc h hh a he hs)
  · intro b
    unfold hit
    split <;> simp
  · intro j hj b hb
    unfold c
    rw [T.dev_rescale hj.le, dev, ← T.onCell h a b hb,
      ← T.onCell j a b (T.nested j h hj.le a hb), ← add_div, add_comm (dist _ _)]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (T.s_pos j).le
  · intro j hj b hb
    unfold c
    rw [T.dev_rescale hj.le, dev, ← T.onCell h a b hb,
      ← T.onCell j a b (T.nested j h hj.le a hb), ← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle_left _ _ _ |>.trans_eq (add_comm _ _))
      (T.s_pos j).le

theorem charge_average (h : ℕ) :
    avg uniform (fun a => charge T.N h (T.cellD h a)) = charge T.N h T.d := by
  unfold charge cellD d
  rw [avg_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [avg_mul,avg_add,Cells.stationary,Cells.stationary]

/-- Either the interval is charged to critical hits and stopping labels,
or it is charged to ancestor spread. These are pointwise costs. -/
theorem stopping_cell (hn : 1 ≤ n) (hc : T.Contraction)
    (h : ℕ) (hh : h < T.N) (a : Label n) :
    binEntropy (T.stopFreq h a) ≤
      log (budget n) * T.stopFreq h a + (2^24 / budget n) * T.hitProb h a +
      (1/512) * charge T.N h (T.cellD h a) := by
  have hA : 0 < budget n := zero_lt_one.trans_le (budget_ge_one hn)
  have hp := T.nextStop_mem h a
  rcases lt_or_ge (T.hitProb h a) (1/2^24) with hs|hs
  · refine (T.cellCharge hc h hh a hs).trans (le_add_of_nonneg_left ?_)
    exact add_nonneg (mul_nonneg (Real.log_nonneg (budget_ge_one hn)) hp.1)
      (mul_nonneg (by positivity) (T.hit_prob_nn h a))
  · have hfrac : 1 / budget n ≤ 2^24 / budget n * T.hitProb h a := by
      calc
        _ = 2^24 / budget n * (1/2^24) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
    have hnn := charge_nn T.N h (T.cellD_nn h a)
    linarith only [entropy_tangent hp.1 hp.2 hA,hfrac,hnn]

theorem stopping_level (hn : 1 ≤ n) (hc : T.Contraction) (h : ℕ) (hh : h < T.N) :
    T.bits h ≤ log (budget n) * avg uniform (T.stopFreq h) +
      (2^24 / budget n) * avg uniform (T.hitProb h) + (1/512) * charge T.N h T.d := by
  have he := avg_le uniform uniform_nn (T.stopping_cell hn hc h hh)
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_mul,T.charge_average] at he
  exact he

/-- Stopping cost estimate on the whole tree. -/
theorem stopping_sharp (hn : 1 ≤ n) (comp : HingeComparison n M) (hc : T.Contraction) :
    T.bitSum ≤ 100 * (n:ℝ) + T.spread / 64 := by
  have hA : 0 < budget n := zero_lt_one.trans_le (budget_ge_one hn)
  have all := sum_le_sum (s := range T.N)
    (fun j hj => T.stopping_level hn hc j (mem_range.mp hj))
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at all
  refine all.trans ?_
  have hhit := mul_le_mul_of_nonneg_left (T.all_hits hn comp)
    (by positivity : (0:ℝ) ≤ 2^24 / budget n)
  have he : 2^24 / budget n * (budget n * (1/2^24)) = 1 := by field_simp
  rw [he] at hhit
  have hs := mul_le_mul_of_nonneg_left T.nextStop_sum (Real.log_nonneg (budget_ge_one hn))
  unfold spread
  linarith only [hhit, hs, budget_log_bound hn, charge_sum T.N T.d T.d_nn]

theorem stopping_bound (hn : 1 ≤ n) (comp : HingeComparison n M) (hc : T.Contraction) :
    T.bitSum ≤ 101 * (n:ℝ) + T.spread / 32 := by
  have hnn : 0 ≤ T.spread := sum_nonneg (fun i _ => T.d_nn i)
  linarith only [T.stopping_sharp hn comp hc,hnn,Nat.cast_nonneg (α := ℝ) n]

end Betti.Tree
