import Betti.Stopping

/-!
# Comparing with one chain

Choose an even chain length, so the cost of a chain ending at radius
s_h / R has no fractional powers. The old stopping child's terminal cost
covers this entire charge. The old first entropy increment pays for the
binary stopping bit.
-/

noncomputable section
namespace Betti.Tree

open Finset Real Mixed Marked Unmarked
open scoped Classical

variable {n : ℕ} {M : Type*} [MetricSpace M] (T : Tree n M)

theorem freq_eq_avg (h : ℕ) (a : Label n) (E : Label n → Prop) [DecidablePred E] :
    freq (T.Z h a) E = avg (T.toCells.T h a) (fun b => if E b then 1 else 0) := by
  unfold Marked.freq avg Cells.T
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [sum_const, nsmul_eq_mul, mul_one_div]
  congr 2
  apply congrArg Finset.card
  ext b
  simp [and_comm]

theorem freq_compl (h : ℕ) (a : Label n) (E : Label n → Prop) :
    freq (T.Z h a) (fun b => ¬ E b) = 1 - freq (T.Z h a) E := by
  rw [T.freq_eq_avg h a (fun b => ¬ E b), T.freq_eq_avg h a E]
  conv_rhs => lhs; rw [← T.toCells.T_const h a 1]
  rw [← avg_sub]
  apply T.toCells.T_congr
  intro b _
  by_cases hb : E b <;> simp [hb]

theorem freq_pos_bound (h : ℕ) (a : Label n) (E : Label n → Prop)
    (hp : 0 < freq (T.Z h a) E) : 1 / (testRank n : ℝ) ≤ freq (T.Z h a) E := by
  unfold freq at hp ⊢
  have hcard := Nat.cast_pos (α := ℝ) |>.mpr (T.card_pos' h a)
  have hnum := (lt_div_iff₀ hcard).mp hp
  rw [zero_mul] at hnum
  have hle : (1:ℝ) ≤ ((T.Z h a).filter E).card := by
    exact_mod_cast (show 1 ≤ ((T.Z h a).filter E).card from Nat.cast_pos.mp hnum)
  refine div_le_div₀ (by positivity) hle hcard ?_
  exact Nat.cast_le.mpr (by simpa [Label] using card_le_univ (T.Z h a))

theorem stop_same (h : ℕ) (b d : Label n) (hd : d ∈ T.Z (h+1) b) :
    T.stop d = h + 1 ↔ T.stop b = h + 1 := by
  constructor
  · intro he
    have hm : b ∈ T.Z (T.stop d) d := by rw [he, T.same _ _ _ hd]; exact T.mem _ _
    exact (T.leaf d b hm).1.symm.trans he
  · intro he
    rw [← he] at hd
    exact (T.leaf b d hd).1.symm.trans he

theorem class_information (h : ℕ) (a b : Label n) (hb : b ∈ T.Z h a)
    (E : Label n → Prop) (he : ∀ d ∈ T.Z (h+1) b, E d) :
    log (freq (T.Z h a) E)⁻¹ ≤ T.logsize h b - T.logsize (h+1) b := by
  have hsame := T.same h a b hb
  have hsub : T.Z (h+1) b ⊆ (T.Z h a).filter E := by
    intro d hd
    exact mem_filter.mpr ⟨hsame ▸ T.nested h (h+1) (Nat.le_succ _) b hd, he d hd⟩
  have hp : (0:ℝ) < (T.Z (h+1) b).card := Nat.cast_pos.mpr (T.card_pos' _ _)
  have ha : (0:ℝ) < (T.Z h a).card := Nat.cast_pos.mpr (T.card_pos' _ _)
  have hc : ((T.Z (h+1) b).card : ℝ) ≤ ((T.Z h a).filter E).card :=
    Nat.cast_le.mpr (card_le_card hsub)
  rw [freq, Real.log_inv, Real.log_div (hp.trans_le hc).ne' ha.ne',
    logsize, logsize, hsame]
  linarith only [Real.log_le_log hp hc]

theorem bit_le_nodeGain (h : ℕ) (a : Label n) :
    binEntropy (T.stopFreq h a) ≤ T.nodeGain h a := by
  let E := fun b => T.stop b = h+1
  let Z := T.toCells.T h a
  have he (F : Label n → Prop) :
      freq (T.Z h a) F * log (freq (T.Z h a) F)⁻¹ =
      avg Z (fun b => log (freq (T.Z h a) F)⁻¹ * (if F b then 1 else 0)) := by
    rw [avg_mul, mul_comm, ← T.freq_eq_avg h a F]
  rw [Real.binEntropy, stopFreq, ← T.freq_compl, he, he, ← avg_add]
  apply T.toCells.T_le
  intro b hb
  by_cases hc : T.stop b = h+1
  · simp only [hc, if_true,not_true_eq_false, if_false, mul_one,mul_zero,add_zero]
    exact T.class_information h a b hb E (fun d hd => (T.stop_same h b d hd).mpr hc)
  · simp only [if_neg hc,if_pos hc,mul_one,mul_zero,zero_add]
    exact T.class_information h a b hb (fun d => ¬ E d)
      (fun d hd => mt (T.stop_same h b d hd).mp hc)

def chainIndex (n : ℕ) : ℕ := Nat.log 2 (testRank n) + 3

theorem chain_scale (n : ℕ) :
    4 * (testRank n:ℝ) ≤ 2^chainIndex n ∧
    (2:ℝ)^chainIndex n ≤ 8 * (testRank n:ℝ) := by
  have hb : 0 < testRank n := label_pos n
  have hu := Nat.pow_log_le_self 2 hb.ne'
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (testRank n)
  rw [Nat.succ_eq_add_one, pow_succ] at hl
  unfold chainIndex
  rw [pow_add]
  exact_mod_cast (show 4 * testRank n ≤ 2^Nat.log 2 (testRank n) * 2^3 ∧
      2^Nat.log 2 (testRank n) * 2^3 ≤ 8 * testRank n by constructor <;> omega)

theorem rank_ge_sixteen (hn : 1 ≤ n) : (16 : ℝ) ≤ testRank n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (label_pos n) : (0:ℝ) < testRank n)
  have hl := (H_bounds n).1
  unfold H at hl
  linarith only [hu,hl,hn']

/-- A chain of length `2*k`, with terminal radius `s_h / radius n`, costs
this much in units of `u_h`. -/
def chainPrice (n k : ℕ) : ℝ :=
  128 * n / (2:ℝ)^k + L * ((2:ℝ)^k)^3 / (radius n)^2

private theorem chain_radius_charge {b m t : ℝ} (hb : 16 ≤ b) (hm : b ≤ m)
    (ht : 0 ≤ t) (ht' : t ≤ 8 * b) :
    L * t^3 / (m^20)^2 ≤ 1 / b := by
  have hp : 0 < b := by linarith
  have hmp : 0 < m := hp.trans_le hm
  have pow : L * 8^3 ≤ b^36 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hb 36)
    unfold L
    norm_num
  rw [div_le_div_iff₀ (by positivity) hp,one_mul,← pow_mul]
  calc
    _ ≤ L * (8*b)^3 * b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' 3) (by unfold L; positivity)) hp.le
    _ = L * 8^3 * b^4 := by ring
    _ ≤ b^36 * b^4 := mul_le_mul_of_nonneg_right pow (by positivity)
    _ = b^(20*2) := by ring
    _ ≤ _ := pow_le_pow_left₀ hp.le hm _

theorem chain_affordable (hn : 1 ≤ n) (h : ℕ) (a : Label n) (hp : 0 < T.stopFreq h a) :
    chainPrice n (chainIndex n) ≤ 128 * (n:ℝ) * q * T.stopFreq h a := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := rank_ge_sixteen hn
  have hb' : 0 < (testRank n:ℝ) := by linarith
  have hlo : 1 / (testRank n:ℝ) ≤ T.stopFreq h a := T.freq_pos_bound h a _ hp
  obtain ⟨ht,ht'⟩ := chain_scale n
  have ha := chain_radius_charge hb
    (show (testRank n:ℝ) ≤ (n:ℝ) + testRank n by linarith)
    (by positivity) ht'
  have hc : 128 * (n:ℝ) / (2:ℝ)^chainIndex n ≤ 32 * (n:ℝ) / testRank n := by
    rw [div_le_div_iff₀ (by positivity) hb']
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)]
  refine le_trans (add_le_add hc ha) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (mul_nonneg (by positivity) q_nonneg))
  rw [← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hb']
  linarith only [hn', mul_le_mul_of_nonneg_left q_lb (Nat.cast_nonneg (α := ℝ) n)]

/-- Conditional entropy increment after refining the level h node to level j. -/
def refinement (h : ℕ) (a : Label n) (j : ℕ) : ℝ :=
  avg (T.toCells.T h a) (fun b => T.logsize h b - T.logsize j b)

theorem refinement_nonneg {h j : ℕ} (a : Label n) (hj : h ≤ j) :
    0 ≤ T.refinement h a j := by
  rw [← T.toCells.T_const h a 0]
  refine T.toCells.T_le h a fun b _ => sub_nonneg.mpr ?_
  exact Real.log_le_log (Nat.cast_pos.mpr (T.card_pos' j b))
    (Nat.cast_le.mpr (card_le_card (T.nested h j hj b)))

def payoff (h : ℕ) (b : Label n) : ℝ :=
  q^(T.stop b - h) * (128 * n + L * T.R b^2)

/-- Old costs of this node and its descendants, per affected label and in
units of u_h. The repeated leaf entropy after the horizon is summed exactly. -/
def continuation (h : ℕ) (a : Label n) : ℝ :=
  (∑ j ∈ range T.N, if h ≤ j then q^(j-h) * (T.cellD h a j + T.refinement h a j) else 0) +
  q^(T.N-h)/(1-q) * T.refinement h a T.N +
  avg (T.toCells.T h a) (T.payoff h)

/-- Cost comparison, in units of u_h, against replacing a node by one chain
of length 2k. Ancestor costs are evaluated at the old minimizing centers.
The feasibility and minimality needed to give this comparison are separate
geometric and variational inputs. -/
def ChainComparison : Prop :=
  ∀ h < T.N, ∀ a, 0 < T.stopFreq h a → T.hitProb h a < 1/2^24 →
    ∀ b ∈ T.Z h a, T.hit h b = 0 → ∀ k : ℕ, 0 < k →
      T.continuation h a + (∑ j ∈ range h, (q^(h-j))⁻¹ * T.cellD h a j) ≤
        chainPrice n k + (∑ j ∈ range h, (q^(h-j))⁻¹ * T.dev j b^2)

theorem payoff_le (h : ℕ) (a : Label n) :
    128 * (n:ℝ) * q * T.stopFreq h a ≤ avg (T.toCells.T h a) (T.payoff h) := by
  rw [stopFreq, T.freq_eq_avg, ← avg_mul]
  apply T.toCells.T_le
  intro b _
  have hn : 0 ≤ L * T.R b^2 := by unfold L; positivity
  unfold payoff
  by_cases hb : T.stop b = h+1
  · rw [if_pos hb, hb, Nat.add_sub_cancel_left, pow_one, mul_one]
    linarith only [mul_nonneg q_nonneg hn]
  · rw [if_neg hb, mul_zero]
    exact mul_nonneg (pow_nonneg q_nonneg _) (add_nonneg (by positivity) hn)

theorem price_and_bit_le (hn : 1 ≤ n) (h : ℕ) (a : Label n) (hp : 0 < T.stopFreq h a) :
    chainPrice n (chainIndex n) + q * binEntropy (T.stopFreq h a) ≤ T.continuation h a := by
  have hlt : h+1 < T.N := by
    by_contra! hge
    have he : ∀ b : Label n, T.stop b ≠ h+1 := fun b => (lt_of_lt_of_le (T.horizon b) hge).ne
    simp [stopFreq, freq, he] at hp
  let f := fun j => if h ≤ j then q^(j-h) * (T.cellD h a j + T.refinement h a j) else 0
  have hnn : ∀ j ∈ range T.N, 0 ≤ f j := by
    intro j _
    unfold f
    split
    · exact mul_nonneg (pow_nonneg q_nonneg _)
        (add_nonneg (T.cellD_nn _ _ _) (T.refinement_nonneg a ‹_›))
    · exact le_rfl
  have hbit : q * binEntropy (T.stopFreq h a) ≤ ∑ j ∈ range T.N, f j := by
    refine le_trans ?_ (single_le_sum hnn (mem_range.mpr hlt))
    rw [show f (h+1) = q*(T.cellD h a (h+1) + T.nodeGain h a) by
      simp [f,refinement,nodeGain]]
    exact mul_le_mul_of_nonneg_left
      ((T.bit_le_nodeGain _ _).trans (le_add_of_nonneg_left (T.cellD_nn _ _ _))) q_nonneg
  have tail : 0 ≤ q^(T.N-h)/(1-q) * T.refinement h a T.N :=
    mul_nonneg (div_nonneg (pow_nonneg q_nonneg _) (sub_nonneg.mpr q_lt.le))
      (T.refinement_nonneg a (by omega))
  have hprice := (T.chain_affordable hn h a hp).trans (T.payoff_le h a)
  rw [add_comm]
  exact add_le_add (hbit.trans (le_add_of_nonneg_right tail)) hprice

theorem contraction_of_chain (hn : 1 ≤ n) (hc : T.ChainComparison) : T.Contraction := by
  intro h hh a hp hhit b hb hg
  have c := hc h hh a hp hhit b hb hg (chainIndex n) (by unfold chainIndex; omega)
  simp_rw [mul_sub,sum_sub_distrib]
  linarith only [c,T.price_and_bit_le hn h a hp]

end Betti.Tree
