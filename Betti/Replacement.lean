import Betti.Window
import Betti.CoverTrial

/-!
# Contracting a node in a minimizing tree

At an early level retain the old cell and trial center. From the chosen
node onward replace the entire subtree by a single cell with common data.
All labels outside that node are fixed. The comparison uses only global
minimality and the stated support consequence of the isotopy lemma.
-/
noncomputable section
namespace Betti.Tree
open Finset Real Mixed Marked
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K] (T : Tree n M)
  {h j : ℕ} {a b d e : Label n}

theorem active (hp : 0 < T.stopFreq h a) (hd : d ∈ T.Z h a) : h < T.stop d := by
  by_contra! hs
  have hz : T.Z h a = T.Z (T.stop d) d := (T.same h a d hd).symm.trans (T.repeated d h hs)
  have he : @Finset.filter _ (fun b => T.stop b = h+1) (fun _ => Classical.propDecidable _) (T.Z h a) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    simp only [mem_filter] at hb
    obtain ⟨hb,he⟩ := hb
    rw [hz] at hb
    have := (T.leaf _ _ hb).1
    omega
  unfold stopFreq freq at hp
  rw [he,card_empty,Nat.cast_zero,zero_div] at hp
  exact lt_irrefl _ hp

theorem apart (hd : d ∉ T.Z h a) (hj : h ≤ j) (he : e ∈ T.Z j d) :
    e ∉ T.Z h a := by
  intro hh
  have eq := (T.same h d e (T.nested h j hj d he)).symm.trans (T.same h a e hh)
  exact hd (eq ▸ T.mem h d)

theorem apart_stop (hd : d ∉ T.Z h a) (he : e ∈ T.Z (T.stop d) d) :
    e ∉ T.Z h a := by
  rcases le_total h (T.stop d) with hle|hle
  · exact T.apart hd hle he
  · apply T.apart hd (le_refl h)
    rwa [T.repeated d h hle]

def collapsed (h : ℕ) (a : Label n) (j : ℕ) (d : Label n) :=
  if h ≤ j ∧ d ∈ T.Z h a then T.Z h a else T.Z j d

theorem collapsed_early (a d : Label n) (hj : j ≤ h) :
    T.collapsed h a j d = T.Z j d := by
  unfold collapsed
  split
  next hx =>
    have he := le_antisymm hj hx.1
    subst j
    exact (T.same _ _ _ hx.2).symm
  next => rfl

def collapseCells (h : ℕ) (a : Label n) : Cells (Label n) where
  Z := T.collapsed h a
  mem := by
    intro j d
    unfold collapsed
    split
    · exact (by assumption : h ≤ j ∧ d ∈ T.Z h a).2
    · exact T.mem _ _
  same := by
    intro j d e he
    rcases lt_or_ge j h with hj|hj
    · rw [T.collapsed_early _ _ hj.le] at he
      rw [T.collapsed_early _ _ hj.le,T.collapsed_early _ _ hj.le,T.same j d e he]
    by_cases hd : d ∈ T.Z h a
    · simp only [collapsed,hj,hd,true_and,if_true] at he ⊢
      rw [if_pos he]
    · simp only [collapsed,hj,hd,true_and,if_false] at he ⊢
      rw [if_neg (T.apart hd hj he), T.same j d e he]
  nested := by
    intro i j hij d
    by_cases hd : d ∈ T.Z h a
    · rcases le_total j h with hj|hj
      · rw [T.collapsed_early _ _ hj, T.collapsed_early _ _ (hij.trans hj)]
        exact T.nested i j hij d
      rcases le_total i h with hi|hi
      · rw [T.collapsed_early _ _ hi,collapsed,if_pos ⟨hj,hd⟩,← T.same h a d hd]
        exact T.nested i h hi d
      · simp [collapsed,hj,hi,hd]
    · simpa [collapsed,hd] using T.nested i j hij d

def trialChain (h : ℕ) (a b : Label n) : Trial n M where
  toCells := T.collapseCells h a
  N := T.N + h + 2 * chainIndex n + 1
  stop d := if d ∈ T.Z h a then h + 2 * chainIndex n else T.stop d
  horizon := by
    intro d
    have := T.horizon d
    split <;> omega
  root := by
    intro d
    exact (T.collapsed_early a d (Nat.zero_le h)).trans (T.root _)
  repeated := by
    intro d j hj
    by_cases hd : d ∈ T.Z h a
    · simp only [hd,if_true] at hj
      have hh : h ≤ j := by omega
      simp [collapseCells,collapsed,hd,hh]
    · simp only [hd,if_false] at hj
      simpa [collapseCells,collapsed,hd] using T.repeated d j hj
  X d := if d ∈ T.Z h a then T.X b else T.X d
  r d := if d ∈ T.Z h a then T.smallRadius h else T.r d
  rnn := by
    intro d
    split
    · exact (T.smallRadius_pos _).le
    · exact T.rnn _
  leaf := by
    intro d e he
    by_cases hd : d ∈ T.Z h a
    · simp [collapseCells,collapsed,hd] at he
      simp [hd,he]
    · simp [collapseCells,collapsed,hd] at he
      simpa [hd,T.apart_stop hd he] using T.leaf d e he
  z j d := if h ≤ j ∧ d ∈ T.Z h a then T.X b else T.z j d
  onCell := by
    intro j d e he
    rcases lt_or_ge j h with hj|hj
    · change e ∈ T.collapsed h a j d at he
      rw [T.collapsed_early _ _ hj.le] at he
      simpa [not_le.mpr hj] using T.onCell j d e he
    by_cases hd : d ∈ T.Z h a
    · simp [collapseCells,collapsed,hd,hj] at he
      simp [hd,hj,he]
    · simp [collapseCells,collapsed,hd,hj] at he
      simpa [hd,hj,T.apart hd hj he] using T.onCell j d e he

theorem unchanged (b : Label n) (m : ℕ) (hd : d ∉ T.Z h a) :
    (T.trialChain h a b).score T m d = T.asTrial.score T m d := by
  simp [Trial.score,Trial.charge,Trial.terminalCharge,trialChain,
    collapseCells,collapsed,hd,asTrial]

theorem chain_feasible (hn : 1 ≤ n) (ch : T.Changes) {proj : H₂ K M →ₗ[K] Space n K}
    (iso : AnnulusRestriction proj) (hh : h < T.N) (hp : 0 < T.stopFreq h a)
    (hb : b ∈ T.Z h a) (hg : T.hit h b = 0) (hs : T.Supports proj) :
    ∃ B : Module.Basis (Label n) K (Space n K), ∀ d,
      B d ∈ Wplus proj ((T.trialChain h a b).X d) ((T.trialChain h a b).r d) := by
  obtain ⟨B,hB⟩ := hs
  refine ⟨B, fun d => ?_⟩
  by_cases hd : d ∈ T.Z h a
  · simpa [trialChain,hd] using
      T.support_chain hn ch iso hh hb hg hd (T.active hp hd).le (hB d)
  · simpa [trialChain,hd] using hB d

theorem trial_terminal (b : Label n) (hd : d ∈ T.Z h a) :
    (T.trialChain h a b).terminalCharge T d = q^h * chainPrice n (chainIndex n) := by
  have hs : T.s (h + 2 * chainIndex n) = T.s h / ((2:ℝ)^chainIndex n)^2 := by
    unfold s
    rw [div_div,← pow_mul,mul_comm (chainIndex n), pow_add]
  have hq : q^(h+2*chainIndex n) = q^h / 2^chainIndex n := by
    rw [pow_add,pow_mul,q_sq,one_div_pow,← mul_div_assoc,mul_one]
  simp only [Trial.terminalCharge,trialChain,hd,if_true,hs,hq,smallRadius,chainPrice]
  have := T.s_pos h
  have := zero_lt_one.trans_le (radius_ge_one n)
  field_simp

theorem old_terminal (hp : 0 < T.stopFreq h a) (hd : d ∈ T.Z h a) :
    T.asTrial.terminalCharge T d = q^h * T.payoff h d := by
  change q^T.stop d * (128 * n + L * T.R d ^ 2) = _
  rw [payoff,← mul_assoc, ← pow_add,Nat.add_sub_of_le (T.active hp hd).le]

theorem old_charge_nn (j : ℕ) (d : Label n) : 0 ≤ T.asTrial.charge T j d := by
  have hlog : T.logsize (j+1) d ≤ T.logsize j d :=
    Real.log_le_log (Nat.cast_pos.mpr (T.card_pos' _ _))
      (Nat.cast_le.mpr (card_le_card (T.nested _ _ (Nat.le_succ _) d)))
  exact mul_nonneg (pow_nonneg q_nonneg j) (add_nonneg (sq_nonneg _) (mul_nonneg
    (div_nonneg q_nonneg (sub_nonneg.mpr q_lt.le)) (sub_nonneg.mpr hlog)))

theorem old_charge_lower (h : ℕ) (d : Label n) :
    q^h * (q * (T.logsize h d - T.logsize (h+1) d)) ≤ T.asTrial.charge T h d := by
  have hlog : T.logsize (h+1) d ≤ T.logsize h d :=
    Real.log_le_log (Nat.cast_pos.mpr (T.card_pos' _ _))
      (Nat.cast_le.mpr (card_le_card (T.nested _ _ (Nat.le_succ _) d)))
  have hq : q ≤ q/(1-q) := by
    rw [le_div_iff₀ (sub_pos.mpr q_lt)]
    nlinarith only [sq_nonneg q]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hlog)).trans
      (le_add_of_nonneg_left (sq_nonneg _))) (pow_nonneg q_nonneg _)

theorem no_charge (b : Label n) (hd : d ∈ T.Z h a) (hj : h ≤ j) :
    (T.trialChain h a b).charge T j d = 0 := by
  have hj' : h ≤ j+1 := by omega
  simp [Trial.charge,trialChain,collapseCells,collapsed,hd,hj,hj']

theorem ancestor_charge (hd : d ∈ T.Z h a) (hb : b ∈ T.Z h a) (hj : j < h) :
    (T.trialChain h a b).charge T j d - T.asTrial.charge T j d =
      q^h * ((q^(h-j))⁻¹ * (T.dev j b ^ 2 - T.dev j d ^ 2)) := by
  have hq : q^h * (q^(h-j))⁻¹ = q^j := by
    have hp : 0 < q := by linarith [Unmarked.q_lb]
    rw [← div_eq_mul_inv, div_eq_iff (pow_pos hp _).ne', ← pow_add, Nat.add_sub_of_le hj.le]
  have hz : T.z j d = T.z j b :=
    (T.onCell j a d (T.nested j h hj.le a hd)).symm.trans
      (T.onCell j a b (T.nested j h hj.le a hb))
  simp only [Trial.charge,trialChain,collapseCells,asTrial,hd,if_true,not_le.mpr hj,
    false_and,if_false,T.collapsed_early a d hj.le,T.collapsed_early a d hj,
    dev,hz]
  rw [← mul_assoc (q^h) _ _,hq]
  ring

def chainDiff (h : ℕ) (b d : Label n) : ℝ :=
  (∑ j ∈ range h, (q^(h-j))⁻¹ * (T.dev j b^2 - T.dev j d^2)) -
  q * (T.logsize h d - T.logsize (h+1) d) + chainPrice n (chainIndex n) - T.payoff h d

theorem chain_score (hp : 0 < T.stopFreq h a) (hd : d ∈ T.Z h a) (hb : b ∈ T.Z h a)
    {m : ℕ} (hm : h < m) :
    (T.trialChain h a b).score T m d - T.asTrial.score T m d ≤ q^h * T.chainDiff h b d := by
  let f := fun j => T.asTrial.charge T j d - (T.trialChain h a b).charge T j d
  have hh : (∑ j ∈ range (h+1), f j) ≤ ∑ j ∈ range m, f j := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hm)
    intro j _ hj
    have hge : h ≤ j := by simp only [mem_range] at hj; omega
    rw [show f j = T.asTrial.charge T j d by simp [f, T.no_charge b hd hge]]
    exact T.old_charge_nn _ _
  have hsum : (∑ j ∈ range h, f j) =
    -(q^h * ∑ j ∈ range h, (q^(h-j))⁻¹ * (T.dev j b^2 - T.dev j d^2)) := by
    rw [mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    exact (neg_sub _ _).symm.trans (congrArg Neg.neg (T.ancestor_charge hd hb (mem_range.mp hj)))
  rw [sum_range_succ,hsum] at hh
  unfold f at hh
  rw [T.no_charge b hd (le_refl h),sum_sub_distrib] at hh
  rw [Trial.score,Trial.score,T.trial_terminal b hd,T.old_terminal hp hd]
  unfold chainDiff
  linarith only [hh,T.old_charge_lower h d]

theorem average_diff (h : ℕ) (a b : Label n) :
    avg (T.toCells.T h a) (T.chainDiff h b) =
      (∑ j ∈ range h, (q^(h-j))⁻¹ * (T.dev j b^2 - T.cellD h a j)) -
      q * T.nodeGain h a + chainPrice n (chainIndex n) - avg (T.toCells.T h a) (T.payoff h) := by
  unfold chainDiff
  rw [avg_sub,avg_add,avg_sub,avg_mul,avg_sum,Cells.T_const]
  have he (j : ℕ) :
      avg (T.toCells.T h a) (fun d => (q^(h-j))⁻¹ * (T.dev j b^2 - T.dev j d^2)) =
      (q^(h-j))⁻¹ * (T.dev j b^2 - T.cellD h a j) := by
    rw [avg_mul,avg_sub,Cells.T_const]
    rfl
  simp_rw [he]
  rfl

theorem positive_chain_diff [CompactSpace M] (hn : 1 ≤ n) (ch : T.Changes)
    {proj : H₂ K M →ₗ[K] Space n K} (iso : AnnulusRestriction proj)
    (hmin : T.Minimal proj) (hh : h < T.N) (hp : 0 < T.stopFreq h a)
    (hb : b ∈ T.Z h a) (hg : T.hit h b = 0) :
    0 ≤ avg (T.toCells.T h a) (T.chainDiff h b) := by
  letI : Nonempty M := ⟨T.X a⟩
  let U := T.trialChain h a b
  obtain ⟨B,hB⟩ := T.chain_feasible hn ch iso hh hp hb hg hmin.1
  have hm : T.N ≤ U.N := by simp only [U,trialChain]; omega
  have hfull := T.trialCompare proj hmin U B hB U.N
    (fun d => lt_of_lt_of_le (T.horizon d) hm) U.horizon
  have hsub : (∑ d ∈ T.Z h a, (U.score T U.N d - T.asTrial.score T U.N d)) =
      ∑ d, (U.score T U.N d - T.asTrial.score T U.N d) := by
    apply sum_subset (subset_univ _)
    intro d _ hd
    exact sub_eq_zero.mpr (T.unchanged b U.N hd)
  rw [← hsub] at hfull
  have hpos := hfull.trans (sum_le_sum (s := T.Z h a)
    (fun d hd => T.chain_score hp hd hb (hh.trans_le hm)))
  rw [← mul_sum] at hpos
  have hq : 0 < q := by linarith [Unmarked.q_lb]
  have hs := nonneg_of_mul_nonneg_right hpos (pow_pos hq h)
  unfold avg Cells.T
  simp only [ite_mul,zero_mul,← sum_filter]
  have hset : univ.filter (fun d => d ∈ T.Z h a) = T.Z h a := by ext; simp
  rw [hset,← mul_sum]
  exact mul_nonneg (by positivity) hs

/-- The required local comparison follows from global cost minimality,
the elementary tree changes, and the annulus restriction on homology. -/
theorem contraction_of_minimal [CompactSpace M] (hn : 1 ≤ n) (ch : T.Changes)
    {proj : H₂ K M →ₗ[K] Space n K} (iso : AnnulusRestriction proj)
    (hmin : T.Minimal proj) : T.Contraction := by
  intro h hh a hp _ b hb hg
  have hc := T.positive_chain_diff hn ch iso hmin hh hp hb hg
  rw [T.average_diff] at hc
  have ha := (T.chain_affordable hn h a hp).trans (T.payoff_le h a)
  have he := mul_le_mul_of_nonneg_left (T.bit_le_nodeGain h a) q_nonneg
  linarith only [hc,ha,he]

end Betti.Tree
