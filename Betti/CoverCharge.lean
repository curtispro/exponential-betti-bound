import Betti.CoverMove

/-! # Entropy at the changed level and at every later level -/
noncomputable section
namespace Betti.Tree.Recode
open Real Finset Mixed

def fee (N : ℕ) (d : ℕ → ℝ) :=
  ∑ j ∈ range N, q ^ j * (q / (1-q) * (d (j+1) - d j))

private theorem fee_eq (N : ℕ) (d : ℕ → ℝ) : fee N d =
    (∑ j ∈ range N, q^j * d j) + (q^N * d N - d 0) / (1-q) := by
  have hq := sub_pos.mpr q_lt
  induction N with
  | zero => simp [fee]
  | succ m ih =>
    rw [fee, sum_range_succ, ← fee, ih, sum_range_succ, pow_succ]
    field_simp
    ring

private theorem fee_mono (N : ℕ) {d f : ℕ → ℝ} (h : ∀ j, d j ≤ f j) (h0 : d 0 = f 0) :
    fee N d ≤ fee N f := by
  rw [fee_eq, fee_eq, h0]
  exact add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (pow_nonneg q_nonneg _))
    (div_le_div_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_left (h N) (pow_nonneg q_nonneg _)) le_rfl)
      (sub_pos.mpr q_lt).le)

theorem fee_bound {N h : ℕ} (hh : h + 1 < N) {d : ℕ → ℝ} {Q X : ℝ}
    (hp : ∀ j ≤ h, d j = 0) (hc : d (h+1) ≤ Q + X)
    (hl : ∀ j, h + 1 < j → d j ≤ Q) :
    fee N d ≤ q ^ (h+1) * ((2 + √2)*Q + X) := by
  let f := fun j : ℕ => (if h < j then Q else 0) + (if j = h+1 then X else 0)
  have he : ∀ j, d j ≤ f j := by
    intro j
    rcases lt_trichotomy j (h+1) with hj|hj|hj
    · simp [f, hp j (by omega), hj.ne, show ¬h < j by omega]
    · subst j; simpa [f] using hc
    · simp [f, hj.ne', show h < j by omega, hl j hj]
  apply (fee_mono N he (by simp [f,hp 0 (Nat.zero_le h)])).trans
  have hf (j : ℕ) : q ^ j * (q / (1-q) * (f (j+1) - f j)) =
      (if j = h then q ^ h * (q / (1-q) * (Q + X)) else 0) -
      (if j = h+1 then q ^ (h+1) * (q / (1-q) * X) else 0) := by
    rcases lt_trichotomy j h with hj|rfl|hj
    · simp [f, hj.ne, show ¬h < j by omega, show ¬h < j+1 by omega,
        show j ≠ h+1 by omega]
    · simp [f]
    · by_cases hk : j = h+1
      · subst j
        simp [f, show h < h+1+1 by omega]
      · simp [f, hj, hj.ne', hk, show h < j+1 by omega]
  rw [fee, sum_congr rfl (fun j _ => hf j), sum_sub_distrib,
    sum_ite_eq', sum_ite_eq', if_pos (mem_range.mpr (by omega : h < N)), if_pos (mem_range.mpr hh)]
  have hq : 0 < 1-q := sub_pos.mpr q_lt
  have hs : √2 = 2*q := by
    have h1 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h2 := Real.sqrt_nonneg (2:ℝ)
    nlinarith [q_sq, q_nonneg]
  rw [pow_succ q h, hs]
  apply le_of_eq
  field_simp
  ring_nf
  nlinarith only [congrArg (fun x => x * (q^h * q * Q)) q_sq]


universe u
variable {n : ℕ} {M : Type u} [MetricSpace M] {T : Tree n M} {h : ℕ} {a : Label n}

theorem node_gain_mul (T : Tree n M) (h : ℕ) (a : Label n) :
    (T.Z h a).card * T.nodeGain h a =
      ∑ i ∈ T.Z h a, (log (T.Z h a).card - log (T.Z (h+1) i).card) := by
  have hp : 0 < ((T.Z h a).card:ℝ) := Nat.cast_pos.mpr (T.card_pos' _ _)
  unfold nodeGain avg Cells.T logsize
  simp only [ite_mul, zero_mul, ← sum_filter]
  have he : univ.filter (fun i => i ∈ T.Z h a) = T.Z h a := by ext; simp
  rw [he, ← mul_sum, ← mul_assoc, mul_one_div, div_self hp.ne', one_mul]
  exact sum_congr rfl fun i hi => by rw [T.same h a i hi]

namespace Data
variable (R : Data T h a)

def diff (j : ℕ) (i : Label n) :=
  log (T.Z j i).card - log (R.part j i).card

theorem first_change :
    (∑ i ∈ T.Z h a, R.diff (h+1) i) ≤
      splitEntropy (T.Z h a) R.Q +
      ((T.Z h a).card * binEntropy (T.stopFreq h a) +
        splitEntropy (stopping T h a) R.B - (T.Z h a).card * T.nodeGain h a) := by
  let A := T.Z h a
  let S := stopping T h a
  have he := refinement A R.Q R.groupOf (R.part (h+1)) R.group_fiber
    (fun i hi => by simp [part, merged, show i ∈ T.Z h a from hi])
  have hs : (∑ i ∈ A, (log A.card - log (R.groupOf i).card)) =
      A.card * binEntropy (T.stopFreq h a) + splitEntropy S R.B := by
    have h0 := stop_code A S R.B (filter_subset _ _) (T.card_pos' _ _)
    unfold stopFreq Marked.freq
    convert h0 using 1
    congr!
    ext i
    simp [S, stopping]
  rw [node_gain_mul]
  change _ ≤ splitEntropy A R.Q + (A.card * binEntropy (T.stopFreq h a) +
    splitEntropy S R.B - _)
  rw [← hs]
  unfold diff
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib]
  rw [sum_sub_distrib] at he
  unfold A at *
  linarith only [he]

theorem further_change {j : ℕ} (hj : h+1 < j) :
    (∑ i ∈ T.Z h a, R.diff j i) ≤ splitEntropy (T.Z h a) R.Q := by
  refine refinement _ _ (T.Z j) (R.part j) ?_ (fun i hi => R.new_lower (by omega) hi)
  intro i hi
  ext k
  rw [mem_filter]
  constructor
  · rintro ⟨_, he⟩
    rw [← he]
    exact T.mem _ _
  · intro hk
    rw [← T.same h a i hi]
    exact ⟨T.nested h j (by omega) i hk, T.same j i k hk⟩

theorem entropy_charge :
    (∑ i ∈ T.Z h a, fee T.N (fun j => R.diff j i)) ≤
      q ^ (h+1) * ((2+√2) * splitEntropy (T.Z h a) R.Q +
      ((T.Z h a).card * binEntropy (T.stopFreq h a) +
        splitEntropy (stopping T h a) R.B - (T.Z h a).card * T.nodeGain h a)) := by
  have hh := fee_bound (N := T.N) (h := h) (lt_of_le_of_lt R.live (T.horizon a))
    (d := fun j => ∑ i ∈ T.Z h a, R.diff j i)
    (fun j hj => by simp [diff, R.prior hj]) R.first_change
    (fun _ hj => R.further_change hj)
  refine le_trans (le_of_eq ?_) hh
  unfold fee
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← mul_sum, ← mul_sum, sum_sub_distrib]

end Data
end Betti.Tree.Recode
