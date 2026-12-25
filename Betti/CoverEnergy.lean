import Betti.CoverMove

/-! # Changes of the spread and terminal costs -/

noncomputable section
namespace Betti.Tree.Recode.Data
open Real Finset Mixed
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M]
  {T : Tree n M} {h : ℕ} {a : Label n} (R : Data T h a)

def change (i : Label n) :=
  (∑ j ∈ range T.N, q ^ j * ((dist (R.X i) (R.center j i) / T.s j)^2 - T.dev j i ^ 2)) +
    (R.trial.terminalCharge T i - T.asTrial.terminalCharge T i)

def moveCost (i : Label n) :=
  L / (T.s (h+1))^2 * (4 * T.r i * R.t + 4 * R.t ^ 2)

def error (i : Label n) := (dist (T.X i) (T.X (R.Q i)) / T.s (h+1)) ^ 2

theorem price {i : Label n} (hi : i ∈ stopping T h a) :
    R.trial.terminalCharge T i - T.asTrial.terminalCharge T i ≤ q^(h+1) * R.moveCost i := by
  change q^(T.stop i) * (128*n + L*(R.rad i / T.s (T.stop i))^2) -
      q^(T.stop i) * (128*n + L*(T.r i / T.s (T.stop i))^2) ≤ _
  rw [(mem_filter.mp hi).2, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg q_nonneg _)
  have hh := pow_le_pow_left₀ (R.r_nn i) (R.moved hi).2 2
  have ht : 0 ≤ L / (T.s (h+1))^2 := div_nonneg (by unfold L; positivity) (sq_nonneg _)
  rw [moveCost, div_pow, div_pow]
  simp only [div_eq_mul_inv]
  rw [div_eq_mul_inv] at ht
  linarith only [mul_le_mul_of_nonneg_left hh ht]

theorem stop_change {i : Label n} (hi : i ∈ stopping T h a) :
    R.change i ≤ q^(h+1) * R.moveCost i := by
  have hi' := (mem_filter.mp hi).1
  have hrep := (R.stop_eq hi (R.rep_mem hi).1).1
  have hrep' := (mem_filter.mp hrep).1
  have hn : h+1 < T.N := lt_of_le_of_lt R.live (T.horizon a)
  have hnew : (∑ j ∈ range T.N, q^j * (dist (R.X i) (R.center j i) / T.s j)^2) =
      ancestors T h (R.rep i) := by
    unfold ancestors
    rw [← sum_subset (range_mono hn.le) (f := fun j => q^j *
      (dist (R.X i) (R.center j i) / T.s j)^2) (by
        intro j _ hj
        have hlt : h < j := Nat.le_of_not_lt (mt mem_range.mpr hj)
        simp [center, hi, hi', hlt])]
    apply sum_congr rfl
    intro j hj
    have hle : j ≤ h := Nat.le_of_lt_succ (mem_range.mp hj)
    have hc : T.z j i = T.z j (R.rep i) :=
      (T.onCell j a i (T.nested j h hle a hi')).symm.trans
        (T.onCell j a (R.rep i) (T.nested j h hle a hrep'))
    simp [X, hi, center, not_lt.mpr hle, hc, dev]
  have hold : ancestors T h i ≤ ∑ j ∈ range T.N, q ^ j * T.dev j i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono hn.le)
      (fun _ _ _ => mul_nonneg (pow_nonneg q_nonneg _) (sq_nonneg _))
  unfold change
  simp only [mul_sub, sum_sub_distrib, hnew]
  linarith only [hold, (R.rep_mem hi).2, R.price hi]

theorem continue_change {i : Label n} (hi : i ∈ T.Z h a) (hs : i ∉ stopping T h a) :
    R.change i ≤ q^(h+1) * R.error i := by
  have hp : R.trial.terminalCharge T i = T.asTrial.terminalCharge T i := by
    unfold Trial.terminalCharge
    change q ^ T.stop i * (128 * n + L * (R.rad i / T.s (T.stop i))^2) = _
    rw [rad, if_neg hs]
    rfl
  rw [change, hp, sub_self, add_zero, X, if_neg hs]
  have step : ∀ j ∈ range T.N, q ^ j * ((dist (T.X i) (R.center j i) / T.s j)^2 -
      T.dev j i ^ 2) ≤ if j = h+1 then q^(h+1) * R.error i else 0 := by
    intro j _
    by_cases hj : j = h+1
    · subst j
      rw [if_pos rfl]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg q_nonneg _)
      simp [center, hi, hs, error, sq_nonneg]
    · simp [center, hi, hs, hj, dev]
  apply (sum_le_sum step).trans
  rw [sum_ite_eq', if_pos (mem_range.mpr (lt_of_le_of_lt R.live (T.horizon a)))]

theorem change_total :
    ∑ i ∈ T.Z h a, R.change i ≤ q^(h+1) *
      ((∑ i ∈ T.Z h a \ stopping T h a, R.error i) +
        ∑ i ∈ stopping T h a, R.moveCost i) := by
  rw [← sum_sdiff (show stopping T h a ⊆ T.Z h a from filter_subset _ _),
    mul_add, mul_sum, mul_sum]
  exact add_le_add (sum_le_sum fun _ hi => R.continue_change (mem_sdiff.mp hi).1
    (mem_sdiff.mp hi).2) (sum_le_sum fun _ hi => R.stop_change hi)

end Betti.Tree.Recode.Data
