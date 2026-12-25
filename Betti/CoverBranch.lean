import Betti.CoverCharge
import Betti.CoverEnergy

/-! # Section 12. Local coding inequality from the global minimizer -/
noncomputable section
namespace Betti.Tree
open Real Finset Mixed
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K]

namespace Recode.Data
variable {T : Tree n M} {h : ℕ} {a : Label n} (R : Data T h a)

theorem score_diff (i : Label n) :
    R.trial.score T T.N i - T.asTrial.score T T.N i =
      fee T.N (fun j => R.diff j i) + R.change i := by
  rw [Trial.score, Trial.score, add_sub_add_comm, ← sum_sub_distrib, change,
    ← add_assoc, fee, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  change q ^ j * ((dist (R.X i) (R.center j i) / T.s j)^2 +
    q / (1-q) * (log (R.part j i).card - log (R.part (j+1) i).card)) -
    q ^ j * ((T.dev j i)^2 + q / (1-q) *
    (log (T.Z j i).card - log (T.Z (j+1) i).card)) = _
  unfold diff
  ring

theorem outside_score (i : Label n) (hi : i ∉ T.Z h a) :
    R.trial.score T T.N i - T.asTrial.score T T.N i = 0 := by
  have hs : i ∉ stopping T h a := fun hc => hi (mem_filter.mp hc).1
  rw [score_diff]
  have hp : R.trial.terminalCharge T i = T.asTrial.terminalCharge T i := by
    unfold Trial.terminalCharge
    change q ^ T.stop i * (128 * n + L * (R.rad i / T.s (T.stop i))^2) = _
    rw [rad, if_neg hs]
    rfl
  simp [fee, diff, R.exterior hi, change, hp, X, hs, center, hi, dev]

theorem minimal_change [CompactSpace M] [Nonempty M]
    (proj : H₂ K M →ₗ[K] Space n K) (hm : T.Minimal proj) :
    (T.Z h a).card * T.nodeGain h a ≤
      (2+√2) * splitEntropy (T.Z h a) R.Q +
      (T.Z h a).card * binEntropy (T.stopFreq h a) + splitEntropy (stopping T h a) R.B +
      (∑ i ∈ T.Z h a \ stopping T h a, R.error i) + ∑ i ∈ stopping T h a, R.moveCost i := by
  obtain ⟨b,hb⟩ := hm.1
  have hcmp := T.trialCompare proj hm R.trial b (R.supported proj b hb) T.N T.horizon T.horizon
  rw [← sum_subset (subset_univ (T.Z h a)) (fun i _ hi => R.outside_score i hi)] at hcmp
  simp only [R.score_diff, sum_add_distrib] at hcmp
  have hsum := hcmp.trans (add_le_add R.entropy_charge R.change_total)
  rw [← mul_add] at hsum
  have hq : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  have he := nonneg_of_mul_nonneg_right hsum (pow_pos hq (h+1))
  linarith only [he]
end Recode.Data

/-- The additional entropy uses the stopping refinement on stopping labels
only. There is no need for the code B to determine the first code Q. -/
theorem recode [CompactSpace M] [Nonempty M] (T : Tree n M)
    (proj : H₂ K M →ₗ[K] Space n K) (hm : T.Minimal proj)
    (h : ℕ) (a : Label n) (live : h < T.stop a)
    (Q B : Label n → Label n) (t : ℝ)
    (hQ : ∀ i j, j ∈ T.Z T.N i → Q i = Q j)
    (hB : ∀ i j, j ∈ T.Z T.N i → B i = B j)
    (ht : 0 ≤ t)
    (hc : ∀ i ∈ Recode.stopping T h a, ∀ j ∈ Recode.stopping T h a, Q i = Q j → B i = B j →
      dist (T.X i) (T.X j) ≤ t ∧ |T.r i - T.r j| ≤ t) :
    let A := T.Z h a
    let S := A.filter (fun i => T.stop i = h+1)
    T.nodeGain h a ≤
      (2 + √2) * (splitEntropy A Q / A.card) + binEntropy (T.stopFreq h a) +
      splitEntropy S B / A.card +
      (∑ i ∈ A \ S, (dist (T.X i) (T.X (Q i)) / T.s (h+1))^2) / A.card +
      (∑ i ∈ S, L / (T.s (h+1))^2 * (4*T.r i*t + 4*t^2)) / A.card := by
  intro A S
  let R : Recode.Data T h a := ⟨live,Q,B,hQ,hB,t,ht,hc⟩
  have h1 := R.minimal_change proj hm
  have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (T.card_pos' _ _)
  apply le_of_mul_le_mul_left _ hp
  refine h1.trans (le_of_eq ?_)
  rw [mul_add, mul_add, mul_add, mul_add, mul_left_comm (A.card:ℝ) (2+√2),
    mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne']
  rfl

end Betti.Tree
