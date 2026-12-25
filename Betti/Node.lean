import Betti.CoverBranch
import Betti.LatticeCode

/-!
# The branching test from a code

Apply the recoding inequality with the extra lattice code only on the
stopping children. Record the resulting quantities in the normalization
used by the tree-wide branching estimate.
-/
noncomputable section
namespace Betti
open Finset Real Mixed
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K]

theorem splitEntropy_nonneg {ι Y : Type*} (A : Finset ι) (f : ι → Y) :
    0 ≤ splitEntropy A f := by
  classical
  unfold splitEntropy
  apply sum_nonneg
  intro i hi
  exact sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (card_pos.mpr
    ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)) (Nat.cast_le.mpr (card_filter_le _ _)))

namespace Tree
variable (T : Tree n M)

theorem stop_price (h : ℕ) (a : Label n) :
    let A := T.Z h a
    let S := A.filter (fun i => T.stop i = h+1)
    let t := √(n:ℝ) * T.s (h+1) / L
    (∑ i ∈ S, L / (T.s (h+1))^2 * (4*T.r i*t + 4*t^2)) / A.card ≤
      T.stopRad h a + 8 * (n:ℝ) * T.stopFreq h a := by
  intro A S t
  have he : (∑ i ∈ S, L / (T.s (h+1))^2 * (4*T.r i*t + 4*t^2)) ≤
      ∑ i ∈ S, (T.R i^2 + 8*(n:ℝ)) := by
    refine sum_le_sum fun i hi => ?_
    rw [R,(mem_filter.mp hi).2,div_mul_eq_mul_div]
    exact lattice_price (T.s_pos _) n
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  rw [T.stopRad_sum h,T.stopFreq_card h]
  refine (div_le_div_of_nonneg_right he (Nat.cast_nonneg A.card)).trans_eq ?_
  dsimp only [S,A]
  ring

theorem test_after_stop (h : ℕ) (a : Label n) (G : ℝ) (hg : 0 ≤ G) (hs : T.stop a ≤ h) :
    Nonempty (NodeTest n (T.nodeGain h a) (T.stopFreq h a) (T.stopRad h a) G) := by
  have he (b : Label n) (hb : b ∈ T.Z h a) : T.stop b ≤ h := by
    rw [T.repeated a h hs] at hb
    rwa [← (T.leaf a b hb).1]
  have hf : (T.Z h a).filter (fun b => T.stop b = h+1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨ha,hb⟩ := mem_filter.mp hb
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le (he b ha))) hb
  have hz : T.nodeGain h a = 0 := by
    unfold nodeGain
    refine (T.toCells.T_congr h a (w := fun _ => 0) ?_).trans (T.toCells.T_const h a 0)
    intro b hb
    rw [logsize,logsize,T.repeated b h (he b hb),
      T.repeated b (h+1) (Nat.le_succ_of_le (he b hb)),sub_self]
  rw [hz,T.stopFreq_card h,T.stopRad_sum h,hf]
  refine ⟨⟨0,0,0,0,le_rfl,le_rfl,?_,?_,?_⟩⟩
  · simpa using mul_nonneg (show (0:ℝ) ≤ 11000 by norm_num) hg
  · simp
  · simp

def nodeTest_of_code [CompactSpace M] [Nonempty M] (hn : 1 ≤ n)
    (C : ∀ x : M, ComparisonAt x n) (proj : H₂ K M →ₗ[K] Space n K)
    (hm : T.Minimal proj) (h : ℕ) (a : Label n) (G : ℝ)
    (hg : 0 ≤ G) (Q : Label n → Label n)
    (hQ : ∀ i j, j ∈ T.Z T.N i → Q i = Q j)
    (cost : splitEntropy (T.Z h a) Q +
      ∑ i ∈ T.Z h a, (dist (T.X i) (T.X (Q i)) / T.s h)^2 ≤
      11000 * ((T.Z h a).card:ℝ) * G) :
    NodeTest n (T.nodeGain h a) (T.stopFreq h a) (T.stopRad h a) G := by
  apply Classical.choice
  by_cases live : h < T.stop a
  · let A := T.Z h a
    let S := A.filter (fun i => T.stop i = h+1)
    let t := √(n:ℝ) * T.s (h+1) / L
    let d (i : Label n) := (dist (T.X i) (T.X (Q i)) / T.s h)^2
    have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (T.card_pos' _ _)
    have ht : 0 ≤ t := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (T.s_pos _).le)
      (by unfold L; norm_num)
    obtain ⟨B,hB,hc,hent⟩ := T.latticeCode hn C h a Q hQ
    refine ⟨⟨splitEntropy A Q / A.card, (∑ i ∈ A \ S, d i) / A.card,
      (∑ i ∈ S, d i) / A.card, splitEntropy S B / A.card,
      div_nonneg (splitEntropy_nonneg _ _) hp.le,
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hp.le, ?_,hent,?_⟩⟩
    · rw [← add_div,← add_div,add_assoc,sum_sdiff (filter_subset _ _),div_le_iff₀ hp]
      exact cost.trans_eq (by dsimp only [A]; ring)
    · have hh := T.recode proj hm h a live Q B t hQ hB ht hc
      have he : (∑ i ∈ A \ S, (dist (T.X i) (T.X (Q i)) / T.s (h+1))^2) / A.card =
          4 * ((∑ i ∈ A \ S, d i) / A.card) := by
        rw [← mul_div_assoc,mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [T.scale_step]
        unfold d
        ring
      exact hh.trans (add_le_add (add_le_add le_rfl he.le) (T.stop_price h a))
  · exact T.test_after_stop h a G hg (le_of_not_gt live)

end Tree
end Betti
