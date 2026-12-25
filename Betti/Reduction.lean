import Betti.Peaks
import Betti.Node
import Betti.HomologyLoops
import Betti.MixedCharts
import Betti.Annulus
import Betti.Replacement
import Betti.Toponogov

/-! Join the geometric, homological, analytic, and combinatorial estimates. -/
noncomputable section
namespace Betti
open Finset Metric Mixed
universe u
variable {n : ℕ} {K M : Type u} [Field K] [MetricSpace M]

theorem Tree.obstruction [CompactSpace M] [Nonempty M]
    (T : Tree n M) (hn : 1 ≤ n) (C : ∀ x : M, ComparisonAt x n) (P : Probe n)
    (proj : H₂ K M →ₗ[K] Space n K) (hm : T.Minimal proj)
    (ch : T.Changes) (hv : T.Variation) : False := by
  have comp : HingeComparison n M := fun x => ⟨C x⟩
  have contr := T.contraction_of_minimal hn ch (annulusRestriction_of_hinge comp proj) hm
  have hb := T.stopping_bound hn comp contr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨G,hg,hq⟩ := T.codes C P hv
  have ht : ∀ j < T.N, ∀ a, Nonempty (NodeTest n (T.nodeGain j a) (T.stopFreq j a)
      (T.stopRad j a) (G j a)) := by
    intro j hj a
    obtain ⟨hp,Q,hQ,h⟩ := hq j hj a
    exact ⟨T.nodeTest_of_code hn C proj hm j a _ hp Q hQ h⟩
  have hu := T.branching hn' G (fun j hj a => (ht j hj a).some)
  have hs0 : 0 ≤ T.terminal := sum_nonneg (fun j _ => T.t_nn j)
  obtain ⟨hd,hs⟩ := T.budgets ch
  have hl := T.leaf_lower hn' ch
  have hL : L⁻¹ ≤ (1/100:ℝ) := by unfold L; norm_num
  obtain ⟨lo, hi⟩ := H_bounds n
  unfold Tree.cap at hg
  linarith only [lo, hi, hn', hd, hs, hl, hb, hu, hg, mul_le_mul_of_nonneg_right hL hs0]

theorem reduction [CompactSpace M] [Nonempty M] [ChartedSpace (Tangent n) M]
    (comp : HingeComparison n M) (geom : LiftedBallGeometry M n)
    (mv : OpenCoverMV K M) (conn : ∀ (x : M) (t : ℝ), 0 < t → IsPathConnected (ball x t))
    (P : Probe n) :
    FiniteDimensional K (H₂ K M) ∧ (Module.finrank K (H₂ K M) : ℝ) ≤ base ^ n := by
  by_cases hn : 1 ≤ n
  · apply exponential_of_no_test
    intro proj hsurj
    obtain ⟨T, hm⟩ := Tree.exists_minimal proj hsurj (Wplus_zero proj)
    let C := fun p => (comp p).some
    refine T.obstruction hn C P proj hm ?_ (T.variation_from_charts C proj hm)
    refine ⟨T.advance_of_minimal proj hm,T.stop_of_minimal proj hm,?_⟩
    obtain ⟨B,hB⟩ := hm.1
    refine T.splitLeaf_of_cover proj hn (lowHomology K M) geom mv conn C B hB ?_
      (T.oneLeaf_of_minimal proj hm)
    intro a
    refine (T.rnn a).lt_of_ne fun he => T.nontrivial_support proj hm.1 a ?_
    rw [← he, Wplus_zero]
  · have hn0 : n = 0 := by omega
    subst n
    haveI : Subsingleton M := ⟨fun x y => by
      let c := (comp x).some
      have hy := c.hinge x y
      rw [Subsingleton.elim (c.vec x) (c.vec y),sub_self,norm_zero] at hy
      exact dist_le_zero.mp hy⟩
    haveI : Subsingleton (H₂ K M) := H₂_trivial K
    exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; simp⟩
end Betti
