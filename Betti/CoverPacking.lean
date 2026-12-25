import Betti.Cover
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Packing in the local cover proof

The covering argument below uses a distance-expanding choice of tangent vectors.
The loop argument takes a generating family of classes, lengths, unit initial
directions, the hinge inequality for lifted endpoints, and a shortcut property.
It proves the greedy selection and the bound on image dimension. It does not
construct the covering space or prove the comparison theorem on it.
-/

noncomputable section
namespace Betti

open Module MeasureTheory Metric Submodule
open scoped ENNReal

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [PseudoMetricSpace M]

/-- The count uses open balls, hence non-strict separation suffices. -/
theorem packingCard (s : Finset ι) (v : ι → E) {d : ℝ} {N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (hv : ∀ i ∈ s, d + ‖v i‖ ≤ N * d)
    (hs : (s : Set ι).Pairwise (fun i j => d + d ≤ dist (v i) (v j))) :
    s.card ≤ N ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hdis : (s : Set ι).PairwiseDisjoint (fun i => ball (v i) d) :=
    fun _ hi _ hj hn => ball_disjoint_ball (hs hi hj hn)
  have hsub : (⋃ i ∈ s, ball (v i) d) ⊆ ball (0 : E) (N * d) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right]
    exact hv i hi
  have hvol : (s.card : ℝ≥0∞) * μ (ball 0 d) ≤
      (N : ℝ≥0∞) ^ finrank ℝ E * μ (ball 0 d) := by
    calc
      _ = μ (⋃ i ∈ s, ball (v i) d) := by
        rw [measure_biUnion_finset hdis (fun i _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_center _ d, Finset.sum_const, nsmul_eq_mul]
      _ ≤ μ (ball (0 : E) (N * d)) := measure_mono hsub
      _ = _ := by
        have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
        rw [μ.addHaar_ball_mul_of_pos _ hN', ENNReal.ofReal_pow hN'.le, ENNReal.ofReal_natCast]
  have hc := (ENNReal.mul_le_mul_right
    (measure_ball_pos μ (0 : E) hd).ne' measure_ball_lt_top.ne).mp hvol
  exact_mod_cast hc

private theorem attained_max_card (P : Finset ι → Prop) (h₀ : P ∅) {n : ℕ}
    (hbound : ∀ s, P s → s.card ≤ n) :
    ∃ s, P s ∧ ∀ t, P t → t.card ≤ s.card := by
  let S := {m | ∃ s, P s ∧ s.card = m}
  have hne : S.Nonempty := ⟨0, ∅, h₀, rfl⟩
  have hbd : BddAbove S := ⟨n, by rintro _ ⟨s, hs, rfl⟩; exact hbound s hs⟩
  obtain ⟨s, hs, hcard⟩ := Nat.sSup_mem hne hbd
  refine ⟨s, hs, fun t ht => ?_⟩
  rw [hcard]
  exact le_csSup hbd ⟨t, ht, rfl⟩

/-- The mesh is `r / (100 * 16^2)`. A noncontracting choice of displacement
vectors on the ball suffices. No compactness of the open ball is assumed. -/
theorem localNet (x : M) {r : ℝ} (hr : 0 < r) (v : M → E)
    (hv : ∀ y ∈ ball x (2 * r), ‖v y‖ ≤ 2 * r)
    (hd : ∀ y ∈ ball x (2 * r), ∀ z ∈ ball x (2 * r), dist y z ≤ dist (v y) (v z)) :
    ∃ s : Finset M, (s : Set M) ⊆ ball x (2 * r) ∧ s.card ≤ 102401 ^ finrank ℝ E ∧
      (s : Set M).Pairwise (fun y z => r / 25600 ≤ dist y z) ∧
      ball x (2 * r) ⊆ ⋃ y ∈ s, ball y (r / 25600) := by
  classical
  let P := fun s : Finset M => (s : Set M) ⊆ ball x (2 * r) ∧
    (s : Set M).Pairwise (fun y z => r / 25600 ≤ dist y z)
  have hbound : ∀ s, P s → s.card ≤ 102401 ^ finrank ℝ E := by
    intro s hs
    refine packingCard s v (d := r / 51200) (by positivity) (by decide) ?_ ?_
    · intro i hi
      norm_num
      linarith [hv i (hs.1 hi)]
    · intro i hi j hj hn
      have hij := (hs.2 hi hj hn).trans (hd i (hs.1 hi) j (hs.1 hj))
      linarith
  obtain ⟨s, hs, hmax⟩ := attained_max_card P (by simp [P]) hbound
  refine ⟨s, hs.1, hbound s hs, hs.2, ?_⟩
  intro y hy
  by_contra hn
  have hsep : ∀ z ∈ s, r / 25600 ≤ dist y z :=
    fun z hz => le_of_not_gt fun h => hn (Set.mem_iUnion₂.mpr ⟨z, hz, h⟩)
  have hys : y ∉ s := by
    intro h
    have hyy := hsep y h
    rw [dist_self] at hyy
    linarith
  have hi : P (insert y s) := by
    unfold P
    rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨Set.insert_subset hy hs.1, hs.2, fun z hz _ => ⟨hsep z hz, ?_⟩⟩
    rw [dist_comm]
    exact hsep z hz
  have hbad := hmax _ hi
  rw [Finset.card_insert_of_notMem hys] at hbad
  exact Nat.not_succ_le_self _ hbad

/-- Each nonempty intersection fits through one ball and its eightfold
enlargement before entering the next intersection. -/
theorem nestedIntersections (I : Set M) {a : M} (ha : a ∈ I) {r : ℝ}
    (hne : (⋂ y ∈ I, ball y r).Nonempty) :
    (⋂ y ∈ I, ball y r) ⊆ ball a r ∧ ball a r ⊆ ball a (8 * r) ∧
      ball a (8 * r) ⊆ ⋂ y ∈ I, ball y (16 * r) := by
  obtain ⟨p, hp⟩ := hne
  have hpa := mem_ball.mp (Set.mem_iInter₂.mp hp a ha)
  have hr := lt_of_le_of_lt dist_nonneg hpa
  refine ⟨Set.iInter₂_subset a ha, ball_subset_ball (by linarith), ?_⟩
  refine Set.subset_iInter₂ fun y hy => ball_subset_ball' ?_
  have hpy := mem_ball.mp (Set.mem_iInter₂.mp hp y hy)
  linarith [dist_triangle_left a y p]

omit [FiniteDimensional ℝ E] in
/-- Algebra of the hinge estimate, including the equality case at angle
sixty degrees. -/
theorem hingeSeparation {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hinge : b ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * inner ℝ u v) :
    1 ≤ dist u v := by
  have hb := ha.trans_le hab
  have h : 2 * inner ℝ u v ≤ 1 := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    nlinarith [mul_le_mul_of_nonneg_left hab ha.le]
  rw [dist_eq_norm]
  by_contra! hn
  nlinarith [norm_nonneg (u - v), norm_sub_sq_real u v]



section Loops
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A short-connector hypothesis for classes in the larger ball. It suffices
that the difference belong to the span of strictly shorter competitors.
The minimum condition is needed only outside spans of finite families. -/
theorem rankFromShortLoops (W : Submodule K V)
    (c : ι → V) (len : ι → ℝ) (v : ι → E) (gap : ι → ι → ℝ)
    (hspan : W ≤ span K (Set.range c))
    (hmin : ∀ S : Submodule K V, (∃ i, c i ∉ S) →
      ∃ j, c j ∉ S ∧ ∀ i, c i ∉ S → len j ≤ len i)
    (hlen : ∀ i, 0 < len i) (hu : ∀ i, ‖v i‖ = 1)
    (hh : ∀ i j, len i ≤ len j →
      gap i j ^ 2 ≤ len i ^ 2 + len j ^ 2 - 2 * len i * len j * inner ℝ (v i) (v j))
    (hshortcut : ∀ i j, gap i j < len j →
      c j - c i ∈ span K (c '' {k | len k < len j})) :
    DimBound W (3 ^ finrank ℝ E) := by
  classical
  let S := fun s : Finset ι => span K (c '' (s : Set ι))
  have hmem : ∀ (s : Finset ι) i, i ∈ s → c i ∈ S s :=
    fun _ i hi => subset_span ⟨i, hi, rfl⟩
  let P := fun s : Finset ι =>
    (s : Set ι).Pairwise (fun i j => 1 ≤ dist (v i) (v j)) ∧
    ∀ i ∈ s, ∀ j, c j ∉ S s → len i ≤ len j
  have hbound : ∀ s, P s → s.card ≤ 3 ^ finrank ℝ E := by
    intro s hs
    refine packingCard s v (d := 1 / 2) (by norm_num) (by decide) ?_ ?_
    · intro i _
      rw [hu]
      norm_num
    · intro i hi j hj hn
      linarith [hs.1 hi hj hn]
  obtain ⟨s, hs, hmax⟩ := attained_max_card P (by simp [P]) hbound
  have hgen : ∀ j, c j ∈ S s := by
    by_contra! hn
    obtain ⟨j, hj, hjmin⟩ := hmin _ hn
    have hjs : j ∉ s := fun h => hj (hmem s j h)
    have hsep : ∀ i ∈ s, 1 ≤ dist (v i) (v j) := by
      intro i hi
      have hij := hs.2 i hi j hj
      have hdist : len j ≤ gap i j := by
        by_contra! hbad
        have hshort : span K (c '' {k | len k < len j}) ≤ S s := by
          apply Submodule.span_le.mpr
          rintro _ ⟨k, hk, rfl⟩
          by_contra hn'
          exact (not_le.mpr hk) (hjmin k hn')
        have hc := (S s).add_mem (hshort (hshortcut i j hbad)) (hmem s i hi)
        rw [sub_add_cancel] at hc
        exact hj hc
      apply hingeSeparation (hu i) (hu j) (hlen i) hij
      exact (pow_le_pow_left₀ (hlen j).le hdist 2).trans (hh i j hij)
    have hins : P (insert j s) := by
      refine ⟨?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨hs.1, fun i hi _ => ⟨by rw [dist_comm]; exact hsep i hi, hsep i hi⟩⟩
      · intro i hi k hk
        have hle : S s ≤ S (insert j s) :=
          span_mono (Set.image_mono (by simp))
        have hk' : c k ∉ S s := fun h => hk (hle h)
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hjmin k hk'
        · exact hs.2 i hi k hk'
    have hbad := hmax _ hins
    rw [Finset.card_insert_of_notMem hjs] at hbad
    exact Nat.not_succ_le_self _ hbad
  have hfin : DimBound (S s) s.card := by
    unfold S
    rw [Set.image_eq_range]
    refine ⟨Module.Finite.span_of_finite _ (Set.finite_range _), ?_⟩
    simpa using (finrank_range_le_card (R := K) (fun i : s => c i.val))
  apply (hfin.weaken (hbound s hs)).mono
  apply hspan.trans
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hgen i

end Loops
end Betti
