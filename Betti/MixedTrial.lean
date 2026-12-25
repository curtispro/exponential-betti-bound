import Betti.MixedVariation
import Betti.CoverTrial

/-!
# Variation by an actual admissible trial

The map moves precisely the leaves inside a chosen child. Test centers
at the child and all deeper levels move with the map. The remaining test
centers are fixed.
-/
noncomputable section
namespace Betti.Tree
open Finset Mixed Motion Filter
open scoped Topology
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K] (T : Tree n M)
  {k : ℕ} {a : Label n}

theorem membership_agrees {j : ℕ} {b c : Label n} (hj : k+1 ≤ j)
    (h : c ∈ T.Z j b) : b ∈ T.Z (k+1) a ↔ c ∈ T.Z (k+1) a := by
  have hz := T.nested (k+1) j hj b h
  constructor
  · intro hb
    rwa [← T.same (k+1) a b hb]
  · intro hc
    rw [← T.same (k+1) a c hc, T.same (k+1) b c hz]
    exact T.mem _ _

theorem leaf_agrees (hk : k < T.stop a) {b c : Label n}
    (h : c ∈ T.Z (T.stop b) b) : b ∈ T.Z (k+1) a ↔ c ∈ T.Z (k+1) a := by
  by_cases hg : k < T.stop b
  · exact T.membership_agrees hg h
  · have hs := (T.leaf _ _ h).1
    constructor
    · intro hb
      exact (hg (T.stop_in_child hk hb)).elim
    · intro hc
      exact (hg (hs.symm ▸ T.stop_in_child hk hc)).elim

def motionTrial (hk : k < T.stop a) (t : ℝ) (f : M → M) : Trial n M where
  toCells := T.toCells
  N := T.N
  stop := T.stop
  horizon := T.horizon
  root := T.root
  repeated := T.repeated
  X u := if u ∈ T.Z (k+1) a then f (T.X u) else T.X u
  r u := if u ∈ T.Z (k+1) a then Real.sqrt (factor t) * T.r u else T.r u
  rnn u := by
    split
    · exact mul_nonneg (Real.sqrt_nonneg _) (T.rnn _)
    · exact T.rnn _
  leaf u v h := by
    obtain ⟨hs,hx,hr⟩ := T.leaf u v h
    simp only [T.leaf_agrees hk h, hs, hx, hr, and_self]
  z j u := if k < j ∧ u ∈ T.Z (k+1) a then f (T.z j u) else T.z j u
  onCell j u v h := by
    by_cases hj : k < j
    · simp only [hj, true_and, T.membership_agrees (a := a) hj h, T.onCell j u v h]
    · simp only [hj, false_and, if_false, T.onCell j u v h]

variable {t : ℝ} {f : M → M} {y : M}

theorem trial_support (proj : H₂ K M →ₗ[K] Space n K) (hk : k < T.stop a) (ht : 0 ≤ t)
    (hf : Bounds T.D y t f) (act : ∀ v,
      proj (induced K (⟨f, hf.continuous ht⟩ : C(M,M)) v) = proj v)
    (u : Label n) :
    Wplus proj (T.X u) (T.r u) ≤
      Wplus proj ((T.motionTrial hk t f).X u) ((T.motionTrial hk t f).r u) := by
  simp only [motionTrial]
  by_cases hu : u ∈ T.Z (k+1) a
  · rw [if_pos hu, if_pos hu]
    have hp : 0 < factor t := by unfold factor; positivity
    refine Wplus_push proj _ _ ⟨f, hf.continuous ht⟩ (Real.sqrt_pos.mpr hp) ?_ act
    intro z
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    rw [mul_pow, Real.sq_sqrt hp.le]
    exact hf.lipsq _ _
  · rw [if_neg hu, if_neg hu]

def scoreDiff (hk : k < T.stop a) (t : ℝ) (f : M → M) (u : Label n) :=
  (T.motionTrial hk t f).score T T.N u - T.asTrial.score T T.N u

theorem score_outside (hk : k < T.stop a) (t : ℝ) (f : M → M) {u : Label n}
    (hu : u ∉ T.Z (k+1) a) : T.scoreDiff hk t f u = 0 := by
  simp [scoreDiff, Trial.score, Trial.charge, Trial.terminalCharge, motionTrial, asTrial, hu]

theorem score_nonneg [CompactSpace M] [Nonempty M]
    (proj : H₂ K M →ₗ[K] Space n K) (hmin : T.Minimal proj) (hk : k < T.stop a)
    (ht : 0 ≤ t) (hf : Bounds T.D y t f) (act : ∀ v,
      proj (induced K (⟨f, hf.continuous ht⟩ : C(M,M)) v) = proj v) :
    0 ≤ avg (T.toCells.T (k+1) a) (T.scoreDiff hk t f) := by
  obtain ⟨b,hb⟩ := hmin.1
  have hs := T.trialCompare proj hmin (T.motionTrial hk t f) b
    (fun u => T.trial_support proj hk ht hf act u (hb u)) T.N T.horizon T.horizon
  rw [Cells.avg_eq]
  apply mul_nonneg (by positivity)
  exact le_trans hs (le_of_eq (sum_subset (subset_univ _) (fun u _ hu =>
    T.score_outside hk t f hu)).symm)

theorem step_bound (hk : k < T.stop a) (hf : Bounds T.D y t f)
    (i j : ℕ) (hi : i ≤ k) {u : Label n} (hu : u ∈ T.Z (k+1) a) :
    dist ((T.motionTrial hk t f).X u) ((T.motionTrial hk t f).z j u) ^ 2 ≤
      dist (T.X u) (T.z j u) ^ 2 + t * T.slopeAt i k j y u + t^2*(4*T.D^2) := by
  simp only [motionTrial, if_true, hu, and_true, slopeAt]
  rcases lt_or_ge j i with h|h
  · rw [if_pos h, if_neg (show ¬k < j by omega)]
    linarith only [hf.coarse T.diam (T.X u) (T.z j u), mul_nonneg (sq_nonneg t) (sq_nonneg T.D)]
  rw [if_neg h.not_gt]
  rcases le_or_gt j k with h'|h'
  · rw [if_pos h', if_neg h'.not_gt]
    linarith only [hf.test (T.X u) (T.z j u), mul_nonneg (sq_nonneg t) (sq_nonneg T.D)]
  · rw [if_neg h'.not_ge, if_pos h']
    have hl := hf.lipsq (T.X u) (T.z j u)
    unfold factor at hl
    linarith only [hl, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (T.diam (T.X u) (T.z j u)) 2) (sq_nonneg t)]

theorem level_change (hk : k < T.stop a) (hf : Bounds T.D y t f)
    (i j : ℕ) (hi : i ≤ k) {u : Label n} (hu : u ∈ T.Z (k+1) a) :
    (T.motionTrial hk t f).charge T j u - T.asTrial.charge T j u ≤
    t * (T.w j * T.slopeAt i k j y u) + t^2 * (T.w j * (4 * T.D^2)) := by
  have h := mul_le_mul_of_nonneg_left (T.step_bound hk hf i j hi hu) (T.w_pos j).le
  have he : (T.motionTrial hk t f).charge T j u - T.asTrial.charge T j u =
      T.w j * (dist ((T.motionTrial hk t f).X u) ((T.motionTrial hk t f).z j u) ^ 2 -
        dist (T.X u) (T.z j u) ^ 2) := by
    unfold Trial.charge w
    simp only [asTrial, motionTrial, div_pow]
    ring
  rw [he]
  linarith only [h]

theorem radius_change (hk : k < T.stop a) (ht : 0 ≤ t) {u : Label n}
    (hu : u ∈ T.Z (k+1) a) :
    (T.motionTrial hk t f).terminalCharge T u - T.asTrial.terminalCharge T u =
      t * (2 * T.chargeR u) + t^2 * (4 * T.chargeR u) := by
  have hp : 0 < factor t := by unfold factor; positivity
  simp only [Trial.terminalCharge, motionTrial, if_pos hu, asTrial,
    chargeR, R, div_pow, mul_pow, Real.sq_sqrt hp.le]
  unfold factor
  ring

def firstCost (i k : ℕ) (y : M) (u : Label n) : ℝ :=
  (∑ j ∈ range T.N, T.w j * T.slopeAt i k j y u) + 2 * T.chargeR u

def secondCost (u : Label n) : ℝ :=
  (∑ j ∈ range T.N, T.w j * (4 * T.D^2)) + 4 * T.chargeR u

theorem cost_bound (hk : k < T.stop a) (ht : 0 ≤ t) (hf : Bounds T.D y t f)
    (i : ℕ) (hi : i ≤ k) {u : Label n} (hu : u ∈ T.Z (k+1) a) :
    T.scoreDiff hk t f u ≤ t * T.firstCost i k y u + t^2 * T.secondCost u := by
  have hh := sum_le_sum (s := range T.N) fun j _ => T.level_change hk hf i j hi hu
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  unfold scoreDiff Trial.score firstCost secondCost
  linarith only [hh,T.radius_change (f := f) hk ht hu]

theorem first_eq (i k : ℕ) (a b : Label n) :
    avg (T.toCells.T (k+1) a) (T.firstCost i k (T.X b)) = T.derivative i k a b := by
  unfold derivative row firstCost
  rw [avg_add, avg_sum (T.toCells.T (k+1) a) (range T.N)
    (fun j u => T.w j * T.slopeAt i k j (T.X b) u), avg_mul]
  simp only [avg_mul]

/-- The induced action on the tested quotient is locally constant at the
identity. This is the sole homological input to the variation argument. -/
def StableAction (proj : H₂ K M →ₗ[K] Space n K) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ f : C(M,M), (∀ x, dist (f x) x < δ) →
    ∀ v, proj (induced K f v) = proj v

theorem motion_derivative [CompactSpace M] [Nonempty M]
    (C : ∀ x : M, ComparisonAt x n)
    (proj : H₂ K M →ₗ[K] Space n K) (hmin : T.Minimal proj)
    (ha : StableAction proj) {i : ℕ} (hi : i ≤ k) (hk : k < T.stop a) (b : Label n) :
    0 ≤ T.derivative i k a b := by
  obtain ⟨δ,hδ,ha⟩ := ha
  let C' := avg (T.toCells.T (k+1) a) T.secondCost
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ T.derivative i k a b + t * C' := by
    have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ/T.D :=
      (eventually_lt_nhds (div_pos hδ T.Dpos)).filter_mono nhdsWithin_le_nhds
    have ht₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/4 :=
      (eventually_lt_nhds (show (0 : ℝ) < 1/4 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [ht₁, ht₂, eventually_mem_nhdsWithin] with t hδ' hq ht
    change 0 < t at ht
    obtain ⟨f,hf⟩ := all_motion T.diam C (T.X b) ht.le hq.le
    have hact := ha (⟨f,hf.continuous ht.le⟩ : C(M,M))
      (fun x => (hf.near x).trans_lt ((lt_div_iff₀ T.Dpos).mp hδ'))
    have hb := T.score_nonneg proj hmin hk ht.le hf hact
    have hub := hb.trans (T.toCells.T_le (k+1) a (v := T.scoreDiff hk t f)
      (w := fun u => t * T.firstCost i k (T.X b) u + t^2 * T.secondCost u)
      fun _ hu => T.cost_bound hk ht.le hf i hi hu)
    rw [avg_add, avg_mul, avg_mul, T.first_eq] at hub
    apply nonneg_of_mul_nonneg_right _ ht
    unfold C'
    linarith only [hub]
  have ht : Tendsto (fun t : ℝ => T.derivative i k a b + t * C') (𝓝[>] 0)
      (𝓝 (T.derivative i k a b)) := by
    have hh : Continuous (fun t : ℝ => T.derivative i k a b + t * C') := by fun_prop
    simpa [ContinuousWithinAt] using (hh.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  exact ge_of_tendsto ht h

/-- Section 15, for a genuine minimum of the tree functional. -/
theorem variation_of_minimal [CompactSpace M] [Nonempty M]
    (C : ∀ x : M, ComparisonAt x n)
    (proj : H₂ K M →ₗ[K] Space n K) (hmin : T.Minimal proj)
    (ha : StableAction proj) : T.Variation :=
  T.variation_of_derivative C fun _ _ _ b hi hk _ => T.motion_derivative C proj hmin ha hi hk b

end Betti.Tree
