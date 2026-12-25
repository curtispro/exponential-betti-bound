import Betti.CoverLeaf
import Betti.Optimize

/-!
# Trial partitions

A trial tree may use any centers constant on its cells, even centers
which fail to minimize the spread, and arbitrary nonnegative radii.
A genuine tree is obtained by optimizing the centers and clipping the
radii to the common diameter bound. This gives a per-label difference
test against any global minimizer.
-/

noncomputable section
namespace Betti.Tree
open Real Finset Metric Mixed
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K]

structure Trial (n : ℕ) (M : Type*) extends Cells (Label n) where
  N : ℕ
  stop : Label n → ℕ
  horizon : ∀ a, stop a < N
  root : ∀ a, Z 0 a = univ
  repeated : ∀ a j, stop a ≤ j → Z j a = Z (stop a) a
  X : Label n → M
  r : Label n → ℝ
  rnn : ∀ a, 0 ≤ r a
  leaf : ∀ a b, b ∈ Z (stop a) a → stop a = stop b ∧ X a = X b ∧ r a = r b
  z : ℕ → Label n → M
  onCell : ∀ j a b, b ∈ Z j a → z j a = z j b

variable (T : Tree n M)

def asTrial : Trial n M where
  toCells := T.toCells
  N := T.N
  stop := T.stop
  horizon := T.horizon
  root := T.root
  repeated := T.repeated
  X := T.X
  r := T.r
  rnn := T.rnn
  leaf := T.leaf
  z := T.z
  onCell := T.onCell

namespace Trial
variable (S : Trial n M)

def charge (j : ℕ) (a : Label n) :=
  q ^ j * ((dist (S.X a) (S.z j a) / T.s j)^2 +
    q / (1-q) * (log (S.Z j a).card - log (S.Z (j+1) a).card))

def terminalCharge (a : Label n) :=
  q ^ S.stop a * (128 * n + L * (S.r a / T.s (S.stop a))^2)

def score (m : ℕ) (a : Label n) :=
  (∑ j ∈ range m, S.charge T j a) + S.terminalCharge T a

variable [CompactSpace M] [Nonempty M]
def center (A : Finset (Label n)) := Classical.choose (exists_best A S.X)

def actual : Tree n M where
  toCells := S.toCells
  N := S.N
  stop := S.stop
  horizon := S.horizon
  root := S.root
  repeated := S.repeated
  X := S.X
  r := fun a => min (S.r a) T.D
  rnn := fun a => le_min (S.rnn a) T.Dpos.le
  leaf := fun a b h => ⟨(S.leaf a b h).1, (S.leaf a b h).2.1,
    congrArg (fun x => min x T.D) (S.leaf a b h).2.2⟩
  z := fun j a => S.center (S.Z j a)
  onCell := fun j a b h => congrArg S.center (S.same j a b h).symm
  best := fun j a => Classical.choose_spec (exists_best (S.Z j a) S.X)
  D := T.D
  Dpos := T.Dpos
  diam := T.diam
  rle := fun _ => min_le_right _ _

variable (proj : H₂ K M →ₗ[K] Space n K)

theorem actual_supports (b : Module.Basis (Label n) K (Space n K))
    (hb : ∀ a, b a ∈ Wplus proj (S.X a) (S.r a)) :
    (S.actual T).Supports proj := by
  refine ⟨b, fun a => ?_⟩
  change b a ∈ Wplus proj (S.X a) (min (S.r a) T.D)
  by_cases h : S.r a ≤ T.D
  · rw [min_eq_left h]; exact hb a
  rw [min_eq_right (le_of_not_ge h)]
  have hle : Wplus proj (S.X a) (S.r a) ≤ Wplus proj (S.X a) T.D := by
    refine le_iInf₂ fun t ht => ?_
    apply le_trans (b := W proj (S.X a) (S.r a + 1)) (iInf₂_le _ (by linarith))
    apply imageIn_mono
    exact fun x _ => mem_ball.mpr ((T.diam x _).trans_lt ht)
  exact hle (hb a)

omit [MetricSpace M] [CompactSpace M] [Nonempty M] in
private theorem cell_values (j : ℕ) (a : Label n) (v : Label n → ℝ) :
    avg (S.toCells.T j a) v = 1 / ((S.Z j a).card : ℝ) * (∑ i ∈ S.Z j a, v i) := by
  unfold avg Cells.T
  simp only [ite_mul, zero_mul, ← sum_filter]
  have h : univ.filter (fun b => b ∈ S.Z j a) = S.Z j a := by ext; simp
  rw [h, mul_sum]

theorem actual_spread (j : ℕ) :
    (S.actual T).d j ≤ avg uniform (fun a => (dist (S.X a) (S.z j a) / T.s j)^2) := by
  let a₀ := fun i => (dist (S.X i) (S.center (S.Z j i)) / T.s j)^2
  let a₁ := fun i => (dist (S.X i) (S.z j i) / T.s j)^2
  change avg uniform a₀ ≤ avg uniform a₁
  rw [← S.toCells.stationary j a₀, ← S.toCells.stationary j a₁]
  apply avg_le _ uniform_nn
  intro a
  rw [cell_values, cell_values]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₀ : ∑ i ∈ S.Z j a, a₀ i =
      (∑ i ∈ S.Z j a, dist (S.X i) (S.center (S.Z j a)) ^ 2) / (T.s j)^2 := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun i hi => by simp only [a₀, S.same j a i hi, div_pow]
  have h₁ : ∑ i ∈ S.Z j a, a₁ i =
      (∑ i ∈ S.Z j a, dist (S.X i) (S.z j a) ^ 2) / (T.s j)^2 := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun i hi => by simp only [a₁, ← S.onCell j a i hi, div_pow]
  rw [h₀, h₁]
  exact div_le_div_of_nonneg_right (Classical.choose_spec (exists_best (S.Z j a) S.X) (S.z j a))
    (sq_nonneg _)

theorem actual_cost (m : ℕ) (hm : ∀ a, S.stop a < m) :
    (S.actual T).cost ≤ avg uniform (S.score T m) := by
  rw [(S.actual T).cost_range m hm]
  unfold score
  rw [avg_add, avg_sum uniform _ (fun j a => S.charge T j a)]
  apply add_le_add
  · apply sum_le_sum
    intro j _
    unfold charge costAt
    rw [avg_mul, avg_add, avg_mul, avg_sub]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg q_nonneg _)
    apply add_le_add (S.actual_spread T j)
    have he : (S.actual T).gain j = avg uniform (fun a => log (S.Z j a).card) -
        avg uniform (fun a => log (S.Z (j+1) a).card) := by
      unfold gain entropy
      rw [sub_sub_sub_cancel_left]
      rfl
    rw [he]
  · apply avg_le _ uniform_nn
    intro a
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg q_nonneg _)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by unfold L; positivity)
    exact pow_le_pow_left₀ (div_nonneg ((S.actual T).rnn a) (T.s_pos _).le)
      (div_le_div_of_nonneg_right (min_le_left _ _) (T.s_pos _).le) _

end Trial

theorem cost_eq_score (m : ℕ) (hm : ∀ a, T.stop a < m) :
    T.cost = avg uniform (T.asTrial.score T m) := by
  rw [T.cost_range m hm]
  unfold Trial.score
  rw [avg_add, avg_sum uniform _ (fun j a => T.asTrial.charge T j a)]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold Trial.charge costAt
  rw [avg_mul, avg_add, avg_mul, avg_sub]
  unfold gain entropy
  rw [sub_sub_sub_cancel_left]
  rfl

theorem trialCompare [CompactSpace M] [Nonempty M]
    (proj : H₂ K M →ₗ[K] Space n K) (hmin : T.Minimal proj)
    (S : Trial n M) (b : Module.Basis (Label n) K (Space n K))
    (hb : ∀ a, b a ∈ Wplus proj (S.X a) (S.r a))
    (m : ℕ) (ht : ∀ a, T.stop a < m) (hs : ∀ a, S.stop a < m) :
    0 ≤ ∑ i, (S.score T m i - T.asTrial.score T m i) := by
  have h := (hmin.2 (S.actual T) rfl (S.actual_supports T proj b hb)).trans
    (S.actual_cost T m hs)
  rw [T.cost_eq_score m ht] at h
  have hh := sub_nonneg.mpr h
  rw [← avg_sub] at hh
  unfold avg uniform at hh
  rw [← mul_sum] at hh
  have hp : 0 < 1 / (Fintype.card (Label n) : ℝ) := by
    simp only [Label, Fintype.card_fin]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (label_pos n))
  exact nonneg_of_mul_nonneg_right hh hp

end Betti.Tree
