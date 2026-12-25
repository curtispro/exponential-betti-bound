import Betti.TreeBounds
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic

/-! Compactness of the actual tree optimization. The cost is divided by u₀.
Writing its entropy part in terms of entropy increments sums the infinite
geometric tail exactly. The ambient homology is projected to coordinates. -/
noncomputable section
namespace Betti
open Finset Real Mixed Filter
open scoped Topology
universe u
abbrev Space (n : ℕ) (K : Type u) := Label n → K
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K]
namespace Tree
variable (T : Tree n M)

def Supports (proj : H₂ K M →ₗ[K] Space n K) : Prop :=
  ∃ B : Module.Basis (Label n) K (Space n K), ∀ a, B a ∈ Wplus proj (T.X a) (T.r a)

def price (a : Label n) :=
  q ^ T.stop a * (128 * (n:ℝ) + L * T.R a ^ 2)
def costAt (i : ℕ) := q ^ i * (T.d i + q/(1-q) * T.gain i)
def cost := (∑ i ∈ range T.N, T.costAt i) + avg uniform T.price

theorem price_nn (a : Label n) : 0 ≤ T.price a := by
  have := q_nonneg
  unfold price L
  positivity

theorem costAt_nn (i : ℕ) : 0 ≤ T.costAt i := by
  have := T.d_nn i
  have := T.gain_nn i
  have := q_nonneg
  have : 0 < 1 - q := sub_pos.mpr q_lt
  unfold costAt
  positivity

theorem price_le (a : Label n) :
    T.price a ≤ (testRank n : ℝ) * T.cost := by
  have h := single_le_sum (s := univ) (f := fun b => uniform b * T.price b)
    (fun b _ => mul_nonneg (uniform_nn b) (T.price_nn b)) (mem_univ a)
  have g : uniform a * T.price a ≤ T.cost :=
    h.trans (le_add_of_nonneg_left (sum_nonneg fun i _ => T.costAt_nn i))
  rw [uniform, Fintype.card_fin, one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr (label_pos n))] at g
  exact g

theorem radial_price (a : Label n) :
    (4*q) ^ T.stop a * (T.r a / T.D)^2 ≤ T.price a := by
  have h : (4*q) ^ T.stop a * (T.r a / T.D)^2 =
      q ^ T.stop a * (L * T.R a ^ 2) := by
    unfold R s L
    rw [mul_pow, div_pow, div_pow, div_pow, ← pow_mul, mul_comm (T.stop a),
      pow_mul, show (2:ℝ)^2 = 4 from by norm_num]
    have := T.Dpos
    field_simp
  rw [h]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
    (pow_nonneg q_nonneg _)

theorem zero_after {i : ℕ} (hi : ∀ a, T.stop a ≤ i) : T.costAt i = 0 := by
  have he (j : ℕ) (hj : i ≤ j) : T.logsize j = T.logsize i := by
    funext a
    rw [logsize, logsize, T.repeated a j ((hi a).trans hj), T.repeated a i (hi a)]
  have hg : T.gain i = 0 := by
    rw [gain, entropy, entropy, he (i+1) (by omega), sub_self]
  have hd : T.d i = 0 := by
    unfold d avg
    apply sum_eq_zero
    intro a _
    have hb := T.best i a (T.X a)
    have hz : (∑ b ∈ T.Z i a, dist (T.X b) (T.X a) ^ 2) = 0 := by
      apply sum_eq_zero
      intro b h
      rw [T.repeated a _ (hi a)] at h
      simp [(T.leaf a b h).2.1]
    rw [hz] at hb
    have hs := (single_le_sum (f := fun b => dist (T.X b) (T.z i a) ^ 2)
      (fun _ _ => sq_nonneg _) (T.mem i a)).trans hb
    have h0 : dist (T.X a) (T.z i a) = 0 := by nlinarith
    simp [dev,h0]
  simp [costAt,hg,hd]

theorem cost_range (m : ℕ) (hm : ∀ a, T.stop a < m) :
    T.cost = (∑ i ∈ range m, T.costAt i) + avg uniform T.price := by
  unfold cost
  congr 1
  rcases le_total T.N m with h|h
  · exact sum_subset (range_mono h) fun i _ hi =>
      T.zero_after fun a => (T.horizon a).le.trans (Nat.le_of_not_gt (mt mem_range.mpr hi))
  · exact (sum_subset (range_mono h) fun i _ hi =>
      T.zero_after fun a => (hm a).le.trans (Nat.le_of_not_gt (mt mem_range.mpr hi))).symm

abbrev Config (n : ℕ) (M : Type*) := (Label n → M × ℝ) × (ℕ → Label n → M)
def config : Config n M := (fun a => (T.X a, T.r a), T.z)

variable (proj : H₂ K M →ₗ[K] Space n K)

def valid : Set (Config n M) := {x |
  (∀ a, (x.1 a).2 ∈ Set.Icc 0 T.D) ∧
  (∃ B : Module.Basis (Label n) K (Space n K),
    ∀ a, B a ∈ Wplus proj (x.1 a).1 (x.1 a).2) ∧
  (∀ a b, b ∈ T.Z (T.stop a) a → x.1 a = x.1 b) ∧
  (∀ i a b, b ∈ T.Z i a → x.2 i a = x.2 i b) ∧
  ∀ i a y, ∑ b ∈ T.Z i a, dist (x.1 b).1 (x.2 i a) ^ 2 ≤
    ∑ b ∈ T.Z i a, dist (x.1 b).1 y ^ 2}

theorem valid_self (h : T.Supports proj) : T.config ∈ T.valid proj := by
  exact ⟨fun a => ⟨T.rnn a,T.rle a⟩,h,
    fun a b hb => Prod.ext (T.leaf a b hb).2.1 (T.leaf a b hb).2.2,
    T.onCell,T.best⟩

def changeConfig (x : Config n M) (hx : x ∈ T.valid proj) : Tree n M :=
  { T with
    X := fun a => (x.1 a).1
    r := fun a => (x.1 a).2
    rnn := fun a => (hx.1 a).1
    rle := fun a => (hx.1 a).2
    z := x.2
    leaf := fun a b hb => ⟨(T.leaf a b hb).1, congrArg Prod.fst (hx.2.2.1 a b hb),
      congrArg Prod.snd (hx.2.2.1 a b hb)⟩
    onCell := hx.2.2.2.1
    best := hx.2.2.2.2 }

def objective (x : Config n M) : ℝ :=
  (∑ i ∈ range T.N, q ^ i *
    (avg uniform (fun a => (dist (x.1 a).1 (x.2 i a) / T.s i)^2) + q/(1-q)*T.gain i)) +
    avg uniform (fun a => q ^ T.stop a * (128 * n + L * ((x.1 a).2 / T.s (T.stop a))^2))

theorem continuous_objective : Continuous T.objective := by
  unfold objective avg
  fun_prop

theorem cost_changed (x : Config n M) (hx : x ∈ T.valid proj) :
    (T.changeConfig proj x hx).cost = T.objective x := rfl

def Minimal : Prop := T.Supports proj ∧
  ∀ U : Tree n M, U.D = T.D → U.Supports proj → T.cost ≤ U.cost

theorem compact_valid [CompactSpace M] : IsCompact (T.valid proj) := by
  unfold valid
  rw [Set.setOf_and]
  apply IsCompact.inter_right
  · have hc : IsCompact {z : Label n → M × ℝ | ∀ a, z a ∈ Set.univ ×ˢ Set.Icc 0 T.D} :=
      isCompact_pi_infinite fun _ => isCompact_univ.prod isCompact_Icc
    convert hc.prod (isCompact_univ (X := ℕ → Label n → M)) using 1
    ext
    simp
  simp only [Set.setOf_and]
  refine IsClosed.inter ((closed_feasible proj (Label n)).preimage continuous_fst) ?_
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun y =>
      isClosed_le (by fun_prop) (by fun_prop)

end Tree
end Betti
