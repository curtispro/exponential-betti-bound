import Betti.MixedError
import Betti.Tree
import Mathlib.Tactic.FieldSimp

/-!
# The mixed estimate on metric trees

Geometric input consists of a common comparison logarithm at each base
label and the normalized variation inequality of Section 15. The finite
joint law records all the labels chosen at once. Neither independence
of the labels nor a bound on the tree depth in terms of the dimension
is used.
-/
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Betti.Tree
open Mixed

variable {n : ℕ} {M Ω : Type*} [MetricSpace M] [Fintype Ω] (T : Tree n M)

def costs : Costs T.N (Label n) where
  r := T.dev
  stop := T.stop
  price a := L * T.R a ^ 2
  radial_nn k _ := div_nonneg dist_nonneg (T.s_pos k).le
  paid_nn a := mul_nonneg (by unfold L; norm_num) (sq_nonneg _)
  depth := T.horizon

/-- Squared distance in the units for the pair (i,k). -/
def delta (i k : ℕ) (a b : Label n) : ℝ :=
  dist (T.X a) (T.X b) ^ 2 / (T.s i * T.s k)

theorem scale_step (k : ℕ) : T.s (k+1) = T.s k / 2 := by
  unfold s
  rw [pow_succ (2 : ℝ) k, div_div]

theorem double_delta (i k : ℕ) (a b : Label n) :
    T.delta i (k+1) a b = 2 * T.delta i k a b := by
  unfold delta
  rw [T.scale_step]
  have hi := T.s_pos i
  have hk := T.s_pos k
  field_simp

def F (i : ℕ) (a b : Label n) (k : ℕ) : ℝ :=
  avg (T.toCells.T k a) fun u => T.delta i k u b

theorem F_stop (i : ℕ) (a b : Label n) (k : ℕ) (hk : T.stop a ≤ k) :
    T.F i a b k = T.delta i k a b := by
  refine Eq.trans ?_ (T.toCells.T_const k a (T.delta i k a b))
  apply T.toCells.T_congr
  intro u hu
  rw [T.repeated a k hk] at hu
  unfold delta
  rw [(T.leaf _ _ hu).2.1]

/-- Section 15 with both sides divided by s_i s_k. The right hand side
uses the triangle inequality through the i-center and w_k ≤ W_ik.
This is a hypothesis. No cost minimality is inferred from the tree. -/
def Variation : Prop :=
  ∀ (i k : ℕ) (a b : Label n), i ≤ k → k < T.stop a → b ∈ T.Z i a →
    mean i (T.F i a b) k - (1/2) * T.F i a b (k+1) ≤
      T.costs.localError T.toCells i k a b

variable (C : ∀ x : M, ComparisonAt x n) (c : Coupling Ω (Label n))
    (hc : c.cells = T.toCells)

include hc in
theorem common_cell {i h : ℕ} (hih : i ≤ h) (ω : Ω) :
    c.J i ω ∈ T.Z i (c.J h ω) := by
  rw [← hc]
  have hmem := c.cells.nested i h hih _ (c.mem h ω)
  rw [c.cells.same _ _ _ hmem]
  exact c.mem i ω

def mixedPath (hv : T.Variation) (he : c.cells = T.toCells)
    {i h : ℕ} (hih : i ≤ h) (ω : Ω) : Mixed.Path T.N i where
  m := T.stop (c.J h ω)
  depth := (T.horizon _).le
  f := T.F i (c.J h ω) (c.J i ω)
  last k := T.delta i k (c.J h ω) (c.J i ω)
  B k := T.costs.localError T.toCells i k (c.J h ω) (c.J i ω)
  error_nn k := T.costs.localError_nn _ _ k _ _
  scale k := T.double_delta _ k _ _
  stopped k := T.F_stop _ _ _ k
  vary k hk hm := hv i k _ _ hk hm (T.common_cell c he hih ω)

def vec (k : ℕ) (ω : Ω) : Tangent n :=
  (T.s k)⁻¹ • (C (T.X (c.P ω))).vec (T.X (c.J k ω))

def diag (h : ℕ) : ℝ := avg c.μ fun ω => ‖T.vec C c h ω‖ ^ 2

def off (i h : ℕ) : ℝ := avg c.μ fun ω => 2 * ⟪T.vec C c i ω, T.vec C c h ω⟫

include hc in
theorem diag_le (h : ℕ) : T.diag C c h ≤ 4 * T.d h := by
  have hs : ∀ ω, ‖T.vec C c h ω‖ ≤ T.dev h (c.P ω) + T.dev h (c.J h ω) := by
    intro ω
    unfold vec dev
    have hm := c.mem h ω
    rw [hc] at hm
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (T.s_pos _).le),
      ComparisonAt.radial, mul_comm, ← div_eq_mul_inv, ← add_div,
      ← T.onCell h _ _ hm, add_comm]
    refine div_le_div_of_nonneg_right ?_ (T.s_pos h).le
    exact dist_triangle_right _ _ _
  have hh (ω : Ω) :
      ‖T.vec C c h ω‖ ^ 2 ≤
        2 * T.dev h (c.P ω) ^ 2 + 2 * T.dev h (c.J h ω) ^ 2 := by
    have he := pow_le_pow_left₀ (norm_nonneg _) (hs ω) 2
    nlinarith only [he, sq_nonneg (T.dev h (c.P ω) - T.dev h (c.J h ω))]
  refine (avg_le _ c.nn hh).trans ?_
  rw [avg_add, avg_mul, avg_mul, c.origin (fun a => T.dev h a ^ 2),
      c.marginal h (fun a => T.dev h a ^ 2)]
  unfold d
  exact le_of_eq (by ring)

theorem ratio {i h : ℕ} (hi : i ≤ h) : T.s h / T.s i = (1/2)^(h-i) := by
  induction h, hi using Nat.le_induction with
  | base => rw [Nat.sub_self, pow_zero, div_self (T.s_pos i).ne']
  | succ h hi ih =>
    rw [T.scale_step, show h+1-i = h-i+1 by omega, pow_succ, ← ih]
    ring

theorem hinge {i h : ℕ} (hi : i < h) (ω : Ω) :
    2 * ⟪T.vec C c i ω, T.vec C c h ω⟫ ≤ K (1/2) 1 i h * ‖T.vec C c h ω‖ ^ 2 +
      T.delta i h (c.P ω) (c.J i ω) -
      T.delta i h (c.J h ω) (c.J i ω) := by
  let a := c.P ω
  let b := c.J i ω
  let t := c.J h ω
  have he := (C (T.X a)).commonHinge (T.X b) (T.X t)
  rw [dist_comm (T.X b) (T.X a), dist_comm (T.X b) (T.X t)] at he
  unfold vec delta K
  rw [if_pos (show i+1 ≤ h from hi), ← T.ratio hi.le,
    real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (T.s_pos _).le), ComparisonAt.radial]
  have hp := T.s_pos i
  have hp' := T.s_pos h
  field_simp
  dsimp [a,b,t] at he
  linarith only [he]

include hc in
theorem off_le (hv : T.Variation) {i h : ℕ} (hi : i < h) :
    T.off C c i h ≤ pairBound T.N T.d T.t i h := by
  let u := fun k => avg c.μ (fun ω => T.delta i k (c.P ω) (c.J i ω))
  refine pair_of_paths c.μ (T.mixedPath c hv hc hi.le) u _ c.nn hi.le ?_ ?_ ?_ ?_
  · intro k
    simp only [u, T.double_delta, avg_mul]
  · intro k hik hkh
    change avg c.μ (fun ω => T.F i (c.J h ω) (c.J i ω) k) = u k
    unfold F
    rw [← hc]
    exact c.cancellation hik hkh (T.delta i k)
  · have he := avg_le c.μ c.nn (T.hinge C c hi)
    rw [avg_sub, avg_add, avg_mul c.μ (K (1/2) 1 i h)] at he
    exact he.trans (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left
      (T.diag_le C c hc h) (K_nonneg (by norm_num) _ _ _)) le_rfl) le_rfl)
  · intro k _
    change avg c.μ (fun ω => T.costs.localError T.toCells i k (c.J h ω) (c.J i ω)) ≤ _
    rw [← hc]
    exact T.costs.error_avg c i k h

theorem split_energy (N : ℕ) (v : ℕ → Tangent n) :
    ‖∑ h ∈ range N, v h‖ ^ 2 = (∑ h ∈ range N, ‖v h‖ ^ 2) +
      ∑ i ∈ range N, ∑ h ∈ range N, if i < h then 2 * ⟪v i, v h⟫ else 0 := by
  let b := fun (i h : ℕ) => if i < h then ⟪v i, v h⟫ else 0
  have he (i h : ℕ) : ⟪v i, v h⟫ =
      (if i = h then ‖v i‖ ^ 2 else 0) + b i h + b h i := by
    rcases lt_trichotomy i h with hi | hi | hi
    · simp [b, hi, hi.ne, not_lt.mpr hi.le]
    · subst h
      simp [b, real_inner_self_eq_norm_sq]
    · simp [b, hi, hi.ne', not_lt.mpr hi.le, real_inner_comm (v h) (v i)]
  have ht : (∑ i ∈ range N, ∑ h ∈ range N, b h i) = ∑ i ∈ range N, ∑ h ∈ range N, b i h :=
    sum_comm
  have hd : (∑ i ∈ range N, ∑ h ∈ range N, if i = h then ‖v i‖ ^ 2 else 0) =
      ∑ i ∈ range N, ‖v i‖ ^ 2 := by
    apply sum_congr rfl
    intro i hi
    simp [hi]
  have hb (i h : ℕ) : (if i < h then 2 * ⟪v i, v h⟫ else 0) = b i h + b i h := by
    by_cases hi : i < h <;> simp [b, hi, two_mul]
  conv_lhs =>
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, he, sum_add_distrib, hd, ht]
  simp only [hb, sum_add_distrib, add_assoc]

theorem energy :
    avg c.μ (fun ω => ‖∑ h ∈ range T.N, T.vec C c h ω‖ ^ 2) =
      (∑ h ∈ range T.N, T.diag C c h) + ∑ i ∈ range T.N, ∑ h ∈ range T.N,
        if i < h then T.off C c i h else 0 := by
  have he (ω : Ω) := split_energy T.N (fun h => T.vec C c h ω)
  simp only [he]
  rw [avg_add, avg_sum c.μ (range T.N) (fun h ω => ‖T.vec C c h ω‖ ^ 2)]
  apply congrArg ((∑ h ∈ range T.N, T.diag C c h) + ·)
  let b := fun (i h : ℕ) (ω : Ω) =>
    if i < h then 2 * ⟪T.vec C c i ω, T.vec C c h ω⟫ else 0
  rw [avg_sum c.μ (range T.N) (fun i ω => ∑ h ∈ range T.N, b i h ω)]
  apply sum_congr rfl
  intro i _
  rw [avg_sum c.μ (range T.N) (b i)]
  apply sum_congr rfl
  intro h _
  by_cases hi : i < h
  · simp only [b, if_pos hi, off]
  · simp [b, hi, avg]

/-- The mixed-term hypothesis is discharged using the Section 15
variation inequality, a finite coupling and metric comparison. -/
def mixedData (he : c.cells = T.toCells) (hv : T.Variation) :
    MixedData T.spread T.terminal
      (avg c.μ (fun ω => ‖∑ h ∈ range T.N, T.vec C c h ω‖ ^ 2)) where
  N := T.N
  d := T.d
  t := T.t
  diag := T.diag C c
  off := T.off C c
  d_nonneg := T.d_nn
  t_nonneg := T.t_nn
  d_sum := rfl
  t_sum := rfl
  diag_le h _ := T.diag_le C c he h
  off_le _ _ hi _ := T.off_le C c he hv hi
  energy := T.energy C c

end Betti.Tree
