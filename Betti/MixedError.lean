import Betti.MixedLaw

/-!
# The three costs before averaging

The scales are absorbed into the distances. For label a, r j a means
d(X(a),z_j(a))/s_j and price a means Λ(a)/u_{ℓ(a)}. Each level of the
mixed cost is measured separately, using the normalized form of (13a).
-/
open Finset
noncomputable section
namespace Betti.Mixed
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem avg_nn {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {v : Ω → ℝ}
    (hv : ∀ ω, 0 ≤ v ω) : 0 ≤ avg μ v :=
  sum_nonneg fun ω _ => mul_nonneg (hμ ω) (hv ω)

theorem avg_cs {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (v w : Ω → ℝ) :
    avg μ (fun ω => v ω * w ω) ≤
      Real.sqrt (avg μ (fun ω => v ω ^ 2) * avg μ (fun ω => w ω ^ 2)) := by
  have hs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset Ω)
    (fun ω => Real.sqrt (μ ω) * v ω) (fun ω => Real.sqrt (μ ω) * w ω)
  have hp (ω : Ω) : Real.sqrt (μ ω) * v ω * (Real.sqrt (μ ω) * w ω) =
      μ ω * (v ω * w ω) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hμ _)]
  simp only [hp, mul_pow, Real.sq_sqrt (hμ _)] at hs
  rw [Real.sqrt_mul (avg_nn hμ (fun ω => sq_nonneg (v ω)))]
  exact hs

theorem avg_prod (μ : Ω → ℝ) (p : Ω → ι → ℝ) (f : Ω → ι → ℝ) :
    avg μ (fun ω => avg (p ω) (f ω)) =
    avg (fun t : Ω × ι => μ t.1 * p t.1 t.2) (fun t => f t.1 t.2) := by
  simp only [avg, Fintype.sum_prod_type, mul_sum, mul_assoc]

variable [DecidableEq ι]

structure Costs (N : ℕ) (ι : Type*) where
  r : ℕ → ι → ℝ
  stop : ι → ℕ
  price : ι → ℝ
  radial_nn : ∀ j a, 0 ≤ r j a
  paid_nn : ∀ a, 0 ≤ price a
  depth : ∀ a, stop a < N

namespace Costs
variable {N : ℕ} (x : Costs N ι) (c : Coupling Ω ι)

omit [DecidableEq ι] in
def d (j : ℕ) : ℝ := avg uniform fun a => x.r j a ^ 2

omit [DecidableEq ι] in
def t (l : ℕ) : ℝ :=
  avg uniform fun a => if l = x.stop a then x.price a else 0

omit [DecidableEq ι] in
theorem d_nn (j : ℕ) : 0 ≤ x.d j := avg_nn uniform_nn fun _ => sq_nonneg _

omit [DecidableEq ι] in
theorem t_nn (l : ℕ) : 0 ≤ x.t l := by
  apply avg_nn uniform_nn
  intro a
  split
  · exact x.paid_nn a
  · exact le_rfl

omit [DecidableEq ι] in
theorem t_sum : ∑ l ∈ range N, x.t l = avg uniform x.price := by
  unfold t
  rw [← avg_sum uniform (range N) (fun l a => if l = x.stop a then x.price a else 0)]
  simp only [sum_ite_eq', mem_range, if_pos (x.depth _)]

/-- The cross cost at an earlier level j. The triangle inequality has
already been applied through the common i-center of a fresh label u
and the coarser choice b. -/
def product (Z : Cells ι) (j i k : ℕ) (a b : ι) : ℝ :=
  avg (Z.T (k+1) a) fun u => x.r j u * (x.r i u + x.r i b)

theorem product_avg (j i k h : ℕ) :
    avg c.μ (fun ω => x.product c.cells j i k (c.J h ω) (c.J i ω)) ≤
      2 * Real.sqrt (x.d j * x.d i) := by
  let p := fun ω => c.cells.T (k+1) (c.J h ω)
  let m := fun a : Ω × ι => c.μ a.1 * p a.1 a.2
  have hm : ∀ a, 0 ≤ m a := fun a => mul_nonneg (c.nn a.1) (c.cells.T_nn _ _ _)
  have freshSq (l : ℕ) : avg m (fun t => x.r l t.2 ^ 2) = x.d l :=
    (avg_prod c.μ p (fun _ u => x.r l u ^ 2)).symm.trans
      (c.fresh h (k+1) (fun u => x.r l u ^ 2))
  have coarseSq : avg m (fun t => x.r i (c.J i t.1) ^ 2) = x.d i := by
    refine (avg_prod c.μ p (fun ω _ => x.r i (c.J i ω) ^ 2)).symm.trans ?_
    simp only [p, Cells.T_const]
    exact c.marginal i (fun a => x.r i a ^ 2)
  have h1 := avg_cs hm (fun t => x.r j t.2) (fun t => x.r i t.2)
  have h2 := avg_cs hm (fun t => x.r j t.2) (fun t => x.r i (c.J i t.1))
  rw [freshSq, freshSq] at h1
  rw [freshSq, coarseSq] at h2
  unfold product
  rw [avg_prod c.μ p (fun ω u => x.r j u * (x.r i u + x.r i (c.J i ω)))]
  simp only [mul_add]
  rw [avg_add, two_mul]
  exact add_le_add h1 h2

/-- The two spread terms for i ≤ j ≤ k and the descendant term for
j > k. Each has the same expected contribution. -/
def V (Z : Cells ι) (j : ℕ) (a : ι) : ℝ := avg (Z.T j a) fun u => x.r j u ^ 2

def spread (Z : Cells ι) (j k : ℕ) (a : ι) : ℝ :=
  if j ≤ k then x.V Z j a + avg (Z.T (k+1) a) (fun u => x.r j u ^ 2)
  else 2 * avg (Z.T (k+1) a) (x.V Z j)

theorem spread_avg (j k h : ℕ) :
    avg c.μ (fun ω => x.spread c.cells j k (c.J h ω)) = 2 * x.d j := by
  have hv : avg uniform (x.V c.cells j) = x.d j :=
    c.cells.stationary j (fun a => x.r j a ^ 2)
  by_cases hj : j ≤ k
  · simp only [spread, if_pos hj]
    rw [avg_add, c.marginal, c.fresh, hv, two_mul]
    rfl
  · simp only [spread, if_neg hj]
    rw [avg_mul, c.fresh, hv]

/-- K has a strict lag here. Its zero values remove all labels with
stop ≤ k before taking the average. -/
def fee (Z : Cells ι) (k : ℕ) (a : ι) : ℝ :=
  avg (Z.T (k+1) a) fun u => K q 1 k (x.stop u) * x.price u

theorem fee_avg (k h : ℕ) :
    avg c.μ (fun ω => x.fee c.cells k (c.J h ω)) = terminal N x.t k := by
  unfold fee terminal t
  rw [c.fresh]
  simp_rw [← avg_mul]
  rw [← avg_sum uniform (range N)
    (fun l a => K q 1 k l * (if l = x.stop a then x.price a else 0))]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, if_pos (x.depth _)]

/-- Normalized form of the right hand side in (13a), replacing W_ik
by the smaller w_k and applying the triangle inequality in product. -/
def localError (Z : Cells ι) (i k : ℕ) (a b : ι) : ℝ :=
  K q 0 i k *
    (2 * (∑ j ∈ range N, K q 1 j i * x.product Z j i k a b) +
      (∑ j ∈ range N, K q 0 i j * x.spread Z j k a)) +
  K (1/2) 0 i k * (2 * x.fee Z k a)

theorem localError_nn (Z : Cells ι) (i k : ℕ) (a b : ι) :
    0 ≤ x.localError Z i k a b := by
  have hprod (j : ℕ) : 0 ≤ x.product Z j i k a b :=
    avg_nn (Z.T_nn _ _) fun u => mul_nonneg (x.radial_nn _ _)
      (add_nonneg (x.radial_nn _ _) (x.radial_nn _ _))
  have hv (j : ℕ) (w : ι) : 0 ≤ x.V Z j w :=
    avg_nn (Z.T_nn _ _) fun _ => sq_nonneg _
  have hsp (j : ℕ) : 0 ≤ x.spread Z j k a := by
    unfold spread
    split
    · exact add_nonneg (hv _ _) (avg_nn (Z.T_nn _ _) fun _ => sq_nonneg _)
    · exact mul_nonneg (by norm_num) (avg_nn (Z.T_nn _ _) (hv j))
  have hf : 0 ≤ x.fee Z k a := avg_nn (Z.T_nn _ _) fun u =>
    mul_nonneg (K_nonneg q_nonneg _ _ _) (x.paid_nn u)
  exact add_nonneg
    (mul_nonneg (K_nonneg q_nonneg _ _ _)
      (add_nonneg (mul_nonneg (by norm_num)
        (sum_nonneg fun j _ => mul_nonneg (K_nonneg q_nonneg _ _ _) (hprod j)))
        (sum_nonneg fun j _ => mul_nonneg (K_nonneg q_nonneg _ _ _) (hsp j))))
    (mul_nonneg (K_nonneg (by norm_num) _ _ _) (mul_nonneg (by norm_num) hf))

/-- Equation (15a). Only the three marginal identities of the finite
coupling enter the estimate. -/
theorem error_avg (i k h : ℕ) :
    avg c.μ (fun ω => x.localError c.cells i k (c.J h ω) (c.J i ω)) ≤
    error N x.d x.t i k := by
  have hp : avg c.μ (fun ω => ∑ j ∈ range N, K q 1 j i *
       x.product c.cells j i k (c.J h ω) (c.J i ω)) ≤ 2 * early N x.d i := by
    rw [avg_sum c.μ (range N) (fun j ω => K q 1 j i *
      x.product c.cells j i k (c.J h ω) (c.J i ω)), early, mul_sum]
    apply sum_le_sum
    intro j _
    rw [avg_mul, mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (x.product_avg c j i k h) (K_nonneg q_nonneg _ _ _)
  have hs : avg c.μ (fun ω => ∑ j ∈ range N, K q 0 i j *
      x.spread c.cells j k (c.J h ω)) = 2 * late N x.d i := by
    rw [avg_sum c.μ (range N) (fun j ω => K q 0 i j *
      x.spread c.cells j k (c.J h ω)), late, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [avg_mul, x.spread_avg, mul_left_comm (2 : ℝ)]
  unfold localError error
  rw [avg_add, avg_mul, avg_mul, avg_add, avg_mul, hs, avg_mul, x.fee_avg]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (by linarith only [hp]) (K_nonneg q_nonneg _ _ _)) le_rfl

end Costs
end Betti.Mixed
