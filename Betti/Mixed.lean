import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Summing the mixed terms

Finite version of the summations in Sections 17–18.  All arrays are zero
outside the levels of interest, or have simply been restricted to those
levels. One can include the last stopping level itself. In particular the
cutoff in the terminal term is strict.
-/

open Finset

noncomputable section
namespace Betti
namespace Mixed

/-- Forward geometric kernel, with lag at least `a`. -/
def K (r : ℝ) (a i j : ℕ) : ℝ := if i + a ≤ j then r ^ (j - i) else 0

theorem K_nonneg {r : ℝ} (hr : 0 ≤ r) (a i j : ℕ) : 0 ≤ K r a i j := by
  unfold K
  split
  · exact pow_nonneg hr _
  · exact le_rfl

/-- Each nonzero geometric weight is charged to a distinct exponent. -/
private theorem geom_charge {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (s : Finset ℕ) (f : ℕ → ℕ) (a N : ℕ) (hi : Set.InjOn f ↑s)
    (hb : ∀ x ∈ s, f x < N) :
    ∑ x ∈ s, r ^ (f x + a) ≤ r ^ a / (1 - r) := by
  calc
    _ = ∑ j ∈ s.image f, r ^ (j + a) := (sum_image hi).symm
    _ ≤ ∑ j ∈ range N, r ^ (j + a) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (hb x hx)
      · exact fun j _ _ => pow_nonneg hr _
    _ ≤ _ := by
      simp_rw [pow_add]
      rw [← sum_mul, div_eq_mul_inv, mul_comm (r ^ a)]
      have hs : (∑ j ∈ range N, r ^ j) ≤ (1 - r)⁻¹ := by
        rw [← one_div, le_div_iff₀ (sub_pos.mpr hr'), geom_sum_mul_neg]
        exact sub_le_self _ (pow_nonneg hr _)
      exact mul_le_mul_of_nonneg_right hs (pow_nonneg hr a)

theorem K_row {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (a N i : ℕ) :
    ∑ j ∈ range N, K r a i j ≤ r ^ a / (1 - r) := by
  unfold K
  rw [← sum_filter]
  let s := (range N).filter fun j => i + a ≤ j
  let f := fun j : ℕ => j - i - a
  have hi : Set.InjOn f ↑s := by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    dsimp [f] at he
    omega
  have hb : ∀ j ∈ s, f j < N := by
    intro j hj
    have h := mem_range.mp (mem_filter.mp hj).1
    dsimp [f]
    omega
  refine le_of_eq_of_le (sum_congr rfl ?_) (geom_charge hr hr' s f a N hi hb)
  intro j hj
  have h := (mem_filter.mp hj).2
  dsimp [f]
  congr 1
  omega

theorem K_col {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (a N j : ℕ) :
    ∑ i ∈ range N, K r a i j ≤ r ^ a / (1 - r) := by
  unfold K
  rw [← sum_filter]
  let s := (range N).filter fun i => i + a ≤ j
  let f := fun i : ℕ => j - i - a
  have hi : Set.InjOn f ↑s := by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    dsimp [f] at he
    omega
  have hb : ∀ i ∈ s, f i < j + 1 := by
    intro i _
    dsimp [f]
    omega
  refine le_of_eq_of_le (sum_congr rfl ?_) (geom_charge hr hr' s f a (j+1) hi hb)
  intro i hi'
  have h := (mem_filter.mp hi').2
  dsimp [f]
  congr 1
  omega

theorem sum_by_row {N : ℕ} {B : ℝ} (k : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (hk : ∀ i, ∑ j ∈ range N, k i j ≤ B) (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ range N, ∑ j ∈ range N, k i j * x i ≤ B * ∑ i ∈ range N, x i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hk i) (hx i)

theorem sum_by_col {N : ℕ} {B : ℝ} (k : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (hk : ∀ j, ∑ i ∈ range N, k i j ≤ B) (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ range N, ∑ j ∈ range N, k i j * x j ≤ B * ∑ i ∈ range N, x i := by
  rw [sum_comm]
  exact sum_by_row (fun j i => k i j) x hk hx

def q : ℝ := Real.sqrt (1/2)

theorem q_nonneg : 0 ≤ q := Real.sqrt_nonneg _

theorem q_sq : q ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)

theorem q_bound : q ≤ 17/24 := by
  unfold q
  rw [Real.sqrt_le_iff]
  norm_num

theorem q_lt : q < 1 := lt_of_le_of_lt q_bound (by norm_num)

private theorem q0_bound : q ^ 0 / (1-q) ≤ 24/7 := by
  rw [div_le_iff₀ (sub_pos.mpr q_lt), pow_zero]
  linarith only [q_bound]

private theorem q1_bound : q ^ 1 / (1-q) ≤ 17/7 := by
  rw [div_le_iff₀ (sub_pos.mpr q_lt), pow_one]
  linarith only [q_bound]

/-- The first factor in the contribution from levels strictly before i. -/
def early (N : ℕ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range N, K q 1 j i * Real.sqrt (d j * d i)

/-- Spread at levels at or after i. -/
def late (N : ℕ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range N, K q 0 i j * d j

/-- Here t l is the contribution to S from labels stopping at depth l.
The lag of 1 enforces k < l. -/
def terminal (N : ℕ) (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ range N, K q 1 k l * t l

theorem early_nn (N : ℕ) (d : ℕ → ℝ) (i : ℕ) : 0 ≤ early N d i :=
  sum_nonneg fun _ _ => mul_nonneg (K_nonneg q_nonneg _ _ _) (Real.sqrt_nonneg _)

theorem late_nn (N : ℕ) {d : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j) (i : ℕ) :
    0 ≤ late N d i :=
  sum_nonneg fun j _ => mul_nonneg (K_nonneg q_nonneg _ _ _) (hd j)

theorem terminal_nn (N : ℕ) {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j) (k : ℕ) :
    0 ≤ terminal N t k :=
  sum_nonneg fun j _ => mul_nonneg (K_nonneg q_nonneg _ _ _) (ht j)

theorem early_sum (N : ℕ) {d : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j) :
    ∑ i ∈ range N, early N d i ≤ 17/7 * ∑ i ∈ range N, d i := by
  have h1 := sum_by_row (N := N) (fun i j => K q 1 j i) d
    (fun i => (K_col q_nonneg q_lt 1 N i).trans q1_bound) hd
  have h2 := sum_by_col (N := N) (fun i j => K q 1 j i) d
    (fun j => (K_row q_nonneg q_lt 1 N j).trans q1_bound) hd
  calc
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N,
           (K q 1 j i * d i + K q 1 j i * d j) / 2 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have ha : Real.sqrt (d j * d i) ≤ (d i + d j) / 2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨div_nonneg (add_nonneg (hd i) (hd j)) (by norm_num),
          by nlinarith only [sq_nonneg (d i - d j)]⟩
      rw [← mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ha (K_nonneg q_nonneg _ _ _)
    _ ≤ _ := by
      simp_rw [← sum_div, sum_add_distrib]
      linarith only [h1, h2]

theorem late_sum (N : ℕ) {d : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j) :
    ∑ i ∈ range N, late N d i ≤ 24/7 * ∑ j ∈ range N, d j :=
  sum_by_col (K q 0) d (fun j => (K_col q_nonneg q_lt 0 N j).trans q0_bound) hd

theorem terminal_sum (N : ℕ) {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j) :
    ∑ k ∈ range N, terminal N t k ≤ 17/7 * ∑ l ∈ range N, t l :=
  sum_by_col (K q 1) t (fun l => (K_col q_nonneg q_lt 1 N l).trans q1_bound) ht

/-- Normalized error M_ik / (s_i s_k), taken to be zero for k < i.
The three parts are from (15a), with all scale ratios expanded. -/
def error (N : ℕ) (d t : ℕ → ℝ) (i k : ℕ) : ℝ :=
  K q 0 i k * (4 * early N d i + 2 * late N d i) +
  K (1/2) 0 i k * (2 * terminal N t k)

theorem error_nn (N : ℕ) {d t : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, 0 ≤ t j) (i k : ℕ) :
    0 ≤ error N d t i k :=
  add_nonneg
    (mul_nonneg (K_nonneg q_nonneg _ _ _)
      (add_nonneg (mul_nonneg (by norm_num) (early_nn N d i))
                  (mul_nonneg (by norm_num) (late_nn N hd i))))
    (mul_nonneg (K_nonneg (by norm_num) _ _ _)
      (mul_nonneg (by norm_num) (terminal_nn N ht k)))

theorem error_sum (N : ℕ) {d t : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, 0 ≤ t j) :
    ∑ i ∈ range N, ∑ k ∈ range N, error N d t i k ≤
      60 * ∑ j ∈ range N, d j + 10 * ∑ l ∈ range N, t l := by
  have h1 := sum_by_row (N := N) (K q 0)
    (fun i => 4 * early N d i + 2 * late N d i)
    (fun i => (K_row q_nonneg q_lt 0 N i).trans q0_bound)
    (fun i => add_nonneg (mul_nonneg (by norm_num) (early_nn N d i))
                         (mul_nonneg (by norm_num) (late_nn N hd i)))
  have h2 := sum_by_col (N := N) (B := 2) (K (1/2) 0)
    (fun k => 2 * terminal N t k)
    (fun k => (K_col (r := 1/2) (by norm_num) (by norm_num) 0 N k).trans (by norm_num))
    (fun k => mul_nonneg (by norm_num) (terminal_nn N ht k))
  simp only [error, sum_add_distrib]
  simp only [sum_add_distrib, ← mul_sum] at h1 h2
  have hd' : 0 ≤ ∑ j ∈ range N, d j := sum_nonneg fun j _ => hd j
  have ht' : 0 ≤ ∑ j ∈ range N, t j := sum_nonneg fun j _ => ht j
  linarith only [h1, h2, early_sum N hd, late_sum N hd, terminal_sum N ht, hd', ht']

/-- Factor s_k/s_h times the decay factor from (14).
For h ≤ k it is 2^{h-k}, for h > k it is q^{h-k}. -/
def pathKernel (h k : ℕ) : ℝ := K (1/2) 0 h k + K q 1 k h

theorem pathKernel_nn (h k : ℕ) : 0 ≤ pathKernel h k :=
  add_nonneg (K_nonneg (by norm_num) _ _ _) (K_nonneg q_nonneg _ _ _)

theorem pathKernel_sum (N k : ℕ) : ∑ h ∈ range N, pathKernel h k ≤ 5 := by
  unfold pathKernel
  rw [sum_add_distrib]
  have h1 : ∑ h ∈ range N, K (1/2) 0 h k ≤ 2 :=
    (K_col (r := 1/2) (by norm_num) (by norm_num) 0 N k).trans (by norm_num)
  have h2 := (K_row q_nonneg q_lt 1 N k).trans q1_bound
  linarith only [h1, h2]

def pairBound (N : ℕ) (d t : ℕ → ℝ) (i h : ℕ) : ℝ :=
  K (1/2) 1 i h * (4 * d h) + ∑ k ∈ range N, pathKernel h k * error N d t i k

theorem pairBound_nn (N : ℕ) {d t : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, 0 ≤ t j) (i h : ℕ) :
    0 ≤ pairBound N d t i h :=
  add_nonneg
    (mul_nonneg (K_nonneg (by norm_num) _ _ _) (mul_nonneg (by norm_num) (hd h)))
    (sum_nonneg fun k _ => mul_nonneg (pathKernel_nn h k) (error_nn N hd ht i k))

theorem pairBound_sum (N : ℕ) {d t : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (ht : ∀ j, 0 ≤ t j) :
    ∑ i ∈ range N, ∑ h ∈ range N, pairBound N d t i h ≤
      304 * ∑ j ∈ range N, d j + 50 * ∑ l ∈ range N, t l := by
  have h1 := sum_by_col (N := N) (B := 1) (K (1/2) 1)
    (fun h => 4 * d h)
    (fun h => (K_col (r := 1/2) (by norm_num) (by norm_num) 1 N h).trans (by norm_num))
    (fun h => mul_nonneg (by norm_num) (hd h))
  rw [← mul_sum] at h1
  have h2 : ∑ i ∈ range N, ∑ h ∈ range N, ∑ k ∈ range N,
      pathKernel h k * error N d t i k ≤ 5 * ∑ i ∈ range N, ∑ k ∈ range N, error N d t i k := by
    rw [mul_sum]
    exact sum_le_sum fun i _ =>
      sum_by_col pathKernel (error N d t i) (pathKernel_sum N) (error_nn N hd ht i)
  simp only [pairBound, sum_add_distrib]
  linarith only [h1, h2, error_sum N hd ht]

end Mixed

/-- The finite, normalized form of the pointwise mixed estimates preceding
(15). The diagonal is E |Y_h/s_h|², the off-diagonal is twice the expected
inner product, and t l = E[1_{ℓ=l} Λ/u_l]. -/
structure MixedData (D S Y : ℝ) where
  N : ℕ
  d : ℕ → ℝ
  t : ℕ → ℝ
  diag : ℕ → ℝ
  off : ℕ → ℕ → ℝ
  d_nonneg : ∀ j, 0 ≤ d j
  t_nonneg : ∀ j, 0 ≤ t j
  d_sum : ∑ j ∈ range N, d j = D
  t_sum : ∑ j ∈ range N, t j = S
  diag_le : ∀ h < N, diag h ≤ 4 * d h
  off_le : ∀ i h, i < h → h < N → off i h ≤ Mixed.pairBound N d t i h
  energy : Y = (∑ h ∈ range N, diag h) +
    ∑ i ∈ range N, ∑ h ∈ range N, if i < h then off i h else 0

/-- Equation (16) with the absolute constants from the audit. -/
theorem MixedData.bound {D S Y : ℝ} (x : MixedData D S Y) : Y ≤ 308 * D + 50 * S := by
  have h1 : ∑ h ∈ range x.N, x.diag h ≤ 4 * D := by
    conv_rhs => rw [← x.d_sum, mul_sum]
    exact sum_le_sum fun h hh => x.diag_le h (mem_range.mp hh)
  have h2 : (∑ i ∈ range x.N, ∑ h ∈ range x.N, if i < h then x.off i h else 0) ≤
      304 * D + 50 * S := by
    conv_rhs =>
      lhs
      rw [← x.d_sum]
    conv_rhs =>
      rhs
      rw [← x.t_sum]
    refine le_trans ?_ (Mixed.pairBound_sum x.N x.d_nonneg x.t_nonneg)
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro h hh
    split
    · exact x.off_le i h ‹_› (mem_range.mp hh)
    · exact Mixed.pairBound_nn x.N x.d_nonneg x.t_nonneg i h
  rw [x.energy]
  linarith only [h1, h2]

end Betti
