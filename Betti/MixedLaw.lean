import Betti.MixedPath

/-! # Marginals and cancellation on nested finite partitions -/
open Finset
noncomputable section
namespace Betti.Mixed

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

def uniform (_a : ι) : ℝ := 1 / Fintype.card ι

omit [DecidableEq ι] in
theorem uniform_nn (a : ι) : 0 ≤ uniform a :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- Cells at each level, specified by the cell containing every label. -/
structure Cells (ι : Type*) [DecidableEq ι] where
  Z : ℕ → ι → Finset ι
  mem : ∀ k a, a ∈ Z k a
  same : ∀ k a b, b ∈ Z k a → Z k b = Z k a
  nested : ∀ i j, i ≤ j → ∀ a, Z j a ⊆ Z i a

namespace Cells
variable (c : Cells ι)

def T (k : ℕ) (a b : ι) : ℝ :=
  if b ∈ c.Z k a then 1 / (c.Z k a).card else 0

omit [Fintype ι] in
theorem T_nn (k : ℕ) (a b : ι) : 0 ≤ c.T k a b := by
  unfold T
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

omit [Fintype ι] in
theorem T_comm (k : ℕ) (a b : ι) : c.T k a b = c.T k b a := by
  by_cases h : b ∈ c.Z k a
  · have he := c.same k a b h
    simp only [T, he, if_pos h, if_pos (c.mem k a)]
  · have h' : a ∉ c.Z k b := fun g => h ((c.same k b a g).symm ▸ c.mem k b)
    simp only [T, if_neg h, if_neg h']

omit [Fintype ι] in
theorem T_same {i j : ℕ} (hi : i ≤ j) {a b : ι} (h : b ∈ c.Z j a) :
    c.T i b = c.T i a := by
  funext t
  unfold T
  rw [c.same i a b (c.nested i j hi a h)]

theorem T_sum (k : ℕ) (a : ι) : ∑ b, c.T k a b = 1 := by
  have hp : 0 < (c.Z k a).card := card_pos.mpr ⟨a, c.mem k a⟩
  have hp' : (0 : ℝ) < (c.Z k a).card := Nat.cast_pos.mpr hp
  unfold T
  rw [← sum_filter]
  have hs : univ.filter (fun b => b ∈ c.Z k a) = c.Z k a := by ext; simp
  rw [hs, sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hp'.ne']

theorem T_const (k : ℕ) (a : ι) (v : ℝ) :
    avg (c.T k a) (fun _ => v) = v := by
  rw [avg, ← sum_mul, T_sum, one_mul]

theorem T_congr (k : ℕ) (a : ι) {v w : ι → ℝ}
    (h : ∀ b ∈ c.Z k a, v b = w b) :
    avg (c.T k a) v = avg (c.T k a) w := by
  apply sum_congr rfl
  intro b _
  by_cases hb : b ∈ c.Z k a
  · rw [h b hb]
  · simp [T, hb]

theorem T_le (k : ℕ) (a : ι) {v w : ι → ℝ}
    (h : ∀ b ∈ c.Z k a, v b ≤ w b) :
    avg (c.T k a) v ≤ avg (c.T k a) w := by
  apply sum_le_sum
  intro b _
  by_cases hb : b ∈ c.Z k a
  · exact mul_le_mul_of_nonneg_left (h b hb) (c.T_nn k a b)
  · simp [T, hb]

/-- A fresh uniform sample from the current cell is again uniform. -/
theorem stationary (k : ℕ) (v : ι → ℝ) :
    avg uniform (fun a => avg (c.T k a) v) = avg uniform v := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  calc
    _ = ∑ a, c.T k b a * (uniform b * v b) := by
      apply sum_congr rfl
      intro a _
      rw [T_comm c k a b, uniform, uniform, mul_left_comm]
    _ = _ := by rw [← sum_mul, T_sum, one_mul]

end Cells

theorem avg_comm {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (f : α → β → ℝ) :
    avg p (fun a => avg q (f a)) = avg q (fun b => avg p (fun a => f a b)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Finite joint realization. Only the conditional law of each individual
J_i given P is specified. No product or independence assumption is made. -/
structure Coupling (Ω ι : Type*) [Fintype Ω] [Fintype ι] [DecidableEq ι] where
  cells : Cells ι
  μ : Ω → ℝ
  nn : ∀ ω, 0 ≤ μ ω
  P : Ω → ι
  J : ℕ → Ω → ι
  mem : ∀ k ω, J k ω ∈ cells.Z k (P ω)
  cond : ∀ k (φ : ι → ι → ℝ),
    avg μ (fun ω => φ (P ω) (J k ω)) =
      avg uniform (fun a => avg (cells.T k a) (φ a))

namespace Coupling
variable (c : Coupling Ω ι)

theorem origin (v : ι → ℝ) :
    avg c.μ (fun ω => v (c.P ω)) = avg uniform v := by
  simpa only [Cells.T_const] using c.cond 0 (fun a _ => v a)

theorem marginal (k : ℕ) (v : ι → ℝ) :
    avg c.μ (fun ω => v (c.J k ω)) = avg uniform v :=
  (c.cond k (fun _ b => v b)).trans (c.cells.stationary k v)

theorem fresh (h k : ℕ) (v : ι → ℝ) :
    avg c.μ (fun ω => avg (c.cells.T k (c.J h ω)) v) = avg uniform v :=
  (c.marginal h _).trans (c.cells.stationary k v)

/-- Equation (14b) for any function of two labels, including squared
distance. No conditioning on the value of J_h is used. -/
theorem cancellation {i j h : ℕ} (hij : i ≤ j) (hjh : j ≤ h) (φ : ι → ι → ℝ) :
    avg c.μ (fun ω => avg (c.cells.T j (c.J h ω)) (fun a => φ a (c.J i ω))) =
    avg c.μ (fun ω => φ (c.P ω) (c.J i ω)) := by
  have he : ∀ ω, c.cells.T j (c.J h ω) = c.cells.T j (c.P ω) :=
    fun ω => c.cells.T_same hjh (c.mem h ω)
  simp only [he]
  rw [c.cond i (fun a b => avg (c.cells.T j a) (fun t => φ t b)), c.cond i φ]
  refine Eq.trans ?_ (c.cells.stationary j (fun a => avg (c.cells.T i a) (φ a)))
  congr 1
  funext a
  rw [avg_comm (c.cells.T i a) (c.cells.T j a) (fun b t => φ t b)]
  apply c.cells.T_congr
  intro t ht
  rw [c.cells.T_same hij ht]

/-- The strict event k < ℓ is constant on (k+1)-cells. -/
theorem terminal_cutoff (h k : ℕ) (stop : ι → ℕ) (v : ι → ℝ)
    (hs : ∀ a b, b ∈ c.cells.Z (k+1) a → (k < stop a ↔ k < stop b)) :
    avg c.μ (fun ω => if k < stop (c.J h ω) then
      avg (c.cells.T (k+1) (c.J h ω)) v else 0) =
      avg uniform (fun a => if k < stop a then v a else 0) := by
  refine Eq.trans ?_ (c.fresh h (k+1) (fun a => if k < stop a then v a else 0))
  congr 1
  funext ω
  by_cases hω : k < stop (c.J h ω)
  · rw [if_pos hω]
    apply c.cells.T_congr
    intro b hb
    rw [if_pos ((hs _ _ hb).mp hω)]
  · rw [if_neg hω]
    conv_lhs => rw [← c.cells.T_const (k+1) (c.J h ω) 0]
    apply c.cells.T_congr
    intro b hb
    rw [if_neg (mt (hs _ _ hb).mpr hω)]

end Coupling
end Betti.Mixed
