import Betti.Dual

/-! Separate all possible joint choices on the finite tree at once. This
eliminates the Gaussian transport/minimizing-offset existence step. -/
noncomputable section
namespace Betti.Tree
open Finset Mixed
open scoped Classical RealInnerProductSpace
variable {M : Type*} [MetricSpace M] {n : ℕ} (T : Tree n M)

abbrev Slot := Fin T.N × Label n × Label n
abbrev Picker := (a : Label n) × ((j : Fin T.N) → ↥(T.Z j a))

theorem depth_pos : 0 < T.N :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (T.horizon ⟨0,label_pos n⟩)

def clamp (h : ℕ) : Fin T.N :=
  ⟨min h (T.N-1), by have := T.depth_pos; omega⟩

theorem clamp_eq {h : ℕ} (hh : h < T.N) : (T.clamp h).val = h :=
  min_eq_left (by omega)

theorem clamp_cell (h : ℕ) (a : Label n) : T.Z (T.clamp h) a = T.Z h a := by
  by_cases hh : h < T.N
  · rw [T.clamp_eq hh]
  · have hs := T.horizon a
    rw [T.repeated a h (by omega), T.repeated a (T.clamp h) (by unfold clamp; dsimp; omega)]

def matrix (ω : T.Picker) (i : T.Slot) : ℝ :=
  if ω.1 = i.2.1 ∧ (ω.2 i.1).val = i.2.2 then 1 else 0

def desired (i : T.Slot) : ℝ := uniform i.2.1 * T.toCells.T i.1 i.2.1 i.2.2

theorem marginal_test (w : T.Picker → ℝ)
    (h : ∀ i, avg w (fun ω => T.matrix ω i) = T.desired i)
    (k : ℕ) (φ : Label n → Label n → ℝ) :
    avg w (fun ω => φ ω.1 (ω.2 (T.clamp k))) =
      avg uniform (fun a => avg (T.toCells.T k a) (φ a)) := by
  have hx (ω : T.Picker) :
      φ ω.1 (ω.2 (T.clamp k)) =
      ∑ a, ∑ b, T.matrix ω (T.clamp k, a, b) * φ a b := by
    simp [matrix,ite_mul,ite_and]
  simp_rw [hx]
  unfold avg at *
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_mul,h,desired]
  unfold Cells.T
  rw [clamp_cell]

def picks (w : T.Picker → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (h : ∀ i, avg w (fun ω => T.matrix ω i) = T.desired i) :
    Coupling T.Picker (Label n) where
  cells := T.toCells
  μ := w
  nn := hw
  P ω := ω.1
  J k ω := ω.2 (T.clamp k)
  mem k ω := by rw [← T.clamp_cell k ω.1]; exact (ω.2 _).property
  cond := T.marginal_test w h

def cloud (C : ∀ x : M, ComparisonAt x n) (j : ℕ) (a b : Label n) : Tangent n :=
  (T.s j)⁻¹ • (C (T.X a)).vec (T.X b)

def reward (C : ∀ x : M, ComparisonAt x n) (ω : T.Picker) : ℝ :=
  ‖∑ j : Fin T.N, T.cloud C j ω.1 (ω.2 j)‖ ^ 2

theorem law_upper (C : ∀ x : M, ComparisonAt x n) (hv : T.Variation)
    (w : T.Picker → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (h : ∀ i, avg w (fun ω => T.matrix ω i) = T.desired i) :
    avg w (T.reward C) ≤ 308 * T.spread + 50 * T.terminal := by
  let c := T.picks w hw h
  have he (ω : T.Picker) : T.reward C ω =
      ‖∑ j ∈ range T.N, T.vec C c j ω‖ ^ 2 := by
    rw [reward, ← Fin.sum_univ_eq_sum_range]
    congr 2
    apply sum_congr rfl
    intro i _
    have hi : T.clamp i.val = i := Fin.ext (T.clamp_eq i.isLt)
    simp only [vec,c,picks,cloud]
    rw [hi]
  rw [show T.reward C = _ from funext he]
  exact (T.mixedData C c rfl hv).bound

def weights (f : (T.Slot → ℝ) →ₗ[ℝ] ℝ) (j : Fin T.N) (a b : Label n) : ℝ :=
  f (Pi.single (j,a,b) (1:ℝ))

theorem rep (f : (T.Slot → ℝ) →ₗ[ℝ] ℝ) (x : T.Slot → ℝ) :
    f x = ∑ j : Fin T.N, ∑ a, ∑ b, x (j,a,b) * T.weights f j a b := by
  have he : x = ∑ i : T.Slot, x i • (Pi.single i (1:ℝ) : T.Slot → ℝ) := by
    ext i
    simp [sum_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [he,map_sum]
  simp only [map_smul,smul_eq_mul,Fintype.sum_prod_type,weights]

theorem rep_point (f : (T.Slot → ℝ) →ₗ[ℝ] ℝ) (ω : T.Picker) :
    f (T.matrix ω) = ∑ j : Fin T.N, T.weights f j ω.1 (ω.2 j) := by
  rw [T.rep]
  simp [matrix,ite_mul,ite_and]

theorem rep_mean (f : (T.Slot → ℝ) →ₗ[ℝ] ℝ) :
    f T.desired =
      avg uniform (fun a => ∑ j : Fin T.N, avg (T.toCells.T j a) (T.weights f j a)) := by
  rw [T.rep,avg_sum uniform univ (fun (j : Fin T.N) a => avg (T.toCells.T j a) (T.weights f j a))]
  simp only [avg,desired,mul_sum,mul_assoc]

theorem weights_le (f : (T.Slot → ℝ) →ₗ[ℝ] ℝ) {u : ℝ}
    (h : ∀ ω, f (T.matrix ω) ≤ u) : f T.desired ≤ u := by
  rw [rep_mean, ← uconst n u]
  apply avg_le uniform uniform_nn
  intro a
  choose b hb hm using fun j : Fin T.N =>
    exists_max_image (T.Z j a) (T.weights f j a) ⟨a,T.mem _ _⟩
  let ω : T.Picker := ⟨a, fun j => ⟨b j,hb j⟩⟩
  apply le_trans _ (h ω)
  rw [T.rep_point]
  apply sum_le_sum
  intro j _
  exact (T.toCells.T_le j a (w := fun _ => T.weights f j a (b j)) (hm j)).trans_eq
    (T.toCells.T_const _ _ _)

def cap := 308 * T.spread + 50 * T.terminal + 1

theorem potential (C : ∀ x : M, ComparisonAt x n) (hv : T.Variation) :
    ∃ (P : Fin T.N → Label n → Label n → ℝ) (u : ℝ),
      (∀ ω : T.Picker, (∑ j, P j ω.1 (ω.2 j)) + T.reward C ω ≤ u) ∧
      u < avg uniform (fun a => ∑ j : Fin T.N, avg (T.toCells.T j a) (P j a)) + T.cap := by
  obtain ⟨f,c,u,hc,ha,hb⟩ := separate T.matrix T.desired (T.reward C) T.cap
    (fun w hw _ h => (T.law_upper C hv w hw h).trans_lt (lt_add_one _))
  have hc' : 0 < c := by
    rcases hc.eq_or_lt with h|h
    · subst c
      simp only [zero_mul, add_zero] at ha hb
      exact (hb.not_ge (T.weights_le f ha)).elim
    · exact h
  refine ⟨fun j a b => T.weights f j a b / c, u/c, ?_, ?_⟩
  · intro ω
    rw [← sum_div, ← T.rep_point f ω]
    field_simp
    linarith only [ha ω]
  · simp only [avg,← mul_div_assoc,← sum_div]
    rw [T.rep_mean] at hb
    unfold avg at hb
    field_simp
    linarith only [hb]

end Betti.Tree
