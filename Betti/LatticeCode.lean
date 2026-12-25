import Betti.Lattice
import Betti.Branch
import Betti.MixedGeometry

/-! # Joint position-radius code for stopping children -/
noncomputable section
namespace Betti.Tree
open Finset Real Mixed
open scoped Classical
variable {n : ℕ} {M : Type*} [MetricSpace M] (T : Tree n M)

private theorem Lpos : 0 < L := by unfold L; norm_num

/-- The extra coordinate holds the radius. All coordinates are in units
of the next level's scale. -/
def coordinates (C : ∀ x : M, ComparisonAt x n) (h : ℕ) (Q : Label n → Label n)
    (i : Label n) : Option (Fin n) → ℝ
  | none => T.r i / T.s (h+1)
  | some k => (C (T.X (Q i))).vec (T.X i) k / T.s (h+1)

def word (C : ∀ x : M, ComparisonAt x n) (h : ℕ) (Q : Label n → Label n)
    (i : Label n) := Lattice.encode (T.coordinates C h Q i)

variable (C : ∀ x : M, ComparisonAt x n) (h : ℕ) (Q : Label n → Label n)

theorem word_leaf (hQ : ∀ i j, j ∈ T.Z T.N i → Q i = Q j) (i j : Label n)
    (hj : j ∈ T.Z T.N i) : T.word C h Q i = T.word C h Q j := by
  have he := hQ i j hj
  rw [T.repeated i _ (T.horizon i).le] at hj
  obtain ⟨_,hx,hr⟩ := T.leaf i j hj
  unfold word
  apply congrArg Lattice.encode
  funext k
  cases k
  · exact congrArg (fun x : ℝ => x / T.s (h+1)) hr
  · simp only [coordinates,hx]
    rw [he]

theorem mesh_close {s x y : ℝ} (hs : 0 < s) (he : ⌊L*(x/s)⌋ = ⌊L*(y/s)⌋) :
    |x-y| ≤ s / L := by
  have h' := Lattice.coord_close he
  rw [← sub_div, abs_div, abs_of_pos hs,div_le_iff₀ hs,one_div,inv_mul_eq_div] at h'
  exact h'

theorem word_close (hn : 1 ≤ n) (i j : Label n) (he : Q i = Q j)
    (hw : T.word C h Q i = T.word C h Q j) :
    dist (T.X i) (T.X j) ≤ √(n:ℝ) * T.s (h+1) / L ∧
    |T.r i - T.r j| ≤ √(n:ℝ) * T.s (h+1) / L := by
  have ht := T.s_pos (h+1)
  have hu := Lpos
  constructor
  · refine ((C (T.X (Q i))).hinge (T.X i) (T.X j)).trans ?_
    let v := (C (T.X (Q i))).vec
    have hbound : ∀ k : Fin n, ‖(v (T.X i) - v (T.X j)) k‖ ^ 2 ≤ (T.s (h+1)/L)^2 := by
      intro k
      have heq := congrFun hw (some k)
      simp only [word,Lattice.encode,coordinates] at heq
      rw [← he] at heq
      rw [PiLp.sub_apply,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (mesh_close ht heq) 2
    apply le_of_sq_le_sq _ (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht.le) hu.le)
    rw [PiLp.norm_sq_eq_of_L2, div_pow,mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hs := sum_le_sum (s := univ) (fun k _ => hbound k)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, div_pow,← mul_div_assoc] at hs
    exact hs
  · have heq := congrFun hw none
    simp only [word,Lattice.encode,coordinates] at heq
    refine (mesh_close ht heq).trans (div_le_div_of_nonneg_right ?_ hu.le)
    apply le_mul_of_one_le_left ht.le
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hn)

theorem coordinates_norm (i : Label n) (hi : T.stop i = h+1) :
    ∑ k, T.coordinates C h Q i k ^ 2 =
      T.R i^2 + 4 * (dist (T.X i) (T.X (Q i)) / T.s h)^2 := by
  rw [Fintype.sum_option]
  simp only [coordinates]
  rw [R, hi]
  congr 1
  let v := (C (T.X (Q i))).vec (T.X i)
  have hnorm : (∑ k : Fin n, v k ^ 2) = dist (T.X i) (T.X (Q i)) ^ 2 := by
    have he := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) v
    simp only [Real.norm_eq_abs,sq_abs] at he
    rw [← he]
    exact congrArg (fun x : ℝ => x^2) ((C (T.X (Q i))).radial _)
  simp_rw [div_pow,← sum_div]
  rw [hnorm,T.scale_step]
  ring

theorem stopRad_sum (a : Label n) :
    T.stopRad h a = (∑ i ∈ (T.Z h a).filter (fun i => T.stop i = h+1), T.R i ^ 2) /
      (T.Z h a).card := by
  unfold stopRad avg Cells.T
  simp only [ite_mul,zero_mul,← sum_filter]
  have he : univ.filter (fun i => i ∈ T.Z h a) = T.Z h a := by ext; simp
  rw [he]
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [← mul_sum,one_div,inv_mul_eq_div]
  congr 2
  ext i
  simp [eq_comm]

theorem stopFreq_card (a : Label n) :
    T.stopFreq h a = (((T.Z h a).filter (fun i => T.stop i = h+1)).card:ℝ) /
      (T.Z h a).card := by
  unfold stopFreq Marked.freq
  congr 2
  apply congrArg Finset.card
  ext i
  simp

theorem lattice_entropy (a : Label n) :
    let A := T.Z h a
    let S := A.filter (fun i => T.stop i = h+1)
    splitEntropy S (T.word C h Q) / A.card ≤
      T.stopFreq h a * (((n:ℝ)+1)*log (3*L)+2*(n+1:ℝ)/L^2) +
      8 * ((∑ i ∈ S, (dist (T.X i) (T.X (Q i)) / T.s h)^2) / A.card) +
      2 * T.stopRad h a := by
  intro A S
  have he : splitEntropy S (T.word C h Q) ≤
      ∑ i ∈ S, (((n:ℝ)+1)*log (3*L)+2*(n+1:ℝ)/L^2 +
        8 * (dist (T.X i) (T.X (Q i)) / T.s h)^2 + 2 * T.R i^2) := by
    refine (Lattice.encoding_bound S (T.coordinates C h Q)).trans ?_
    apply sum_le_sum
    intro i hi
    rw [T.coordinates_norm C h Q i (mem_filter.mp hi).2,Fintype.card_option,Fintype.card_fin]
    push_cast
    have hnn : 0 ≤ 2*((n:ℝ)+1)/L^2 := div_nonneg (by positivity) (sq_nonneg _)
    linarith only [hnn]
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at he
  have hh := div_le_div_of_nonneg_right he (Nat.cast_nonneg A.card)
  rw [T.stopFreq_card h,T.stopRad_sum h]
  refine hh.trans_eq ?_
  dsimp only [S,A]
  ring

/-- The code is indexed by labels using a representative of each occupied
word. Its entropy is unconditional on Q within the stopping set, so it
also controls the conditional entropy used in the manuscript. -/
theorem latticeCode (hn : 1 ≤ n) (C : ∀ x : M, ComparisonAt x n) (h : ℕ)
    (a : Label n) (Q : Label n → Label n)
    (hQ : ∀ i j, j ∈ T.Z T.N i → Q i = Q j) :
    let A := T.Z h a
    let S := A.filter (fun i => T.stop i = h+1)
    let t := √(n:ℝ) * T.s (h+1) / L
    ∃ B : Label n → Label n,
      (∀ i j, j ∈ T.Z T.N i → B i = B j) ∧
      (∀ i ∈ S, ∀ j ∈ S, Q i = Q j → B i = B j →
        dist (T.X i) (T.X j) ≤ t ∧ |T.r i - T.r j| ≤ t) ∧
      splitEntropy S B / A.card ≤
        T.stopFreq h a * (((n:ℝ)+1)*log (3*L)+2*(n+1:ℝ)/L^2) +
        8 * ((∑ i ∈ S, (dist (T.X i) (T.X (Q i)) / T.s h)^2) / A.card) +
        2 * T.stopRad h a := by
  intro A S t
  letI : Nonempty (Label n) := ⟨a⟩
  refine ⟨Lattice.name (T.word C h Q),fun i j hj => Lattice.name_eq.mpr
    (T.word_leaf C h Q hQ i j hj),fun i _ j _ he hw =>
    T.word_close C h Q hn i j he (Lattice.name_eq.mp hw),?_⟩
  rw [Lattice.name_entropy]
  exact T.lattice_entropy C h Q a

theorem lattice_price {s r : ℝ} (hs : 0 < s) (n : ℕ) :
    let t := √(n:ℝ) * s / L
    L * (4*r*t + 4*t^2) / s^2 ≤ (r/s)^2 + 8*(n:ℝ) := by
  intro t
  have hl := Lpos
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have he : L * (4*r*t + 4*t^2) / s^2 = 4*√(n:ℝ)*(r/s) + 4*n/L := by
    unfold t
    field_simp
    linarith only [congrArg (fun x : ℝ => x * s) hsq]
  have hb : 4 * (n:ℝ) / L ≤ 4*n :=
    div_le_self (by positivity) (by unfold L; norm_num)
  rw [he]
  linarith only [sq_nonneg (r/s-2*√(n:ℝ)),hsq,hb]

end Betti.Tree
