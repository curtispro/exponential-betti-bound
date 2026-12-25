import Betti.CoverLeaf
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# A lattice code with a geometric reference law

Instead of a Gaussian integral comparison, use the two-sided geometric law
on the integers with ratio L/(L+1). The exact normalizer is 2L+1. Its
logarithmic first-moment cost fits inside the required quadratic bound.
-/
noncomputable section
namespace Betti.Lattice
open Finset Real
open scoped Classical

private lemma posL : 0 < L := by unfold L; norm_num

def ratio : ℝ := L/(L+1)
def prob (m : ℤ) : ℝ := ratio^m.natAbs / (2*L+1)

theorem ratio_pos : 0 < ratio := by unfold ratio; have := posL; positivity
theorem ratio_lt : ratio < 1 := by
  have := posL
  rw [ratio,div_lt_one (by positivity)]
  linarith

theorem prob_pos (m : ℤ) : 0 < prob m := by
  exact div_pos (pow_pos ratio_pos _) (add_pos (mul_pos (by norm_num) posL) zero_lt_one)

theorem marginal (A : Finset ℤ) : ∑ m ∈ A, prob m ≤ 1 := by
  let f := fun m : ℤ => ratio^m.natAbs
  have h := summable_geometric_of_lt_one ratio_pos.le ratio_lt
  have hn : Summable (fun k : ℕ => f k) := by simpa [f] using h
  have hm : Summable (fun k : ℕ => f (-↑k)) := by simpa [f] using h
  have ht : ∑' m, f m = 2*L+1 := by
    rw [Summable.tsum_of_nat_of_neg hn hm]
    have hr : (1-ratio)⁻¹ = L+1 := by
      have := posL
      rw [ratio,← one_div]
      field_simp
      ring
    simp [f,tsum_geometric_of_lt_one ratio_pos.le ratio_lt,hr]
    ring
  have hs : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hn,hm⟩
  have := posL
  unfold prob
  rw [← sum_div,div_le_one (by positivity)]
  exact (hs.sum_le_tsum A (fun _ _ => pow_nonneg ratio_pos.le _)).trans_eq ht

theorem log_prob (x : ℝ) :
    -log (prob ⌊L*x⌋) ≤ log (3*L) + 2*x^2 := by
  have hp := posL
  have hbound : -log ratio ≤ 1/L := by
    rw [← Real.log_inv,ratio,inv_div]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_div,div_self hp.ne']
    linarith
  have hslack : log (2*L+1) - log (3*L) ≤ -(1/8) - 1/L := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    unfold L
    norm_num
  have habs : (⌊L*x⌋.natAbs : ℝ) ≤ L * |x| + 1 := by
    rw [Int.cast_natAbs, Int.cast_abs, abs_le]
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (le_refl |x|)).1 hp.le
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self x) hp.le
    constructor <;> linarith only [h1,h2,Int.floor_le (L*x),Int.lt_floor_add_one (L*x)]
  have hnorm : (⌊L*x⌋.natAbs : ℝ) * (-log ratio) ≤ 2*x^2 + 1/8 + 1/L := by
    refine (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right habs (by positivity : 0 ≤ 1/L)).trans ?_
    rw [add_mul, one_mul, mul_one_div, mul_div_cancel_left₀ _ hp.ne']
    have hh := sq_nonneg (4*|x|-1)
    nlinarith only [hh,sq_abs x]
  rw [prob,Real.log_div (pow_pos ratio_pos _).ne' (by positivity),Real.log_pow]
  linarith only [hnorm,hslack]

variable {ι κ : Type*} [Fintype κ]

def wordProb (m : κ → ℤ) : ℝ := ∏ k, prob (m k)

theorem word_pos (m : κ → ℤ) : 0 < wordProb m :=
  prod_pos fun _ _ => prob_pos _

theorem finite_mass (A : Finset (κ → ℤ)) : ∑ m ∈ A, wordProb m ≤ 1 := by
  let t := fun k => A.image (fun m => m k)
  have hsub : A ⊆ Fintype.piFinset t := by
    intro m hm
    exact Fintype.mem_piFinset.mpr (fun k => mem_image.mpr ⟨m,hm,rfl⟩)
  refine (sum_le_sum_of_subset_of_nonneg (f := wordProb) hsub
    (fun m _ _ => (word_pos m).le)).trans ?_
  unfold wordProb
  rw [← prod_univ_sum t (fun _ : κ => prob)]
  exact prod_le_one (fun _ _ => sum_nonneg fun _ _ => (prob_pos _).le) (fun _ _ => marginal _)

def encode (v : κ → ℝ) (k : κ) : ℤ := ⌊L * v k⌋

theorem length_bound (v : κ → ℝ) :
    -log (wordProb (encode v)) ≤ Fintype.card κ * log (3*L) + 2 * ∑ k, v k ^ 2 := by
  unfold wordProb
  rw [Real.log_prod _ _ (fun _ _ => (prob_pos _).ne'),← sum_neg_distrib]
  have h := sum_le_sum (s := univ) (fun k _ => log_prob (v k))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  exact h

/-- The log-sum estimate, including empty cells. -/
theorem gibbs {Y : Type*} (A : Finset ι) (f : ι → Y) (P : Y → ℝ)
    (hp : ∀ y, 0 < P y) (hm : ∑ y ∈ A.image f, P y ≤ 1) :
    splitEntropy A f ≤ ∑ i ∈ A, -log (P (f i)) := by
  let t := fun y => ((A.filter (fun i => f i = y)).card : ℝ)
  have hsum : ∑ i ∈ A, (P (f i) / t (f i)) ≤ 1 := by
    have hmaps : ∀ i ∈ A, f i ∈ A.image f := fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine le_trans (sum_le_sum ?_) hm
    intro y hy
    obtain ⟨a,ha,he⟩ := mem_image.mp hy
    have hy' : 0 < t y := Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩⟩)
    rw [sum_congr rfl (g := fun _ => P y / t y)
      (fun i hi => by rw [(mem_filter.mp hi).2]), sum_const, nsmul_eq_mul]
    change t y * (P y / t y) ≤ P y
    rw [mul_div_cancel₀ _ hy'.ne']
  have hterm : ∀ i ∈ A, log A.card - log (t (f i)) ≤
      -log (P (f i)) + ((A.card : ℝ) * (P (f i) / t (f i)) - 1) := by
    intro i hi
    have ht : 0 < t (f i) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
    have hA : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
    have hpi := hp (f i)
    have he := Real.log_le_sub_one_of_pos (show 0 < (A.card : ℝ) * (P (f i) / t (f i)) by positivity)
    rw [log_mul hA.ne' (by positivity),log_div hpi.ne' ht.ne'] at he
    linarith
  refine le_trans (sum_le_sum hterm) ?_
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg A.card)]

theorem encoding_bound (A : Finset ι) (V : ι → κ → ℝ) :
    splitEntropy A (fun i => encode (V i)) ≤
      ∑ i ∈ A, (Fintype.card κ * log (3*L) + 2 * ∑ k, V i k ^ 2) :=
  (gibbs A _ wordProb word_pos (finite_mass _)).trans (sum_le_sum fun i _ => length_bound (V i))

theorem coord_close {x y : ℝ} (he : ⌊L*x⌋ = ⌊L*y⌋) :
    |x-y| ≤ 1 / L := by
  have h₁ := Int.lt_floor_add_one (L*x)
  have h₂ := Int.lt_floor_add_one (L*y)
  rw [he] at h₁
  rw [← he] at h₂
  rw [abs_sub_le_iff,le_div_iff₀ posL,le_div_iff₀ posL]
  constructor <;> linarith only [h₁,h₂, Int.floor_le (L*x), Int.floor_le (L*y)]

def name [Nonempty ι] {Y : Type*} (f : ι → Y) (i : ι) : ι :=
  Function.invFun f (f i)

theorem name_eq [Nonempty ι] {Y : Type*} {f : ι → Y} {i j : ι} :
    name f i = name f j ↔ f i = f j := by
  constructor
  · intro he
    have hm (a : ι) : f (name f a) = f a := Function.invFun_eq ⟨a,rfl⟩
    exact (hm i).symm.trans ((congrArg f he).trans (hm j))
  · exact congrArg (Function.invFun f)

theorem name_entropy [Nonempty ι] {Y : Type*} (A : Finset ι) (f : ι → Y) :
    splitEntropy A (name f) = splitEntropy A f := by simp [splitEntropy,name_eq]

end Betti.Lattice
