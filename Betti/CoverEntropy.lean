import Betti.CoverOptimal
import Betti.Branch

/-! # Entropy costs of a refinement -/
noncomputable section
namespace Betti.Tree.Recode
open Real Finset Mixed
variable {ι : Type*} [DecidableEq ι]

def fiber (A : Finset ι) (Q : ι → ι) (i : ι) := A.filter fun j => Q j = Q i

theorem codeSum (A : Finset ι) (Q : ι → ι) :
    splitEntropy A Q = ∑ i ∈ A, (log A.card - log (fiber A Q i).card) := by
  unfold splitEntropy fiber
  congr!

private theorem restricted {A C : Finset ι} (hs : C ⊆ A) (Q : ι → ι) :
    (∑ i ∈ C, (log C.card - log (fiber C Q i).card)) ≤
      ∑ i ∈ C, (log A.card - log (fiber A Q i).card) := by
  by_cases hn : C.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  have hc : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have ha : 0 < (A.card:ℝ) := hc.trans_le (Nat.cast_le.mpr (card_le_card hs))
  let f := fun (S : Finset ι) (y : ι) => ((S.filter fun i => Q i = y).card : ℝ)
  have hh : ∑ i ∈ C, (f A (Q i) / f C (Q i)) ≤ (A.card:ℝ) := by
    have hm : ∀ i ∈ C, Q i ∈ A.image Q := fun i hi => mem_image_of_mem Q (hs hi)
    rw [← sum_fiberwise_of_maps_to hm]
    have he : (A.card:ℝ) = ∑ y ∈ A.image Q, f A y := by
      have h := sum_fiberwise_of_maps_to (s := A) (t := A.image Q)
        (fun i hi => mem_image_of_mem Q hi) (fun _ => (1:ℝ))
      simpa [f] using h.symm
    rw [he]
    apply sum_le_sum
    intro y _
    rw [sum_congr rfl (g := fun _ => f A y / f C y)
      (fun i hi => by rw [(mem_filter.mp hi).2]), sum_const, nsmul_eq_mul]
    change f C y * (f A y / f C y) ≤ f A y
    by_cases hy : f C y = 0
    · rw [hy, zero_mul]
      exact Nat.cast_nonneg _
    · rw [mul_div_cancel₀ _ hy]
  have hf : ∀ (S : Finset ι) i, i ∈ S → 0 < f S (Q i) :=
    fun S i hi => Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩)
  have hterm : ∀ i ∈ C, (log C.card - log (fiber C Q i).card) ≤
      (log A.card - log (fiber A Q i).card) +
      ((C.card:ℝ) / A.card * (f A (Q i) / f C (Q i)) - 1) := by
    intro i hi
    have h1 := hf A i (hs hi)
    have h2 := hf C i hi
    have h := log_le_sub_one_of_pos
      (show 0 < (C.card:ℝ) / A.card * (f A (Q i) / f C (Q i)) by positivity)
    rw [log_mul (by positivity) (by positivity), log_div hc.ne' ha.ne',
      log_div h1.ne' h2.ne'] at h
    change log C.card - log (f C (Q i)) ≤ log A.card - log (f A (Q i)) + _
    linarith only [h]
  apply (sum_le_sum hterm).trans
  rw [sum_add_distrib]
  apply add_le_of_nonpos_right
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, sub_nonpos]
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ (C.card:ℝ)/A.card by positivity)).trans_eq
    (div_mul_cancel₀ _ ha.ne')

/-- Every new cell contains the fiber of Q in the corresponding old cell. -/
theorem refinement (A : Finset ι) (Q : ι → ι) (C D : ι → Finset ι)
    (hC : ∀ i ∈ A, A.filter (fun j => C j = C i) = C i)
    (hD : ∀ i ∈ A, fiber (C i) Q i ⊆ D i) :
    (∑ i ∈ A, (log (C i).card - log (D i).card)) ≤ splitEntropy A Q := by
  rw [codeSum]
  have hm : ∀ i ∈ A, C i ∈ A.image C := fun i hi => mem_image_of_mem C hi
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm
    (fun i => log A.card - log (fiber A Q i).card)]
  apply sum_le_sum
  rintro _ him
  obtain ⟨b, hb, rfl⟩ := mem_image.mp him
  rw [hC b hb]
  have hs : C b ⊆ A := by rw [← hC b hb]; exact filter_subset _ _
  apply le_trans _ (restricted hs Q)
  apply sum_le_sum
  intro i hi
  have he : C i = C b := (mem_filter.mp (show i ∈ A.filter (fun j => C j = C b)
    by rw [hC b hb]; exact hi)).2
  rw [he]
  apply sub_le_sub_left
  refine log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨i, ?_⟩)) ?_
  · exact mem_filter.mpr ⟨hi,rfl⟩
  exact Nat.cast_le.mpr (card_le_card (by rw [← he]; exact hD i (hs hi)))

private theorem binpart (x y : ℝ) (hy : 0 < y) :
    y * (x / y * log (x / y)⁻¹) = x * (log y - log x) := by
  by_cases h : x = 0
  · simp [h]
  rw [log_inv, log_div h hy.ne', ← mul_assoc, mul_div_cancel₀ _ hy.ne']
  ring

/-- Recording B on the stopping set and a single placeholder elsewhere. -/
theorem stop_code (A S : Finset ι) (B : ι → ι) (hs : S ⊆ A) (ha : 0 < A.card) :
    let C := fun i => if i ∈ S then fiber S B i else A \ S
    (∑ i ∈ A, (log A.card - log (C i).card)) =
      A.card * binEntropy (S.card / (A.card:ℝ)) + splitEntropy S B := by
  intro C
  have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr ha
  have hc : 1 - S.card / (A.card:ℝ) = ((A \ S).card:ℝ) / A.card := by
    have h : ((A \ S).card:ℝ) + S.card = A.card := by exact_mod_cast card_sdiff_add_card_eq_card hs
    field_simp
    linarith
  rw [← sum_sdiff hs, sum_congr rfl (g := fun _ => log A.card - log (A \ S).card)
    (fun i hi => by simp [C, (mem_sdiff.mp hi).2]), sum_const, nsmul_eq_mul]
  have he : ∑ i ∈ S, (log A.card - log (C i).card) =
      S.card * (log A.card - log S.card) + splitEntropy S B := by
    rw [codeSum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [C, if_pos hi]
    ring
  rw [he, binEntropy, hc, mul_add, binpart _ _ hp, binpart _ _ hp]
  ring

end Betti.Tree.Recode
