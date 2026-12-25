import Betti.CoverLeaf
import Betti.Marked

/-! Discrete part of the Gaussian coding lemma, using integer shells. -/
noncomputable section
namespace Betti.Quantize
open Real Finset
open scoped Classical
variable {ι E : Type*} [PseudoMetricSpace E]

theorem entropy_cost (A D : Finset ι) (Q : ι → ι) (w : ι → ℝ) (δ : ℝ)
    (ha : 0 < A.card) (hq : ∀ a ∈ A, Q a ∈ D)
    (hD : ∑ b ∈ D, exp (-w b) ≤ 1 + δ) :
    splitEntropy A Q ≤ (∑ i ∈ A, w (Q i)) + A.card * δ := by
  let t := fun b => ((A.filter (fun a => Q a = b)).card : ℝ)
  let p := fun i => exp (-w (Q i)) * (t (Q i))⁻¹
  have hp : (∑ i ∈ A, p i) ≤ 1 + δ := by
    rw [← sum_fiberwise_of_maps_to hq]
    refine le_trans (sum_le_sum ?_) hD
    intro b _
    have he : ∀ i ∈ A.filter (fun a => Q a = b), p i = exp (-w b) * (t b)⁻¹ := by
      intro i hi
      unfold p
      rw [(mem_filter.mp hi).2]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
    change t b * _ ≤ _
    rw [mul_left_comm]
    by_cases hb : t b = 0
    · simpa [hb] using (exp_pos (-w b)).le
    · rw [mul_inv_cancel₀ hb, mul_one]
  have hA : 0 < (A.card:ℝ) := Nat.cast_pos.mpr ha
  have he : ∀ i ∈ A, log A.card - log (t (Q i)) ≤
      w (Q i) + ((A.card:ℝ) * p i - 1) := by
    intro i hi
    have ht : 0 < t (Q i) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
    have hg := log_le_sub_one_of_pos (show 0 < (A.card:ℝ) * p i by unfold p; positivity)
    unfold p at *
    rw [log_mul hA.ne' (by positivity), log_mul (exp_pos _).ne' (by positivity),
      log_exp, log_inv] at hg
    linarith only [hg]
  apply le_trans (sum_le_sum he)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hp hA.le]

theorem finite_net (A : Finset ι) (y : ι → E) {k : ℝ} (hk : 0 ≤ k) :
    ∃ S : Finset ι, S ⊆ A ∧ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → k < dist (y i) (y j)^2) ∧
      ∀ i ∈ A, ∃ j ∈ S, dist (y i) (y j)^2 ≤ k := by
  let F := A.powerset.filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k < dist (y i) (y j)^2)
  have hF : ∅ ∈ F := by simp [F]
  obtain ⟨S, hS, hmax⟩ := exists_max_image F Finset.card ⟨_,hF⟩
  obtain ⟨hs,sep⟩ := mem_filter.mp hS
  refine ⟨S, mem_powerset.mp hs, sep, ?_⟩
  intro i hi
  by_contra! h
  have hn : i ∉ S := fun h' => by simpa using hk.trans_lt (h i h')
  have hnew : insert i S ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp hs)), ?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with ha0|ha1
    · subst a
      rcases mem_insert.mp hb with hb0|hb1
      · exact (hab hb0.symm).elim
      · exact h _ hb1
    rcases mem_insert.mp hb with hb0|hb1
    · rw [hb0, dist_comm]; exact h _ ha1
    · exact sep _ ha1 _ hb1 hab
  have := hmax _ hnew
  rw [card_insert_of_notMem hn] at this
  omega

structure Prices (A : Finset ι) (y : ι → E) where
  r : ι → ℝ
  base : ι
  mem : base ∈ A
  nn : ∀ i ∈ A, 0 ≤ r i
  least : ∀ i ∈ A, r base ≤ r i
  central : ∀ i ∈ A, r i ≤ 1 ∨ r base ≤ exp (-r i) →
    dist (y i) (y base)^2 ≤ 10000 * r i
  packing : ∀ (k : ℕ), 1 ≤ k → ∀ S : Finset ι, S ⊆ A →
    (∀ i ∈ S, r i ≤ 2*k) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (k:ℝ) < dist (y i) (y j)^2) →
    (S.card : ℝ) ≤ exp (800 * k)

namespace Prices
variable {A : Finset ι} {y : ι → E} (P : Prices A y)
def far (i : ι) := 1 < P.r i ∧ exp (-P.r i) < P.r P.base
def shell (k : ℕ) := A.filter fun i => P.far i ∧ ⌊P.r i⌋₊ = k

theorem shell_bounds {k : ℕ} {i : ι} (h : i ∈ P.shell k) :
    i ∈ A ∧ 1 ≤ k ∧ (k:ℝ) ≤ P.r i ∧ P.r i ≤ 2*k ∧ exp (-P.r i) < P.r P.base := by
  obtain ⟨hi,⟨hr,ht⟩,hk⟩ := mem_filter.mp h
  subst k
  have hp : 1 ≤ ⌊P.r i⌋₊ := Nat.le_floor (by simpa using hr.le)
  have hh : 1 ≤ (⌊P.r i⌋₊:ℝ) := by exact_mod_cast hp
  exact ⟨hi,hp,Nat.floor_le (P.nn i hi),by linarith [Nat.lt_floor_add_one (P.r i)],ht⟩

theorem one_shell (k : ℕ) (S : Finset ι) (hs : S ⊆ P.shell k)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (k:ℝ) < dist (y i) (y j)^2) :
    (S.card:ℝ) * exp (-(804 * (k:ℝ))) ≤ P.r P.base * (1/2:ℝ)^k := by
  have h0 := P.nn P.base P.mem
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h, card_empty, Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨_,hk,_,hr,hr'⟩ := P.shell_bounds (hs ha)
  have hc := P.packing k hk S (fun i h => (P.shell_bounds (hs h)).1)
    (fun i hi => (P.shell_bounds (hs hi)).2.2.2.1) sep
  calc
    _ ≤ exp (800 * k) * exp (-(804 * (k:ℝ))) :=
      mul_le_mul_of_nonneg_right hc (exp_pos _).le
    _ = exp (-(2 * (k:ℝ))) * exp (-2)^k := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add]
      congr 1
      ring
    _ ≤ _ := by
      have hl : exp (-2) ≤ (1:ℝ)/2 := by
        rw [exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2])
      exact mul_le_mul ((exp_le_exp.mpr (neg_le_neg hr)).trans hr'.le)
        (pow_le_pow_left₀ (exp_pos _).le hl _) (by positivity) h0

def weight (j : ι) : ℝ := if j = P.base then 0 else 804 * (⌊P.r j⌋₊:ℝ)

theorem partition_sum (S : ℕ → Finset ι) (hs : ∀ k, S k ⊆ P.shell k)
    (sep : ∀ k, ∀ i ∈ S k, ∀ j ∈ S k, i ≠ j → (k:ℝ) < dist (y i) (y j)^2)
    (F : Finset ι) (hf : ∀ i ∈ F, i ∈ S ⌊P.r i⌋₊) :
    ∑ j ∈ insert P.base F, exp (-P.weight j) ≤ 1 + 2 * P.r P.base := by
  let I := F.erase P.base
  have he : insert P.base F = insert P.base I := by ext j; simp [I]; tauto
  rw [he, sum_insert (notMem_erase _ _), show P.weight P.base = 0 by simp [weight],
    neg_zero, exp_zero]
  apply add_le_add_left
  let N := I.sup (fun j => ⌊P.r j⌋₊) + 1
  have hh : ∀ j ∈ I, ⌊P.r j⌋₊ ∈ range N :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun j => ⌊P.r j⌋₊) hj))
  rw [← sum_fiberwise_of_maps_to hh]
  have h₀ := P.nn P.base P.mem
  have b : ∀ k ∈ range N, (∑ j ∈ I with ⌊P.r j⌋₊ = k, exp (-P.weight j)) ≤
      P.r P.base * (1/2:ℝ)^k := by
    intro k _
    let J := I.filter fun j => ⌊P.r j⌋₊ = k
    have hj : J ⊆ S k := by
      intro i hi
      obtain ⟨g,h⟩ := mem_filter.mp hi
      rw [← h]
      exact hf _ (mem_erase.mp g).2
    have hw : ∀ j ∈ J, exp (-P.weight j) = exp (-(804 * (k:ℝ))) := by
      intro j h
      obtain ⟨g,h'⟩ := mem_filter.mp h
      simp [weight, (mem_erase.mp g).1, h']
    rw [sum_congr rfl hw, sum_const,nsmul_eq_mul]
    exact P.one_shell k J (hj.trans (hs k)) fun a ha b hb =>
      sep k a (hj ha) b (hj hb)
  apply le_trans (sum_le_sum b)
  rw [← mul_sum, mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ h₀
  have hg := geom_sum_mul_neg (1/2:ℝ) N
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) N]

theorem quantize :
    ∃ Q : ι → ι, (∀ i ∈ A, Q i ∈ A) ∧ (∀ i j, y i = y j → Q i = Q j) ∧
      splitEntropy A Q + (∑ i ∈ A, dist (y i) (y (Q i)) ^ 2) ≤ 11000 * ∑ i ∈ A, P.r i := by
  have hp : 0 < A.card := card_pos.mpr ⟨P.base,P.mem⟩
  choose S sub sep cover using fun k : ℕ =>
    finite_net (P.shell k) y (Nat.cast_nonneg k)
  let F := A.filter fun i => i ∈ S ⌊P.r i⌋₊
  let D := insert P.base F
  have hD : D ⊆ A := insert_subset P.mem (filter_subset _ _)
  have hd : D.Nonempty := ⟨_,mem_insert_self _ _⟩
  let cost := fun x : E => fun j => P.weight j + dist x (y j) ^ 2
  choose f hf hmin using fun x : E => exists_min_image D (cost x) hd
  let Q := fun i => f (y i)
  refine ⟨Q, fun i _ => hD (hf _),fun i j h => congrArg f h, ?_⟩
  have hu : ∀ i ∈ A, cost (y i) (Q i) ≤ 10000 * P.r i := by
    intro i hi
    by_cases hh : P.far i
    · let k := ⌊P.r i⌋₊
      have hk : i ∈ P.shell k := mem_filter.mpr ⟨hi, hh, rfl⟩
      obtain ⟨j, hj, he⟩ := cover k i hk
      have hj' := mem_filter.mp (sub k hj)
      have hjD : j ∈ D :=
        mem_insert_of_mem (mem_filter.mpr ⟨hj'.1,by rwa [hj'.2.2]⟩)
      apply (hmin (y i) j hjD).trans
      have hw : P.weight j ≤ 804 * (k:ℝ) := by
        rw [weight, hj'.2.2]
        split <;> [positivity; exact le_rfl]
      unfold cost
      linarith only [hw, he, (P.shell_bounds hk).2.2.1, P.nn i hi]
    · apply (hmin (y i) P.base (mem_insert_self _ _)).trans
      have hh' : P.r i ≤ 1 ∨ P.r P.base ≤ exp (-P.r i) := by
        by_cases h : 1 < P.r i
        · exact Or.inr (le_of_not_gt (fun he => hh ⟨h,he⟩))
        · exact Or.inl (le_of_not_gt h)
      simpa [cost,weight] using P.central i hi hh'
  have hb := entropy_cost A D Q P.weight _ hp (fun i _ => hf (y i))
    (P.partition_sum S sub sep F (fun _ h => (mem_filter.mp h).2))
  have hc := sum_le_sum hu
  unfold cost at hc
  rw [sum_add_distrib, ← mul_sum] at hc
  have hl := sum_le_sum P.least
  rw [sum_const,nsmul_eq_mul] at hl
  linarith only [hc,hb,hl,sum_nonneg P.nn]
end Prices
end Betti.Quantize
