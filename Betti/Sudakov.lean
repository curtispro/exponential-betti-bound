import Betti.Shift

/-! A direct multiscale packing proof of the Gaussian minoration used
here. A symmetric event of small width has mass at least 1/5. Inside
a ball of twice the packing radius, translate this event by suitably
rescaled points. The translates are disjoint. The cost of translation
then decays geometrically as the packing radius is doubled. -/
noncomputable section
namespace Betti.Gauss
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
attribute [local instance] Gauss.prob
variable {n : ℕ} (P : Gauss n) {k d : ℝ}
  {f : Tangent n → ℝ} {y : Label n → Tangent n}

theorem narrow (S : Finset (Label n)) (hs : S.Nonempty)
    (hk : 0 < k) (hi : Integrable f P.μ) (hf : (∫ g, f g ∂P.μ) ≤ 2*k)
    (hu : ∀ i ∈ S, ∀ g, ⟪g,y i⟫ ≤ f g) :
    ∃ E : Set (Tangent n), MeasurableSet E ∧ 1/5 ≤ P.μ.real E ∧
    ∀ x ∈ E, ∀ i ∈ S, ∀ j ∈ S, ⟪x,y i - y j⟫ ≤ 5*k := by
  let E := ⋂ i ∈ S, ⋂ j ∈ S, {g : Tangent n | ⟪g,y i - y j⟫ ≤ 5*k}
  have he : MeasurableSet E := by
    apply IsClosed.measurableSet
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le (continuous_id.inner continuous_const) continuous_const
  refine ⟨E, he, ?_, fun x hx => by simpa only [E,Set.mem_iInter,Set.mem_setOf_eq] using hx⟩
  have h : ∀ x, ∀ i ∈ S, ∀ j ∈ S, ⟪x,y i-y j⟫ ≤ f x + f (-x) := by
    intro x i hi' j hj
    have hg := hu j hj (-x)
    rw [inner_neg_left] at hg
    rw [inner_sub_right]
    linarith only [hu i hi' x,hg]
  have hE : Eᶜ.indicator (fun _ => 5*k) ≤ fun x => f x + f (-x) := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      obtain ⟨i,hi'⟩ := hs
      simpa using h x i hi' i hi'
    · rw [Set.indicator_of_mem (Set.mem_compl hx)]
      by_contra! h'
      apply hx
      simp only [E,Set.mem_iInter,Set.mem_setOf_eq]
      exact fun i hi' j hj => (h x i hi' j hj).trans h'.le
  obtain ⟨hf',heq⟩ := P.symm f hi
  have hb := integral_mono ((integrable_const _).indicator he.compl) (hi.add hf') hE
  simp only [Pi.add_apply] at hb
  rw [integral_indicator_const _ he.compl,smul_eq_mul,measureReal_compl he,
    measureReal_univ_eq_one,integral_add hi hf',heq] at hb
  apply le_of_mul_le_mul_right _ hk
  linarith

theorem local_bound (S : Finset (Label n)) (hk : 0 < k) (hd : 0 < d)
    (hi : Integrable f P.μ) (hf : (∫ g, f g ∂P.μ) ≤ 2*k)
    (hu : ∀ i ∈ S, ∀ g, ⟪g,y i⟫ ≤ f g)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d < dist (y i) (y j)^2)
    (z : Tangent n) (hz : ∀ i ∈ S, dist (y i) z ^ 2 ≤ 4*d) :
    (S.card:ℝ) ≤ exp (400*k^2/d + 4) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simpa using (exp_pos (400*k^2/d + 4)).le
  obtain ⟨E,he,hm,h⟩ := P.narrow S hs hk hi hf hu
  let w := fun i => (10*k/d) • (y i - z)
  let A := fun i => {g | g - w i ∈ E}
  have dis : Set.PairwiseDisjoint (↑S) A := by
    intro i hi' j hj hne
    apply Set.disjoint_left.mpr
    intro g hg hg'
    have h₁ := h _ hg j hj i hi'
    have h₂ := h _ hg' i hi' j hj
    have hw : ⟪w i - w j,y i-y j⟫ ≤ 10*k := by
      rw [← neg_sub (y i) (y j),inner_neg_right,inner_sub_left] at h₁
      rw [inner_sub_left] at h₂ ⊢
      linarith only [h₁,h₂]
    unfold w at hw
    rw [← smul_sub,sub_sub_sub_cancel_right,real_inner_smul_left,real_inner_self_eq_norm_sq,
      ← dist_eq_norm] at hw
    have h₃ := mul_lt_mul_of_pos_left (sep i hi' j hj hne) (show 0 < 10*k/d by positivity)
    rw [div_mul_cancel₀ _ hd.ne'] at h₃
    exact h₃.not_ge hw
  have hb := sum_measureReal_le_measureReal_univ (μ := P.μ) (s := S) (t := A)
    (fun i _ => he.preimage (measurable_id.sub_const (w i))) dis
  rw [measureReal_univ_eq_one] at hb
  have ha : ∀ i ∈ S, exp (-(400*k^2/d + 4)) ≤ P.μ.real (A i) := by
    intro i hi'
    have hw : ‖w i‖ ^ 2 ≤ 400*k^2/d := by
      unfold w
      rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,← dist_eq_norm]
      apply le_trans (mul_le_mul_of_nonneg_left (hz i hi') (sq_nonneg _))
      field_simp
      linarith
    have hh : exp (-4) ≤ (P.μ.real E)^2 := by
      have h4 : 25 ≤ exp 4 := by
        rw [show (4:ℝ) = ↑(4:ℕ) * (1:ℝ) by norm_num,exp_nat_mul]
        exact le_trans (by norm_num : (25:ℝ) ≤ 2.5^4)
          (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4)
      rw [exp_neg,← one_div]
      exact le_trans (one_div_le_one_div_of_le (by norm_num) h4) (by nlinarith)
    apply le_trans _ (P.shift E he (w i))
    rw [neg_add,exp_add]
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hw)) hh (exp_pos _).le (exp_pos _).le
  have hsum := (sum_le_sum ha).trans hb
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at hsum
  exact hsum

theorem packing (hk : 0 < k) (hi : Integrable f P.μ) (hf : (∫ g, f g ∂P.μ) ≤ 2*k)
    (m : ℕ) (S : Finset (Label n)) (hd : 0 < d) (hr : 40000*k^2 ≤ 4^m*d)
    (hu : ∀ i ∈ S, ∀ g, ⟪g,y i⟫ ≤ f g)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d < dist (y i) (y j)^2) :
    (S.card:ℝ) ≤ exp (540*k^2/d + 4*m) := by
  induction m generalizing S d with
  | zero =>
    simp only [pow_zero,one_mul] at hr
    have hc : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi' j hj
      by_contra hne
      have ht := pow_le_pow_left₀ dist_nonneg
        (P.diam _ _ hi (hu i hi') (hu j hj) hf hk.le) 2
      linarith only [ht,sep i hi' j hj hne,hr]
    exact (show (S.card:ℝ) ≤ 1 by exact_mod_cast hc).trans
      (Real.one_le_exp_iff.mpr (by positivity))
  | succ m ih =>
    obtain ⟨R,sub,far,near⟩ := Quantize.finite_net S y (show 0 ≤ 4*d by positivity)
    have hr' : 40000*k^2 ≤ 4^m*(4*d) := by rwa [pow_succ (4:ℝ) m,mul_assoc] at hr
    have hR := ih R (by positivity : 0 < 4*d) hr' (fun i hi => hu i (sub hi)) far
    let A := fun j => S.filter fun i => dist (y i) (y j)^2 ≤ 4*d
    have hc : S ⊆ R.biUnion A := by
      intro i hi'
      obtain ⟨j,hj,h⟩ := near i hi'
      exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi',h⟩⟩
    have hb (j : Label n) : ((A j).card:ℝ) ≤ exp (400*k^2/d + 4) := by
      have sub' : A j ⊆ S := filter_subset _ _
      exact P.local_bound _ hk hd hi hf (fun i hi => hu i (sub' hi))
        (fun i hi j hj => sep i (sub' hi) j (sub' hj)) (y j)
        (fun _ ha => (mem_filter.mp ha).2)
    calc
      _ ≤ ∑ j ∈ R, ((A j).card:ℝ) := by exact_mod_cast (card_le_card hc).trans card_biUnion_le
      _ ≤ ∑ _j ∈ R, exp (400*k^2/d + 4) := sum_le_sum (fun j _ => hb j)
      _ = (R.card:ℝ) * exp (400*k^2/d + 4) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ exp (540*k^2/(4*d) + 4*m) * exp (400*k^2/d + 4) :=
        mul_le_mul_of_nonneg_right hR (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp,Nat.cast_succ]
        field_simp
        nlinarith [sq_nonneg k]

theorem depth (k : ℕ) : 40000*(k:ℝ) ≤ 4^(k+10) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hp : (4:ℝ)^10 ≤ 4^(k+10) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [Nat.cast_succ,show k+1+10 = k+10+1 by omega,pow_succ]
    linarith

def probe : Probe n where
  μ := P.μ
  prob := P.prob
  second := P.second
  budget := P.budget
  linear := P.linear
  centered := P.centered
  tail := P.tail
  sudakov := by
    intro S y k hk sep f hi hu hf
    have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    have hr : 40000*(k:ℝ)^2 ≤ 4^(k+10)*k := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (depth k) hp.le
    apply le_trans (P.packing hp hi hf (k+10) S hp hr hu sep)
    rw [exp_le_exp,Nat.cast_add, mul_div_assoc, sq, mul_div_cancel_right₀ _ hp.ne']
    have h : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    norm_num
    linarith

end Betti.Gauss
