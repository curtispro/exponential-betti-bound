import Betti.Gauss

/-! Gaussian shifts give a projection lower bound and control the
diameter of a set whose Gaussian width is small. -/
noncomputable section
namespace Betti.Gauss
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
attribute [local instance] Gauss.prob
variable {n : ℕ} (P : Gauss n)

theorem half (v : Tangent n) : 1/2 ≤ P.μ.real {x | 0 ≤ ⟪x,v⟫} := by
  let S := {x : Tangent n | 0 ≤ ⟪x,v⟫}
  have hs : MeasurableSet S := (isClosed_le continuous_const
    (continuous_id.inner continuous_const)).measurableSet
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Integrable f P.μ := (integrable_const _).indicator hs
  obtain ⟨hi,he⟩ := P.symm f hf
  have ho : (fun _ => (1:ℝ)) ≤ (fun x => f x + f (-x)) := by
    intro x
    change 1 ≤ f x + f (-x)
    have nn (y : Tangent n) : 0 ≤ f y := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    rcases le_total 0 ⟪x,v⟫ with h|h
    · rw [show f x = 1 from Set.indicator_of_mem (show x ∈ S from h) (fun _ => (1:ℝ))]; exact le_add_of_nonneg_right (nn _)
    · have hx : -x ∈ S := by simpa [S] using h
      rw [show f (-x) = 1 from Set.indicator_of_mem hx (fun _ => (1:ℝ))]; exact le_add_of_nonneg_left (nn _)
  have h := integral_mono (integrable_const _) (hf.add hi) ho
  simp only [Pi.add_apply] at h
  rw [integral_const,measureReal_univ_eq_one,one_smul,integral_add hf hi,he] at h
  unfold f at h
  rw [integral_indicator_const _ hs,smul_eq_mul,mul_one] at h
  change 1/2 ≤ P.μ.real S
  linarith

theorem tail (v : Tangent n) (r : ℝ) (hr : 0 ≤ r) (hv : 0 < ‖v‖) :
    (if r ≤ 1 then 1 else exp (-r)) / 100 ≤
      P.μ.real {g | (1 + √r/100)*‖v‖ ≤ ⟪g,v⟫} := by
  let S := {x : Tangent n | 0 ≤ ⟪x,v⟫}
  have hs : MeasurableSet S := (isClosed_le continuous_const
    (continuous_id.inner continuous_const)).measurableSet
  let w := ((1 + √r/100) / ‖v‖) • v
  have hw : ‖w‖ = 1 + √r/100 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv.ne']
  have hw' : ⟪w,v⟫ = (1 + √r/100)*‖v‖ := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have hh : 1/4 ≤ (P.μ.real S)^2 := by
    have h : 1/2 ≤ P.μ.real S := P.half v
    nlinarith
  refine le_trans ?_ ((P.shift S hs w).trans (measureReal_mono ?_))
  · apply le_trans _ (mul_le_mul_of_nonneg_left hh (exp_pos (-‖w‖^2)).le)
    rw [hw]
    have he : exp 3 ≤ 25 := by
      rw [show (3:ℝ) = ↑(3:ℕ) * (1:ℝ) by norm_num,exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le
        (show exp 1 ≤ 2.8 by linarith [Real.exp_one_lt_d9]) 3).trans (by norm_num)
    have he' : 1/25 ≤ exp (-3) := by
      rw [exp_neg]
      exact one_div_le_one_div_of_le (exp_pos _ ) he |>.trans_eq (one_div _)
    have hr' : (1 + √r/100)^2 ≤ 2 + r/5000 := by
      nlinarith [sq_sqrt hr,sq_nonneg (1 - √r/100)]
    split
    · linarith [he'.trans (exp_le_exp.mpr (show -3 ≤ -(1 + √r/100)^2 by linarith))]
    · have hl := (mul_le_mul_of_nonneg_left he' (exp_pos (-r)).le).trans
        (show exp (-r) * exp (-3) ≤ exp (-(1 + √r/100)^2) by
          rw [← exp_add]; exact exp_le_exp.mpr (by linarith))
      linarith
  · intro x hx
    change 0 ≤ ⟪x - w, v⟫ at hx
    rw [inner_sub_left, hw'] at hx
    exact sub_nonneg.mp hx

theorem diam {k : ℝ} (v z : Tangent n) {f : Tangent n → ℝ} (hi : Integrable f P.μ)
    (hv : ∀ g, ⟪g,v⟫ ≤ f g) (hz : ∀ g, ⟪g,z⟫ ≤ f g) (hf : (∫ g, f g ∂P.μ) ≤ 2*k)
    (hn : 0 ≤ k) : dist v z ≤ 200*k := by
  rw [dist_eq_norm]
  by_cases hp : 0 < ‖v-z‖
  · let E := {g : Tangent n | ‖v-z‖ ≤ ⟪g,v-z⟫}
    have he : MeasurableSet E := (isClosed_le continuous_const
      (continuous_id.inner continuous_const)).measurableSet
    have h : 1/100 ≤ P.μ.real E := by simpa [E] using P.tail _ 0 le_rfl hp
    have hu : E.indicator (fun _ => ‖v-z‖) ≤ (fun x => f x - ⟪x,z⟫) := by
      intro g
      by_cases hg : g ∈ E
      · rw [Set.indicator_of_mem hg]
        change ‖v-z‖ ≤ ⟪g,v-z⟫ at hg
        rw [inner_sub_right] at hg
        linarith only [hg,hv g]
      · rw [Set.indicator_of_notMem hg]
        exact sub_nonneg.mpr (hz g)
    have hh := integral_mono ((integrable_const _).indicator he) (hi.sub (P.linear z)) hu
    simp only [Pi.sub_apply] at hh
    rw [integral_indicator_const _ he,smul_eq_mul,integral_sub hi (P.linear z),P.centered] at hh
    linarith only [hh,hf,mul_le_mul_of_nonneg_right h hp.le]
  · linarith
end Betti.Gauss
