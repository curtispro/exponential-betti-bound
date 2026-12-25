import Betti.Theorem
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-! # Consistency test on compact flat tori in every dimension -/
noncomputable section
open Metric Set Filter
open scoped Topology
namespace Betti.Flat
abbrev Circle := AddCircle (1:ℝ)
abbrev Torus (n : ℕ) := PiLp 2 (fun _ : Fin n => Circle)
variable {n : ℕ}

theorem circle_lift (x : Circle) : ∃ a : ℝ, (a:Circle) = x ∧ |a| = ‖x‖ := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨a - round ((1:ℝ)⁻¹ * a) * (1:ℝ),?_,(AddCircle.norm_eq (1:ℝ) (x:=a)).symm⟩
  have he : ∀ k : ℤ, (((k:ℝ) * (1:ℝ) : ℝ):Circle) = 0 := fun k =>
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨k,zsmul_eq_mul _ _⟩
  rw [AddCircle.coe_sub,he,sub_zero]

theorem circle_norm (a : ℝ) : ‖(a:Circle)‖ ≤ |a| := by
  rcases le_total |a| (|(1:ℝ)|/2) with h|h
  · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr h).le
  exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans h

def q : Tangent n →+ Torus n where
  toFun v := WithLp.toLp 2 (fun i => (v i : Circle))
  map_zero' := by ext i; exact AddCircle.coe_zero _
  map_add' v w := by ext i; exact AddCircle.coe_add _ (v i) (w i)

theorem q_le (v : Tangent n) : ‖q v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (circle_norm _) 2

theorem q_near (v : Tangent n) (h : ‖v‖ ≤ 1/2) : ‖q v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  have hi : |v i| ≤ |(1:ℝ)|/2 := by
    rw [← Real.norm_eq_abs,abs_one]
    exact (PiLp.norm_apply_le v i).trans h
  rw [Real.norm_eq_abs]
  exact congrArg (fun a : ℝ => a^2) ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hi)

theorem q_lift (x : Torus n) : ∃ v : Tangent n, q v = x ∧ ‖v‖ = ‖x‖ := by
  choose f hf he using (fun i => circle_lift (x i))
  refine ⟨WithLp.toLp 2 f,?_,?_⟩
  · ext i
    exact hf i
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs]
  exact congrArg (fun a : ℝ => a^2) (he i)

theorem compact (n : ℕ) : CompactSpace (Torus n) := by
  letI : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
  exact (PiLp.homeomorph 2 (fun _ : Fin n => Circle)).symm.compactSpace

def L (p x : Torus n) := (q_lift (x-p)).choose

theorem qL (p x : Torus n) : q (L p x) = x-p := (q_lift (x-p)).choose_spec.1

theorem normL (p x : Torus n) : ‖L p x‖ = dist x p :=
  (q_lift (x-p)).choose_spec.2.trans (dist_eq_norm _ _).symm

theorem Lq (p : Torus n) (v : Tangent n) (hv : ‖v‖ < 1/4) : L p (q v + p) = v := by
  have h : ‖L p (q v + p)‖ < 1/4 := by
    rw [normL,dist_eq_norm,add_sub_cancel_right]
    exact (q_le _).trans_lt hv
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← q_near _ (by linarith only [h,hv,norm_sub_le (L p (q v + p)) v]),
    map_sub,qL,add_sub_cancel_right,sub_self,norm_zero]

theorem isometric (p x y : Torus n) (hx : x ∈ ball p (1/4)) (hy : y ∈ ball p (1/4)) :
    dist (L p x) (L p y) = dist x y := by
  have h : ‖L p x - L p y‖ ≤ 1/2 := by
    apply (norm_sub_le _ _).trans
    rw [normL,normL]
    linarith only [mem_ball.mp hx,mem_ball.mp hy]
  rw [dist_eq_norm,dist_eq_norm,← q_near _ h,map_sub,qL,qL,sub_sub_sub_cancel_right]

def chart (p : Torus n) : OpenPartialHomeomorph (Torus n) (Tangent n) where
  toFun := L p
  invFun := fun v => q v + p
  source := ball p (1/4)
  target := ball 0 (1/4)
  map_source' x hx := by rw [mem_ball,dist_zero_right,normL]; exact hx
  map_target' v hv := by
    rw [mem_ball,dist_zero_right] at hv
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    exact (q_le _).trans_lt hv
  left_inv' x _ := by rw [qL,sub_add_cancel]
  right_inv' v hv := Lq p v (by simpa [mem_ball] using hv)
  open_source := isOpen_ball
  open_target := isOpen_ball
  continuousOn_toFun := by
    apply LipschitzOnWith.continuousOn (K:=1)
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (L p x) (L p y) ≤ 1 * dist x y
    rw [one_mul,isometric p x y hx hy]
  continuousOn_invFun := by
    apply LipschitzOnWith.continuousOn (K:=1)
    apply LipschitzOnWith.of_dist_le_mul
    intro v _ w _
    change dist (q v + p) (q w + p) ≤ 1 * dist v w
    rw [one_mul,dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← map_sub]
    exact q_le _

theorem segment_lift (p x : Torus n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    AtFraction p x (q (t • L p x) + p) t := by
  let y := q (t • L p x) + p
  have h₁ : dist y p ≤ t * dist x p := by
    unfold y
    rw [dist_eq_norm,add_sub_cancel_right]
    exact (q_le _).trans_eq (by rw [norm_smul,Real.norm_of_nonneg ht.1,normL])
  have h₂ : dist x y ≤ (1-t) * dist x p := by
    unfold y
    rw [dist_eq_norm,show x - (q (t • L p x)+p) = x-p-q (t • L p x) by abel,
      ← qL p x,← map_sub ]
    exact (q_le _).trans (by rw [show L p x - t • L p x = (1-t) • L p x by rw [sub_smul,one_smul],norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2),normL])
  change dist y p = _ ∧ dist y x = _
  constructor <;> linarith only [h₁,h₂,dist_triangle x y p,dist_comm y x]

theorem segments (n : ℕ) : HasSegments (Torus n) :=
  fun p x _ ht => ⟨_,segment_lift p x ht⟩

theorem normal (n : ℕ) : NormalCoordinates n (Torus n) := by
  intro p
  refine ⟨⟨chart p,mem_ball_self (by norm_num : (0:ℝ)<1/4),
    norm_eq_zero.mp ((normL p p).trans (dist_self p)),fun x _ => normL p x,
    fun x _ _ ht => segment_lift p x ht,?_⟩⟩
  intro v w
  have hc : Continuous (fun t : ℝ => ‖t • (v-w)‖) := by fun_prop
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖t • (v-w)‖ < 1/2 :=
    (hc.continuousAt.eventually (gt_mem_nhds (by simp :
      ‖(0:ℝ) • (v-w)‖ < 1/2))).filter_mono nhdsWithin_le_nhds
  refine (tendsto_const_nhds (x:=‖v-w‖)).congr' ?_
  filter_upwards [hnear,eventually_mem_nhdsWithin] with t ht ht'
  have hpos : 0 < t := ht'
  change ‖v-w‖ = dist (q (t • v)+p) (q (t • w)+p)/t
  rw [dist_eq_norm,add_sub_add_right_eq_sub,← map_sub,← smul_sub,q_near _ ht.le,
    norm_smul,Real.norm_of_nonneg hpos.le,mul_div_cancel_left₀ _ hpos.ne']

open scoped RealInnerProductSpace

theorem weighted (u v : Tangent n) (t : ℝ) :
    ‖(1-t) • u + t • v‖^2 =
    (1-t)*‖u‖^2 + t*‖v‖^2 - t*(1-t)*‖u-v‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,
    real_inner_smul_right,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

theorem triangle (n : ℕ) : TriangleComparison (Torus n) := by
  intro p x y z t ht hz
  let v := L z
  have h (a b : Torus n) : dist a b ^ 2 ≤ ‖v a - v b‖ ^ 2 := by
    apply pow_le_pow_left₀ dist_nonneg
    apply le_trans _ (q_le _)
    unfold v
    rw [map_sub,qL,qL,sub_sub_sub_cancel_right,dist_eq_norm]
  have hu : ‖v p‖ = t * dist x p := (normL z p).trans ((dist_comm p z).trans hz.1)
  have hw : ‖v x‖ = (1-t) * dist x p := (normL z x).trans ((dist_comm x z).trans hz.2)
  have he : (1-t) • v p + t • v x = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_sq_le_sq _ le_rfl
    rw [weighted,hu,hw]
    have hp := h p x
    rw [dist_comm p x] at hp
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
  have he' : (1-t) • (v p - v y) + t • (v x - v y) = -v y := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,he,← add_smul,sub_add_cancel,one_smul,zero_sub]
  have hs := weighted (v p - v y) (v x - v y) t
  rw [he',sub_sub_sub_cancel_right,norm_neg,show ‖v y‖ = _ from normL z y,dist_comm y z] at hs
  have he'' := weighted (v p) (v x) t
  rw [he,norm_zero,hu,hw] at he''
  rw [dist_comm y p]
  linarith only [hs,he'',mul_le_mul_of_nonneg_left (h p y) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (h x y) ht.1]


theorem infinitesimal (n : ℕ) : Infinitesimal n (Torus n) := by
  intro p
  refine ⟨chart p,mem_ball_self (by norm_num : (0:ℝ)<1/4),
    norm_eq_zero.mp ((normL p p).trans (dist_self p)),fun ε hε =>
      ⟨1/4, by norm_num,fun x hx y hy => ?_⟩⟩
  change |dist (L p x) (L p y) - dist x y| ≤ _
  rw [isometric p x y hx hy,sub_self,abs_zero]
  exact mul_nonneg hε.le dist_nonneg

theorem consistency (n : ℕ) :
    CompactSpace (Torus n) ∧ Nonempty (Torus n) ∧
    HasSegments (Torus n) ∧ TriangleComparison (Torus n) ∧
    NormalCoordinates n (Torus n) ∧ Infinitesimal n (Torus n) :=
  ⟨compact n,⟨0⟩,segments n,triangle n,normal n,infinitesimal n⟩

/-- Apply the metric version in every dimension without abstract geometric inputs. -/
theorem example_b2 (n : ℕ) (K : Type) [Field K] :
    FiniteDimensional K (H₂ K (Torus n)) ∧
      (Module.finrank K (H₂ K (Torus n)) : ℝ) ≤ Real.exp (10^14) ^ n := by
  letI : CompactSpace (Torus n) := compact n
  exact comparison_b2 K (segments n) (triangle n) (infinitesimal n)

end Betti.Flat
