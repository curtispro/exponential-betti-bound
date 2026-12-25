import Betti.DoubleScale

/-! # Local geometry of a distance-preserving projection -/
noncomputable section
open Set Metric Filter
open scoped Topology
open scoped RealInnerProductSpace
namespace Betti
universe u
variable {D M : Type u} [MetricSpace D] [MetricSpace M] {π : D → M}
  {n : ℕ} {p x y o : D} {B R : ℝ}

theorem Chord.midpoint_euclidean {a b z : Tangent n} (he : ‖a‖ = ‖b‖)
    (hh : 2 * ‖a‖ ≤ ‖a-b‖) :
    ‖a-z‖^2 + ‖b-z‖^2 ≤ 2 * ‖z‖^2 + 2 * ‖a‖^2 := by
  have h := pow_le_pow_left₀ (by positivity) hh 2
  rw [norm_sub_sq_real,← he] at h
  have ha : a+b = 0 := by
    apply norm_eq_zero.mp
    refine le_antisymm (le_of_sq_le_sq ?_ le_rfl) (norm_nonneg _)
    rw [norm_add_sq_real,← he]
    linarith only [h]
  rw [eq_neg_of_add_eq_zero_right ha,norm_sub_sq_real,norm_sub_sq_real,
    norm_neg,inner_neg_left]
  linarith

namespace LocalProjection
variable (hp : LocalProjection π)
include hp

theorem localChart (h : HingeComparison n M) (p : D) : Nonempty (Chord.LocalChart p n) := by
  let c := (h (π p)).some
  obtain ⟨ε,hε,hi,ho⟩ := hp p
  refine ⟨⟨ε,hε,fun x => c.vec (π x),
    fun x hx => (c.radial _).trans (hi _ hx _ (mem_ball_self hε)),
    fun x hx y hy => (hi _ hx _ hy).symm.trans_le (c.hinge _ _),?_⟩⟩
  intro v δ hδ
  have he : Tendsto (fun t : ℝ => t * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => t * ‖v‖) := by fun_prop
    simpa [ContinuousWithinAt] using hh.continuousAt.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
  filter_upwards [c.localBall v δ hδ,he.eventually (gt_mem_nhds hε)] with t ht ht'
  obtain ⟨z,hz,hz'⟩ := ht
  obtain ⟨x,hx,rfl⟩ := ho (mem_ball.mpr (((c.radial z).symm.trans_le hz').trans_lt ht'))
  exact ⟨x,hx,hz,hz'⟩

theorem seed (h : HingeComparison n M) (hc : IsCompact (closedBall o B)) :
    ∃ R : ℝ, 0 < R ∧ Chord.Good o B R := by
  choose δ hδ hi ho using hp
  let U (z : D) := ball z (δ z)
  have hu : closedBall o B ⊆ ⋃ z, U z :=
    fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (hδ _)⟩
  obtain ⟨R,hR,hcover⟩ := lebesgue_number_lemma_of_metric hc (fun _ => isOpen_ball) hu
  refine ⟨R,hR,fun x y hb hd => ?_⟩
  have hx : x ∈ closedBall o B := by
    apply mem_closedBall.mpr
    rcases le_total (dist x o) (dist y o) with hle|hle
    · rw [min_eq_left hle] at hb
      linarith [dist_nonneg (x:=x) (y:=y)]
    · rw [min_eq_right hle] at hb
      linarith [dist_triangle x y o]
  obtain ⟨p,hp'⟩ := hcover _ hx
  let c := (h (π x)).some
  let v (a : D) := c.vec (π a)
  have he (a : D) (ha : a ∈ ball x R) : ‖v a‖ = dist a x :=
    (c.radial _).trans (hi p _ (hp' ha) _ (hp' (mem_ball_self hR)))
  have hh (a b : D) (ha : a ∈ ball x R) (hb : b ∈ ball x R) : dist a b ≤ ‖v a - v b‖ :=
    (hi p _ (hp' ha) _ (hp' hb)).symm.trans_le (c.hinge _ _)
  refine ⟨R,hR,fun a b h₁ h₂ h₃ => ?_⟩
  have ha := mem_ball.mpr h₃
  have hb' := mem_ball.mpr (h₁ ▸ h₃ : dist b x < R)
  have hy := mem_ball.mpr (by rwa [dist_comm] : dist y x < R)
  have hs := Chord.midpoint_euclidean (a:=v a) (b:=v b) (z:=v y)
    (by rw [he _ ha,he _ hb',h₁]) (by rw [he _ ha,← h₂]; exact hh _ _ ha hb')
  rw [he _ hy,he _ ha,dist_comm y x] at hs
  exact (add_le_add (pow_le_pow_left₀ dist_nonneg (hh _ _ ha hy) 2)
    (pow_le_pow_left₀ dist_nonneg (hh _ _ hb' hy) 2)).trans hs

theorem fiber_finite {Γ : Type*} (f : Γ → D) (hf : Function.Injective f)
    (a : M) (ha : ∀ g, π (f g) = a) (hc : IsCompact (closedBall o B))
    (hr : R ≤ B) : {g | dist o (f g) < R}.Finite := by
  choose δ hδ hi ho using hp
  let U (z : D) := ball z (δ z)
  have hu : closedBall o B ⊆ ⋃ z, U z :=
    fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (hδ _)⟩
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) hu
  have hf' (z : D) : (f ⁻¹' U z).Subsingleton := by
    intro g hg k hk
    have he := hi z (f g) hg (f k) hk
    rw [ha,ha,dist_self] at he
    exact hf (dist_eq_zero.mp he.symm)
  refine (S.finite_toSet.biUnion (fun z _ => (hf' z).finite)).subset ?_
  intro g hg
  have hfg : f g ∈ closedBall o B :=
    mem_closedBall.mpr (by rw [dist_comm]; exact le_trans (le_of_lt hg) hr)
  obtain ⟨z,hz,hg'⟩ := mem_iUnion₂.mp (hS hfg)
  exact mem_iUnion₂.mpr ⟨z,hz,hg'⟩

end LocalProjection
end Betti
