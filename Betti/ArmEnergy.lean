import Betti.LocalArm

/-! # Directional descent for the sum of two squared distances

An arbitrarily close approximation to the direction of the sum suffices
for descent at any smaller rate. At a nearby base point the short chord
back to the original pivot gives a lower bound for the available rate.
-/
noncomputable section
open Set Metric Filter
open scoped Topology RealInnerProductSpace
namespace Betti.Chord
variable {D : Type*} [MetricSpace D] {n : ℕ} {p x y z o : D} {B R r a : ℝ}

def energy (z y k : D) := dist z k^2 + dist y k^2

theorem Arm.support {c : LocalChart p n} {w v : Tangent n} (hw : Arm c r z w)
    (hv : Arm c r y v) {k : D} (hk : k ∈ ball p r) :
    energy z y k ≤ energy z y p - 2*⟪w+v,c.v k⟫ + 2*‖c.v k‖^2 := by
  have h₁ := pow_le_pow_left₀ dist_nonneg (hw.2 k hk) 2
  have h₂ := pow_le_pow_left₀ dist_nonneg (hv.2 k hk) 2
  rw [norm_sub_sq_real,hw.1] at h₁
  rw [norm_sub_sq_real,hv.1] at h₂
  rw [inner_add_left]
  unfold energy
  linarith only [h₁,h₂]

theorem Arm.improve {c : LocalChart p n} {w v : Tangent n} (hw : Arm c r z w)
    (hv : Arm c r y v) (hr : 0 < r) (g : ℝ) (hg : g < ‖w+v‖) (b : ℝ) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ b ∧ ∃ u, dist u p ≤ t ∧
      energy z y u ≤ energy z y p - 2*g*t + 2*t^2 := by
  let d := w+v
  rcases (norm_nonneg d).eq_or_lt with hd|hd
  · have hg' : g < 0 := hg.trans_eq hd.symm
    exact ⟨b,hb,le_rfl,p,(dist_self p).le.trans hb.le,
      by linarith only [mul_neg_of_neg_of_pos hg' hb,sq_nonneg b]⟩
  have he : Tendsto (fun t : ℝ => t*‖d‖) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t*‖d‖) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousAt.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
  obtain ⟨t,⟨ht,hs⟩,k,hk,hk',hn⟩ := ((eventually_mem_nhdsWithin.and
    (he.eventually (gt_mem_nhds (lt_min hb hr)))).and
      (c.onto d (‖d‖-g) (sub_pos.mpr hg))).exists
  have hle : dist k p ≤ t * ‖d‖ := (c.radial _ hk).symm.trans_le hn
  refine ⟨_,mul_pos ht hd,hs.le.trans (min_le_left _ _),k,hle,?_⟩
  have hk'' : k ∈ ball p r := mem_ball.mpr (hle.trans_lt (hs.trans_le (min_le_right _ _)))
  apply (hw.support hv hk'').trans
  have hc := real_inner_le_norm d (t • d - c.v k)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_sub_rev] at hc
  change _ - 2*⟪d,c.v k⟫ + _ ≤ _
  linarith only [hc.trans (mul_le_mul_of_nonneg_left hk' hd.le),
    pow_le_pow_left₀ (norm_nonneg _) hn 2]

theorem Good.rev (h : Good o B R) (s : MetricSegment p x) (z : D)
    (hb : dist p o + dist x p + dist z x < B) (hr : dist x p + dist z x < R)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (1-u) * dist p z^2 + u * dist x z^2 - u*(1-u)*dist x p^2 ≤ dist (s.f u) z^2 := by
  refine compare s (fun t ht => ?_) hu
  have hl := s.speed 1 ⟨zero_le_one,le_rfl⟩ t (Ioo_subset_Icc_self ht)
  rw [s.finish,abs_of_nonneg (sub_nonneg.mpr ht.2.le),dist_comm x] at hl
  have he := dist_triangle (s.f t) x z
  rw [dist_comm x z] at he
  have hp := s.radial (Ioo_subset_Icc_self ht)
  apply h
  · linarith only [hb,hl,he,hp,dist_triangle (s.f t) p o,
      min_le_left (dist (s.f t) o) (dist z o)]
  · linarith only [hr,hl,he,mul_nonneg ht.1.le (dist_nonneg (x:=x) (y:=p))]


theorem Arm.growth {c : LocalChart p n} {w v : Tangent n} (hw : Arm c r z w)
    (hv : Arm c r y v) (hr : 0 < r) (hr' : r ≤ c.rad) (h : Good o B R)
    (s : MetricSegment p x)
    (hbz : dist p o + dist x p + dist z x < B) (hrz : dist x p + dist z x < R)
    (hby : dist p o + dist x p + dist y x < B) (hry : dist x p + dist y x < R) :
    energy z y x ≤ energy z y p + 2*‖w+v‖*dist x p + 2*dist x p^2 := by
  obtain ⟨t,ht,ht',hs⟩ := tiny hr (dist x p)
  have hi : t ∈ Icc (0:ℝ) 1 := ⟨ht.le,ht'⟩
  have hk : s.f t ∈ ball p r := mem_ball.mpr ((s.radial hi).trans_lt hs)
  have hz := h.rev s z hbz hrz hi
  have hy := h.rev s y hby hry hi
  rw [dist_comm p z,dist_comm x z,dist_comm (s.f t) z] at hz
  rw [dist_comm p y,dist_comm x y,dist_comm (s.f t) y] at hy
  have hn := (c.radial _ (ball_subset_ball hr' hk)).trans (s.radial hi)
  have hc := hw.support hv hk
  rw [hn] at hc
  have hh := real_inner_le_norm (-(w+v)) (c.v (s.f t))
  rw [inner_neg_left,norm_neg,hn] at hh
  apply le_of_mul_le_mul_left _ ht
  unfold energy at hc ⊢
  linarith only [hz,hy,hh,hc]

end Betti.Chord
