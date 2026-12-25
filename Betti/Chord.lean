import Betti.ShortCover
import Betti.Toponogov

/-!
# From local midpoint inequalities to triangle comparison

A strictly negative value below a chord would give an interior minimum
after adding a small strictly concave quadratic.
-/
noncomputable section
open Filter Set Metric
open scoped Topology
namespace Betti
variable {D : Type*} [MetricSpace D]

namespace MetricSegment
variable {p x : D} (s : MetricSegment p x)

theorem radial {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist (s.f t) p = t * dist x p := by
  have h := s.speed t ht 0 ⟨le_rfl,zero_le_one⟩
  rwa [s.start,sub_zero,abs_of_nonneg ht.1] at h

theorem cont : ContinuousOn s.f (Icc (0:ℝ) 1) := by
  have h : LipschitzOnWith ⟨dist x p,dist_nonneg⟩ s.f (Icc (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [s.speed a ha b hb,Real.dist_eq,mul_comm]
    exact le_rfl
  exact h.continuousOn

end MetricSegment

namespace Chord

def Mid (x y : D) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a b, dist a x = dist b x → dist a b = 2*dist a x → dist a x < δ →
    dist a y ^ 2 + dist b y ^ 2 ≤ 2 * dist x y ^ 2 + 2 * dist a x ^ 2

theorem nonneg (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hm : ∀ t ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, 0 < d ∧ t-d ∈ Icc (0:ℝ) 1 ∧
      t+d ∈ Icc (0:ℝ) 1 ∧ f (t-d)+f (t+d) ≤ 2*f t)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ f u := by
  by_contra! h
  let c := -(f u)/2
  have hc' : 0 < c := by unfold c; linarith
  let g (t : ℝ) := f t + c*t*(1-t)
  have hg : ContinuousOn g (Icc 0 1) := by
    unfold g
    exact hc.add (by fun_prop)
  have hn : g u < 0 := by
    unfold g
    have he : 1 ≤ 1 + (u-1/2)^2 := le_add_of_nonneg_right (sq_nonneg _)
    have hu' : u*(1-u) ≤ 1 := by linarith only [he]
    have he' : f u + 2*c = 0 := by unfold c; ring
    linarith only [mul_le_mul_of_nonneg_left hu' hc'.le,he',hc']
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨u,hu⟩ hg
  have hneg : g t < 0 := lt_of_le_of_lt (hmin hu) hn
  have ht' : t ∈ Ioo (0:ℝ) 1 := by
    rcases ht.1.eq_or_lt with h'|h'
    · simp [g,← h',h0] at hneg
    rcases ht.2.eq_or_lt with h''|h''
    · simp [g,h'',h1] at hneg
    exact ⟨h',h''⟩
  obtain ⟨d,hd,h₁,h₂,hmid⟩ := hm t ht'
  have h₃ : g t ≤ g (t-d) := hmin h₁
  have h₄ : g t ≤ g (t+d) := hmin h₂
  unfold g at h₃ h₄
  linarith only [h₃,h₄,hmid,mul_pos hc' (sq_pos_of_pos hd)]

theorem compare {p x y : D} (s : MetricSegment p x)
    (hm : ∀ t ∈ Ioo (0:ℝ) 1, Mid (s.f t) y)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (1-u) * dist p y^2 + u * dist x y^2 - u*(1-u)*dist x p^2 ≤ dist (s.f u) y^2 := by
  let f (t : ℝ) := dist (s.f t) y^2 -
    ((1-t) * dist p y^2 + t * dist x y^2 - t*(1-t)*dist x p^2)
  have hc : ContinuousOn f (Icc 0 1) := by
    intro t ht
    unfold f
    have hs := s.cont t ht
    have hcp : Continuous (fun t : ℝ =>
        (1-t) * dist p y^2 + t * dist x y^2 - t*(1-t)*dist x p^2) := by fun_prop
    exact ((hs.dist continuousWithinAt_const).pow _).sub hcp.continuousWithinAt
  apply sub_nonneg.mp
  refine nonneg f hc (by simp [f,s.start]) (by simp [f,s.finish]) ?_ hu
  intro t ht
  obtain ⟨δ,hδ,hd⟩ := hm t ht
  have hn : Tendsto (fun d : ℝ => d * dist x p) (𝓝[>] 0) (𝓝 0) := by
    have hc' : Continuous (fun d : ℝ => d * dist x p) := by fun_prop
    simpa [ContinuousWithinAt] using hc'.continuousAt.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
  obtain ⟨d,⟨hd₀,hd₁⟩,hd₂⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds (lt_min ht.1 (sub_pos.mpr ht.2))).filter_mono nhdsWithin_le_nhds)).and
      (hn.eventually (gt_mem_nhds hδ))).exists
  have hp : 0 < d := hd₀
  obtain ⟨hleft,hright⟩ := lt_min_iff.mp hd₁
  have h₁ : t-d ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have h₂ : t+d ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have ht' := Ioo_subset_Icc_self ht
  have ha : dist (s.f (t-d)) (s.f t) = d * dist x p := by
    rw [s.speed _ h₁ _ ht',show t-d-t = -d by ring,abs_neg,abs_of_pos hp]
  have hb : dist (s.f (t+d)) (s.f t) = d * dist x p := by
    rw [s.speed _ h₂ _ ht',show t+d-t = d by ring,abs_of_pos hp]
  have hab : dist (s.f (t-d)) (s.f (t+d)) = 2 * dist (s.f (t-d)) (s.f t) := by
    rw [s.speed _ h₁ _ h₂,show t-d-(t+d) = -(2*d) by ring,abs_neg,
      abs_of_pos (by positivity),ha,mul_assoc]
  have hi := hd _ _ (ha.trans hb.symm) hab (ha.trans_lt hd₂)
  rw [ha] at hi
  refine ⟨d,hp,h₁,h₂,?_⟩
  unfold f
  linarith only [hi]

end Chord
end Betti
