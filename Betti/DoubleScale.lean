import Betti.Bridge

/-!
# Globalizing the local midpoint inequality on the interior

We double the comparison distance while preserving a fixed allowance for
the distance to the boundary. At a midpoint, the thin-triangle estimate
reduces the desired inequality to the one at half the distance.
-/
noncomputable section
open Set Metric
namespace Betti.Chord
variable {D : Type*} [MetricSpace D] {n : ℕ} {p x y o : D} {B R : ℝ}

theorem Region.midpoint (reg : Region o B n) (x y : D)
    (hb : min (dist x o) (dist y o) + dist x y < B) :
    ∃ p, dist x p = dist y p ∧ dist x y = 2 * dist x p ∧ dist p o + dist x p < B := by
  have aux (x y : D) (h : dist x o + dist x y < B) :
      ∃ p, dist x p = dist y p ∧ dist x y = 2 * dist x p ∧ dist p o + dist x p < B := by
    obtain ⟨s⟩ := reg.seg x y (by rwa [dist_comm y x])
    have ht : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
    have he := s.radial ht
    have he' := s.speed 1 ⟨zero_le_one,le_rfl⟩ _ ht
    rw [s.finish,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1-1/2),dist_comm y x] at he'
    rw [dist_comm _ x,dist_comm y x] at he
    exact ⟨s.f (1/2), by linarith,by linarith,by linarith [dist_triangle_left (s.f (1/2)) o x]⟩
  rcases le_total (dist x o) (dist y o) with h|h
  · rw [min_eq_left h] at hb
    exact aux x y hb
  rw [min_eq_right h,dist_comm x y] at hb
  obtain ⟨p,h₁,h₂,h₃⟩ := aux y x hb
  exact ⟨p,h₁.symm,by rwa [dist_comm,h₁.symm],by rwa [← h₁]⟩

theorem Good.double (h : Good o B R) (reg : Region o B n) : Good o B (2*R) := by
  intro x y hb hR
  by_cases hxy : dist x y < R
  · exact h x y hb hxy
  obtain ⟨p,hx,he,hp⟩ := reg.midpoint x y hb
  have hd : 0 < dist x p := by linarith only [hR,hxy,he]
  have hs : dist x p < R := by linarith only [hR,he]
  obtain ⟨δ,hδ,hm⟩ := h x p
    (by linarith only [hp,min_le_right (dist x o) (dist p o)]) hs
  let c := reg.chart p
  let r := min c.rad (min ((B - (dist p o + dist x p))/8) ((R - dist x p)/4))
  have hr : 0 < r := lt_min c.pos (lt_min (by linarith) (by linarith))
  have hr' : r ≤ c.rad := min_le_left _ _
  have hb' : dist p o + dist x p + 4*r < B := by
    have h' : r ≤ (B - (dist p o + dist x p))/8 := min_le_of_right_le (min_le_left _ _)
    linarith only [hp,h']
  have hR' : dist x p + 2*r < R := by
    have h' : r ≤ (R - dist x p)/4 := min_le_of_right_le (min_le_right _ _)
    linarith only [hs,h']
  obtain ⟨a,ha,ha',ha''⟩ := tiny hr (dist x p + r)
  refine ⟨min δ (min (dist x p) (min r (a*r^2/(10*dist x p)))),by positivity,?_⟩
  intro z w hzw hzw' ht
  simp only [lt_min_iff] at ht
  have hz : 10 * dist x p * dist z x < a*r^2 := by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp ht.2.2.2
  have hh := h.bridge reg c hx he hr hr' hb' hR' ha ha' ha'' ht.2.1.le ht.2.2.1 hz
  have hh' := h.bridge reg c hx he hr hr' hb' hR' ha ha' ha'' (z := w)
    (by rw [← hzw]; exact ht.2.1.le) (by rw [← hzw]; exact ht.2.2.1) (by rwa [← hzw])
  rw [← hzw] at hh'
  rw [he]
  linarith only [hh,hh',hm _ _ hzw hzw' ht.1]

end Betti.Chord
