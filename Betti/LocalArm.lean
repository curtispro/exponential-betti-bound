import Betti.Chord

/-!
# A hinge with a short arm

The midpoint inequality for distances less than `R` gives a comparison
between an endpoint within that distance and points in a small ball around
the pivot. The chosen long vector need only work with these short arms.
-/
noncomputable section
open Set Filter Metric
open scoped Topology RealInnerProductSpace

namespace Betti.Chord
variable {D : Type*} [MetricSpace D] {n : ℕ} {p x y o : D} {B R : ℝ}

structure LocalChart (p : D) (n : ℕ) where
  rad : ℝ
  pos : 0 < rad
  v : D → Tangent n
  radial : ∀ x ∈ ball p rad, ‖v x‖ = dist x p
  upper : ∀ x ∈ ball p rad, ∀ y ∈ ball p rad, dist x y ≤ ‖v x - v y‖
  onto : ∀ w : Tangent n, ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∃ k ∈ ball p rad, ‖v k - t • w‖ ≤ t*δ ∧ ‖v k‖ ≤ t * ‖w‖

structure Region (o : D) (B : ℝ) (n : ℕ) where
  seg : ∀ p x, dist p o + dist x p < B → Nonempty (MetricSegment p x)
  chart : ∀ p : D, LocalChart p n
  compact : IsCompact (closedBall o B)

def Good (o : D) (B R : ℝ) : Prop :=
  ∀ x y, min (dist x o) (dist y o) + dist x y < B → dist x y < R → Mid x y

theorem Good.cmp (h : Good o B R) (s : MetricSegment p x) (y : D)
    (hb : dist p o + dist x p + 2 * dist y p < B)
    (hr : dist x p + dist y p < R)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (1-u) * dist p y^2 + u * dist x y^2 - u*(1-u)*dist x p^2 ≤ dist (s.f u) y^2 := by
  refine compare s (fun t ht => ?_) hu
  have hl : dist (s.f t) p ≤ dist x p := (s.radial (Ioo_subset_Icc_self ht)).trans_le
    (mul_le_of_le_one_left dist_nonneg ht.2.le)
  have he : dist (s.f t) y ≤ dist x p + dist y p := by
    linarith only [hl,dist_triangle (s.f t) p y,dist_comm p y]
  apply h _ _ _ (he.trans_lt hr)
  linarith only [hb,he,dist_triangle y p o,min_le_right (dist (s.f t) o) (dist y o)]

def Arm (c : LocalChart p n) (R : ℝ) (x : D) (v : Tangent n) : Prop :=
  ‖v‖ = dist x p ∧
    ∀ z ∈ ball p R, dist x z ≤ ‖v - c.v z‖

theorem Good.arm (h : Good o B R) (c : LocalChart p n)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (s : MetricSegment p x)
    {r : ℝ} (hr : r ≤ c.rad) (hs : a * dist x p < c.rad)
    (hb : dist p o + dist x p + 2 * r < B) (hR : dist x p + r < R) :
    Arm c r x (a⁻¹ • c.v (s.f a)) := by
  have hi : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,ha'⟩
  have hf : s.f a ∈ ball p c.rad := mem_ball.mpr ((s.radial hi).trans_lt hs)
  have hn : ‖a⁻¹ • c.v (s.f a)‖ = dist x p := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, c.radial _ hf, s.radial hi,
      inv_mul_cancel_left₀ ha.ne']
  refine ⟨hn,fun z hz => ?_⟩
  have hz' := mem_ball.mp hz
  have hz'' := mem_ball.mpr (hz'.trans_le hr)
  have hl := h.cmp s z (by linarith) (by linarith) hi
  have hh := pow_le_pow_left₀ dist_nonneg (c.upper _ hf _ hz'') 2
  let v := a⁻¹ • c.v (s.f a)
  have he : c.v (s.f a) = a • v := (smul_inv_smul₀ ha.ne' _).symm
  change ‖v‖ = _ at hn
  rw [he,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg ha.le,hn,real_inner_smul_left,
    c.radial _ hz''] at hh
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change _ ≤ ‖v - c.v z‖^2
  rw [norm_sub_sq_real,hn,c.radial _ hz'']
  apply le_of_mul_le_mul_left _ ha
  rw [dist_comm p z] at hl
  linarith only [hh,hl]

theorem Good.two (h : Good o B R) (c : LocalChart p n)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (s : MetricSegment p x) (t : MetricSegment p y)
    (hs : a * dist x p < c.rad) (ht : a * dist y p < c.rad)
    (hb : dist p o + dist x p + 2 * dist y p < B)
    (hb' : dist p o + dist y p + 2 * dist x p < B)
    (hR : dist x p + dist y p < R) :
    dist x y ≤ ‖(a⁻¹ • c.v (s.f a)) - (a⁻¹ • c.v (t.f a))‖ := by
  have hi : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,ha'⟩
  have hx' := (s.radial hi).trans_le (mul_le_of_le_one_left dist_nonneg ha')
  have hx := h.cmp s y hb hR hi
  have hy := h.cmp t (s.f a) (by linarith only [hx',hb']) (by linarith only [hx',hR]) hi
  rw [dist_comm p (s.f a), s.radial hi,dist_comm y _,dist_comm (t.f a) _] at hy
  rw [dist_comm p y] at hx
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le, le_inv_mul_iff₀ ha]
  refine le_trans ?_ (c.upper _ (mem_ball.mpr ((s.radial hi).trans_lt hs))
    _ (mem_ball.mpr ((t.radial hi).trans_lt ht)))
  apply le_of_sq_le_sq _ dist_nonneg
  linarith only [hy,mul_le_mul_of_nonneg_left hx ha.le]

lemma tiny {r : ℝ} (hr : 0 < r) (d : ℝ) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a*d < r := by
  have he : Tendsto (fun a : ℝ => a*d) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => a*d) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)
  obtain ⟨a,⟨ha,ha'⟩,ha''⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).and
      (he.eventually (gt_mem_nhds hr))).exists
  exact ⟨a,ha,ha'.le,ha''⟩

theorem Good.arm_exists (h : Good o B R) (reg : Region o B n) (c : LocalChart p n)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ c.rad) (x : D)
    (hb : dist p o + dist x p + 2*r < B) (hR : dist x p + r < R) :
    ∃ v, Arm c r x v := by
  obtain ⟨a,ha,ha',ha''⟩ := tiny c.pos (dist x p)
  obtain ⟨s⟩ := reg.seg p x (by linarith)
  exact ⟨_,h.arm c ha ha' s hr' ha'' hb hR⟩

end Betti.Chord
