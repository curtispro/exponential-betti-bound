import Betti.ShortCover
import Betti.Segments

/-!
# Compact subballs and minimizing segments in a metric cover

An approximate subdivision property and uniform local isometries over
compact subballs suffice. We extend compactness by fixed small increments
up to any prescribed radius below the distance to the boundary.
-/
noncomputable section
open Set Metric Filter
open scoped Topology unitInterval
namespace Betti
universe u
variable {M D : Type u} [MetricSpace M] [MetricSpace D]

def ApproxMid (D : Type u) [MetricSpace D] (r : ℝ) : Prop :=
  ∀ p x : D, dist x p < 16*r → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε →
    ∃ z, dist z p ≤ t * dist x p + ε ∧ dist z x ≤ (1-t) * dist x p + ε

def UniformProjection (π : D → M) (a : M) (r : ℝ) : Prop :=
  ∀ s : ℝ, s < 8*r → ∃ δ : ℝ, 0 < δ ∧ ∀ z, dist (π z) a ≤ s →
    (∀ x ∈ ball z δ, ∀ y ∈ ball z δ, dist (π x) (π y) = dist x y) ∧
    ball (π z) δ ⊆ π '' ball z δ

namespace CoverSegment
variable {δ r R : ℝ} {π : D → M} {a : M}

theorem small [CompactSpace M] (p : D) (hδ : 0 < δ)
    (h : (∀ x ∈ ball p δ, ∀ y ∈ ball p δ, dist (π x) (π y) = dist x y) ∧
      ball (π p) δ ⊆ π '' ball p δ) :
    IsCompact (closedBall p (δ/2)) := by
  let K := closedBall (π p) (δ/2)
  have hl : ∀ x : K, ∃ z ∈ ball p δ, π z = x.val :=
    fun x => h.2 (closedBall_subset_ball (by linarith : δ/2 < δ) x.2)
  choose f hf he using hl
  have hc : Isometry f := Isometry.of_dist_eq fun x y => by
    rw [← h.1 _ (hf x) _ (hf y),he,he,Subtype.dist_eq]
  have hs : closedBall p (δ/2) ⊆ range f := by
    intro x hx
    have hx' := closedBall_subset_ball (by linarith : δ/2 < δ) hx
    have hx'' : π x ∈ K := by
      apply mem_closedBall.mpr
      rw [h.1 _ hx' _ (mem_ball_self hδ)]
      exact mem_closedBall.mp hx
    refine ⟨⟨π x,hx''⟩,dist_eq_zero.mp ?_⟩
    rw [← h.1 _ (hf _) _ hx',he]
    exact dist_self _
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closedBall.isCompact
  exact (isCompact_range hc.continuous).of_isClosed_subset isClosed_closedBall hs

theorem compact_steps (p : D) (hδ : 0 < δ) (hm : ApproxMid D r) (hR : R < 16*r)
    (hs : ∀ z ∈ closedBall p R, IsCompact (closedBall z (4*δ))) :
    ∀ k : ℕ, IsCompact (closedBall p (min R (((k:ℝ)+1)*δ))) := by
  by_cases h : R < 0
  · intro k
    rw [closedBall_eq_empty.mpr ((min_le_left _ _).trans_lt h)]
    exact isCompact_empty
  have hp := mem_closedBall_self (x := p) (le_of_not_gt h)
  intro k
  induction k with
  | zero =>
    exact (hs p hp).of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall ((min_le_right _ _).trans (by push_cast; linarith)))
  | succ k ih =>
    let K := closedBall p (min R (((k:ℝ)+1)*δ))
    obtain ⟨S,hS⟩ := ih.elim_finite_subcover (fun z : K => ball (z:D) δ)
      (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self hδ⟩)
    have hc := S.finite_toSet.isCompact_biUnion (fun z _ =>
      hs z.val (closedBall_subset_closedBall (min_le_left _ _) z.property))
    refine hc.of_isClosed_subset isClosed_closedBall ?_
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := le_min_iff.mp (mem_closedBall.mp hx)
    push_cast at hx₂
    have hk : 0 ≤ (k:ℝ) * δ := by positivity
    obtain ⟨w,hw,hw'⟩ : ∃ w ∈ K, dist x w ≤ 3*δ := by
      by_cases ht : dist x p ≤ ((k:ℝ)+1)*δ
      · exact ⟨x,mem_closedBall.mpr (le_min hx₁ ht),by rw [dist_self]; positivity⟩
      have hd : 0 < dist x p := by linarith
      have hu : (k:ℝ)*δ / dist x p ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg hk hd.le,(div_le_one hd).mpr (by linarith)⟩
      obtain ⟨w,hw,hw'⟩ := hm p x (hx₁.trans_lt hR) _ hu δ hδ
      rw [div_mul_cancel₀ _ hd.ne'] at hw
      rw [dist_comm w x,sub_mul,div_mul_cancel₀ _ hd.ne'] at hw'
      exact ⟨w,mem_closedBall.mpr (le_min (by linarith) (by linarith)),by linarith⟩
    obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hS hw)
    exact mem_iUnion₂.mpr ⟨z,hz,mem_closedBall.mpr
      (by linarith only [mem_ball.mp hz',hw',dist_triangle x w (z:D)])⟩

theorem compact [CompactSpace M] (a : M) (r : ℝ) (hr : 0 < r) (π : D → M)
    (hp : UniformProjection π a r) (hl : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hm : ApproxMid D r) (p : D) (R : ℝ) (hR : dist (π p) a + R < 8*r) :
    IsCompact (closedBall p R) := by
  obtain ⟨δ,hδ,hs⟩ := hp _ hR
  have he (z : D) (hz : z ∈ closedBall p R) : IsCompact (closedBall z (4*(δ/8))) := by
    have hd : dist (π z) a ≤ dist (π p) a + R := by
      linarith only [dist_triangle (π z) (π p) a,hl z p,mem_closedBall.mp hz]
    rw [show 4*(δ/8) = δ/2 by ring]
    exact small z hδ (hs z hd)
  have hn : 0 < δ/8 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (R/(δ/8))
  have ht := compact_steps p hn hm (by linarith [dist_nonneg (x:=π p) (y:=a)] : R < 16*r) he k
  rwa [min_eq_left (by linarith only [(div_lt_iff₀ hn).mp hk,hδ] : R ≤ ((k:ℝ)+1)*(δ/8))] at ht

theorem exact_mid [CompactSpace M] (a : M) (r : ℝ) (hr : 0 < r) (π : D → M)
    (hp : UniformProjection π a r) (hl : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hm : ApproxMid D r) (p x : D) (hR : dist (π p) a + dist x p < 8*r)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ z, AtFraction p x z t := by
  obtain ⟨s,hs,hs'⟩ := exists_between (show dist x p < 8*r - dist (π p) a by linarith)
  have hc := compact a r hr π hp hl hm p s (by linarith)
  let f (z : D) := max (dist z p - t*dist x p) (dist z x - (1-t)*dist x p)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn
    ⟨x,mem_closedBall.mpr hs.le⟩ hf.continuousOn
  have he : f z ≤ 0 := by
    by_contra! h
    let ε := min (f z / 2) (s - dist x p)
    have hε : 0 < ε := lt_min (by positivity) (sub_pos.mpr hs)
    obtain ⟨w,hw,hw'⟩ := hm p x
      (by linarith [dist_nonneg (x:=π p) (y:=a)]) t ht ε hε
    have hws : w ∈ closedBall p s := mem_closedBall.mpr (by
      linarith only [hw,show ε ≤ s - dist x p from min_le_right _ _,
        mul_le_of_le_one_left (dist_nonneg (x:=x) (y:=p)) ht.2])
    have hwε : f w ≤ ε := max_le (by linarith) (by linarith)
    have hwz : f z ≤ f w := hmin hws
    linarith only [hwz,hwε,show ε ≤ f z / 2 from min_le_left _ _,h]
  obtain ⟨h1,h2⟩ := max_le_iff.mp he
  have ht' : dist x p ≤ dist z x + dist z p := by
    rw [dist_comm z x]
    exact dist_triangle x z p
  exact ⟨z,by constructor <;> linarith only [h1,h2,ht']⟩
end CoverSegment

theorem coverSegments [CompactSpace M] (a : M) (r : ℝ) (hr : 0 < r) (π : D → M)
    (hp : UniformProjection π a r) (hl : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hm : ApproxMid D r) (p : D) (R : ℝ) (hR : dist (π p) a + R < 8*r) :
    IsCompact (closedBall p R) ∧ ∀ x ∈ closedBall p R, Nonempty (MetricSegment p x) := by
  have hc := CoverSegment.compact a r hr π hp hl hm p R hR
  refine ⟨hc,fun x hx => ?_⟩
  have hk := hc.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall (mem_closedBall.mp hx))
  have hs : HasSegments.Divisible p x := by
    intro z hz
    apply CoverSegment.exact_mid a r hr π hp hl hm z x
    linarith only [dist_triangle (π z) (π p) a,hl z p,mem_closedBall.mp hx,hR,hz]
  obtain ⟨f,h0,h1,hf⟩ := HasSegments.geodesicOn hs hk
  let g : ℝ → D := fun s => if hs : s ∈ Icc (0:ℝ) 1 then f ⟨s,hs⟩ else p
  have hg (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : g s = f ⟨s,hs⟩ := dif_pos hs
  refine ⟨⟨g,(hg _ (left_mem_Icc.mpr zero_le_one)).trans h0,
    (hg _ (right_mem_Icc.mpr zero_le_one)).trans h1,fun s hs t ht => ?_⟩⟩
  rw [hg s hs,hg t ht,hf]
end Betti
