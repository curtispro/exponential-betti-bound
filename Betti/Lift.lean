import Betti.LiftLocal

/-! # Hinge comparison at the short translates of a lift -/
noncomputable section
open Set Metric
namespace Betti
universe u
variable {D M : Type u} [MetricSpace D] [MetricSpace M] {n : ℕ}
  {o : D} {B R r : ℝ}

namespace Chord
theorem Good.all (h : Good o B R) (reg : Region o B n) (hR : 0 < R) (S : ℝ) :
    Good o B S := by
  have grow (k : ℕ) : Good o B (((k:ℝ)+1)*R) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      intro x y hb hr
      apply ih.double reg _ _ hb
      rw [Nat.cast_succ] at hr
      linarith only [hr,mul_nonneg (Nat.cast_nonneg k) hR.le]
  obtain ⟨k,hk⟩ := exists_nat_gt (S/R)
  exact fun x y hb hr => grow k x y hb (by linarith only [(div_lt_iff₀ hR).mp hk,hr,hR])

theorem Region.hinge (reg : Region o (7*r) n) (hr : 0 < r)
    (h : Good o (7*r) (4*r)) :
    ∃ v : D → Tangent n,
      (∀ x, dist o x < 2*r → ‖v x‖ = dist o x) ∧
      (∀ x y, dist o x < 2*r → dist o y < 2*r → dist x y ≤ ‖v x - v y‖) := by
  classical
  let c := reg.chart o
  obtain ⟨a,ha,ha',ha''⟩ := tiny c.pos (2*r)
  have hs (x : D) (hx : dist o x < 2*r) : Nonempty (MetricSegment o x) :=
    reg.seg o x (by rw [dist_self,dist_comm x]; linarith)
  let f (x : D) (hx : dist o x < 2*r) := (hs x hx).some
  have hsmall (x : D) (hx : dist o x < 2*r) : a * dist x o < c.rad := by
    rw [dist_comm]
    exact (mul_lt_mul_of_pos_left hx ha).trans ha''
  refine ⟨fun x => if hx : dist o x < 2*r then vec c a (f x hx) else 0,?_,?_⟩
  · intro x hx
    have hi : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,ha'⟩
    have hk := mem_ball.mpr (((f x hx).radial hi).trans_lt (hsmall x hx))
    dsimp only
    rw [dif_pos hx,vec,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
      c.radial _ hk,(f x hx).radial hi,inv_mul_cancel_left₀ ha.ne',dist_comm]
  intro x y hx hy
  dsimp only
  rw [dif_pos hx,dif_pos hy]
  refine h.two c ha ha' (f x hx) (f y hy) (hsmall x hx) (hsmall y hy) ?_ ?_ ?_
  all_goals linarith only [hx,hy,hr,dist_self o,dist_comm x o,dist_comm y o]

end Chord

theorem liftedBallGeometry_of_cover (comp : HingeComparison n M) (cover : ShortCover M) :
    LiftedBallGeometry M n := by
  intro a r hr h x Γ
  obtain ⟨D,inst,o,π,ho,he,ha,hp,hl,hc,seg,join⟩ := cover a r hr
  let reg : Chord.Region (o 1) (7*r) n :=
    { chart := fun p => (hp.localChart comp p).some
      compact := hc
      seg := fun p z hz => seg p z (by
        have hπ := hl p (o 1)
        rw [ha] at hπ
        linarith) }
  obtain ⟨R,hR,hgood⟩ := hp.seed comp hc
  obtain ⟨v,hv,hv'⟩ := reg.hinge hr (hgood.all reg hR _)
  exact ⟨D,inst,o,v ∘ o,ho,he,hp.fiber_finite o ho a ha hc (by linarith),
    fun g => hv (o g),fun g k => hv' (o g) (o k),join⟩

end Betti
