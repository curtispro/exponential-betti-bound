import Betti.ArmEnergy
import Betti.ArmDescent

/-!
# Moving the midpoint in a hinge

Let p be the midpoint of xy and z close to x. The previous length scale
gives triangle comparison in the thin triangle pxz. A short arm towards y
then forces the vectors from p to z and y to be nearly opposite. Descent
for the sum of the squared distances to z and y then gives a point
through which to bound the distance from z to y.
-/
noncomputable section
open Set Metric
open scoped RealInnerProductSpace
namespace Betti.Chord
variable {D : Type*} [MetricSpace D] {n : ℕ} {p x y z o : D} {B R r a : ℝ}

def vec (c : LocalChart p n) (a : ℝ) (s : MetricSegment p x) :=
  a⁻¹ • c.v (s.f a)

theorem Good.thin (h : Good o B R) (c : LocalChart p n)
    (ha : 0 < a) (ha' : a ≤ 1) (s : MetricSegment p x) (t : MetricSegment p z)
    (hs : a * dist x p < c.rad) (ht : a * dist z p < c.rad)
    (hb : dist p o + dist x p + dist z x < B)
    (hb' : dist p o + dist z p + 2 * (a * dist x p) < B)
    (hR : dist x p + dist z x < R) (hR' : dist z p + a * dist x p < R) :
    dist x z ≤ ‖vec c a s - vec c a t‖ := by
  have hi : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,ha'⟩
  have hx := h.rev s z hb hR hi
  have hy := h.cmp t (s.f a) (by rwa [s.radial hi]) (by rwa [s.radial hi]) hi
  rw [dist_comm p (s.f a),s.radial hi,dist_comm z _,dist_comm (t.f a) _] at hy
  rw [dist_comm p z] at hx
  unfold vec
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,le_inv_mul_iff₀ ha]
  refine le_trans ?_ (c.upper _ (mem_ball.mpr ((s.radial hi).trans_lt hs))
    _ (mem_ball.mpr ((t.radial hi).trans_lt ht)))
  apply le_of_sq_le_sq _ dist_nonneg
  linarith only [hy,mul_le_mul_of_nonneg_left hx ha.le]

theorem Arm.opposite {c : LocalChart p n} (ha : 0 < a) (ha' : a ≤ 1)
    (t : MetricSegment p y) {w : Tangent n} (hw : Arm c r z w)
    (hv : Arm c r y (vec c a t)) (ht : a * dist y p < r)
    (hd : dist z x ≤ dist x p) (hx : dist x p = dist y p) (he : dist x y = 2 * dist x p) :
    a * ‖w + vec c a t‖^2 ≤ 10 * dist x p * dist z x := by
  let v := vec c a t
  have hn : ‖v‖ = dist x p := hv.1.trans hx.symm
  have hi : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,ha'⟩
  have hsmall : t.f a ∈ ball p r := mem_ball.mpr ((t.radial hi).trans_lt ht)
  have hy := t.speed 1 ⟨zero_le_one,le_rfl⟩ a hi
  rw [t.finish,abs_of_nonneg (sub_nonneg.mpr ha'),← hx] at hy
  have hlow : dist x p + a * dist x p - dist z x ≤ ‖w - a • v‖ := by
    have hh : c.v (t.f a) = a • v := (smul_inv_smul₀ ha.ne' _).symm
    rw [← hh]
    refine le_trans ?_ (hw.2 _ hsmall)
    linarith only [dist_triangle x z (t.f a),dist_triangle x (t.f a) y,
      dist_comm x z,dist_comm (t.f a) y,hy,he]
  have hsq := pow_le_pow_left₀
    (show 0 ≤ dist x p + a * dist x p - dist z x by
      linarith only [hd,mul_nonneg ha.le (dist_nonneg (x:=x) (y:=p))]) hlow 2
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg ha.le,real_inner_smul_right,hn] at hsq
  have hhi := pow_le_pow_left₀ (norm_nonneg w) (hw.1.trans_le (dist_triangle z x p)) 2
  have h₁ := mul_le_mul_of_nonneg_right hd (dist_nonneg (x:=z) (y:=x))
  have h₂ := mul_le_mul_of_nonneg_right ha'
    (mul_nonneg (dist_nonneg (x:=x) (y:=p)) (dist_nonneg (x:=z) (y:=x)))
  change a * ‖w+v‖^2 ≤ _
  rw [norm_add_sq_real,hn]
  linarith only [hsq,hhi,mul_le_mul_of_nonneg_left hhi ha.le,h₂,
    mul_le_mul_of_nonneg_left h₁ ha.le,
    mul_nonneg (dist_nonneg (x:=x) (y:=p)) (dist_nonneg (x:=z) (y:=x))]

theorem Arm.join {c : LocalChart p n} {w v : Tangent n} (hw : Arm c r z w)
    (hv : Arm c r y v) (h : Good o B R) (reg : Region o B n) (hs : ‖w+v‖ < r)
    (hbz : dist p o + dist z p + 3*r < B) (hrz : dist z p + r < R)
    (hby : dist p o + dist y p + 3*r < B) (hry : dist y p + r < R) :
    dist z y ≤ ‖w-v‖ := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hs
  have hc : IsCompact (closedBall p (‖w+v‖/2)) := by
    apply reg.compact.of_isClosed_subset isClosed_closedBall
    intro k hk
    exact mem_closedBall.mpr (by
      linarith only [hbz,hr,hs,dist_triangle k p o,mem_closedBall.mp hk,
        dist_nonneg (x:=z) (y:=p)])
  have hm (k : D) : dist z y^2/2 ≤ energy z y k := by
    have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle z k y) 2
    rw [dist_comm k y] at ht
    unfold energy
    linarith only [ht,sq_nonneg (dist z k - dist y k)]
  have hh : dist z y^2/2 ≤ energy z y p - ‖w+v‖^2/2 := by
    refine descent (energy z y) (by unfold energy; fun_prop) hm (norm_nonneg _) hc
      (hw.improve hv hr) ?_
    intro k hk
    let c' := reg.chart k
    let t := min c'.rad (r/4)
    have ht : 0 < t := lt_min c'.pos (by positivity)
    have ht' : t ≤ c'.rad := min_le_left _ _
    have hsmall : t ≤ r/4 := min_le_right _ _
    have hko := dist_triangle k p o
    have hkp := dist_comm k p
    have hyk := dist_triangle y p k
    have hzk := dist_triangle z p k
    obtain ⟨w',hw'⟩ := h.arm_exists reg c' ht ht' z (by linarith) (by linarith)
    obtain ⟨v',hv'⟩ := h.arm_exists reg c' ht ht' y (by linarith) (by linarith)
    obtain ⟨s⟩ := reg.seg k p (by linarith [dist_nonneg (x:=z) (y:=p)])
    rw [hkp]
    exact ⟨‖w'+v'‖,norm_nonneg _,hw'.growth hv' ht ht' h s (by linarith)
      (by linarith) (by linarith) (by linarith),hw'.improve hv' ht⟩
  unfold energy at hh
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,hw.1,hv.1] at hh
  rw [norm_sub_sq_real,hw.1,hv.1]
  linarith only [hh]

theorem Good.bridge (h : Good o B R) (reg : Region o B n)
    (c : LocalChart p n) (hx : dist x p = dist y p) (he : dist x y = 2 * dist x p)
    (hr : 0 < r) (hr' : r ≤ c.rad) (hb : dist p o + dist x p + 4*r < B)
    (hR : dist x p + 2*r < R) (ha : 0 < a) (ha' : a ≤ 1)
    (hs : a * (dist x p + r) < r)
    (hd : dist z x ≤ dist x p) (hd' : dist z x < r)
    (hz : 10 * dist x p * dist z x < a * r^2) :
    dist z y^2 ≤ 2*dist z p^2 + 2*dist x p^2 - dist z x^2 := by
  have hzp := dist_triangle z x p
  obtain ⟨s⟩ := reg.seg p x (by linarith)
  obtain ⟨t⟩ := reg.seg p y (by linarith)
  obtain ⟨f⟩ := reg.seg p z (by linarith)
  have hs' : a * dist x p < r := by linarith only [hs,mul_pos ha hr]
  have ht : a * dist y p < r := by rwa [← hx]
  have hf : a * dist z p < r := lt_trans
    (mul_lt_mul_of_pos_left (by linarith only [hzp,hd']) ha) hs
  have hu : Arm c r x (vec c a s) := h.arm c ha ha' s hr'
    (hs'.trans_le hr') (by linarith) (by linarith)
  have hv : Arm c r y (vec c a t) := h.arm c ha ha' t hr'
    (ht.trans_le hr') (by linarith) (by linarith)
  have hw : Arm c r z (vec c a f) := h.arm c ha ha' f hr'
    (hf.trans_le hr') (by linarith) (by linarith)
  have hop := Arm.opposite ha ha' t hu hv ht
    (show dist x x ≤ dist x p by simp) hx he
  rw [dist_self,mul_zero] at hop
  have hopp : vec c a s + vec c a t = 0 := by
    apply norm_eq_zero.mp
    refine le_antisymm ?_ (norm_nonneg _)
    apply le_of_sq_le_sq _ le_rfl
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact nonpos_of_mul_nonpos_right hop ha
  have hh : dist x z ≤ ‖vec c a s - vec c a f‖ := h.thin c ha ha' s f
    (hs'.trans_le hr') (hf.trans_le hr') (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [eq_neg_of_add_eq_zero_left hopp, show -vec c a t - vec c a f = -(vec c a f + vec c a t) by abel, norm_neg,dist_comm] at hh
  have hn : ‖vec c a f + vec c a t‖ < r := by
    apply lt_of_pow_lt_pow_left₀ 2 hr.le
    exact lt_of_mul_lt_mul_left
      ((Arm.opposite ha ha' t hw hv ht hd hx he).trans_lt hz) ha.le
  have h₁ := pow_le_pow_left₀ dist_nonneg (hw.join hv h reg hn (by linarith) (by linarith)
    (by linarith) (by linarith)) 2
  have h₂ := pow_le_pow_left₀ dist_nonneg hh 2
  rw [norm_sub_sq_real,hw.1,hv.1] at h₁
  rw [norm_add_sq_real,hw.1,hv.1] at h₂
  rw [← hx] at h₁ h₂
  linarith only [h₁,h₂]

end Betti.Chord
