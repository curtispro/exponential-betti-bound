import Betti.Toponogov
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Shortest segments and connectivity of balls

In the compact case a point minimizing distance to the endpoint on a given
sphere is realized. Almost shortest smooth paths show that its distance
has the required value. Compactness then realizes a whole minimizing segment
from the finite-point constraints.
-/
noncomputable section
open Set Filter Metric Bundle Manifold
open scoped Topology ENNReal
namespace Betti

variable {M : Type*} [MetricSpace M]

section Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [riem : IsRiemannianManifold I M]
include riem

theorem exists_on_sphere (p x : M) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {r : ℝ} (hr : dist x p < r) :
    ∃ z ∈ sphere p (t * dist x p), dist z p + dist z x < r := by
  have hr' : 0 < r := dist_nonneg.trans_lt hr
  have hd : riemannianEDist I p x < ENNReal.ofReal r := by
    rw [← IsRiemannianManifold.out, edist_dist, dist_comm, ENNReal.ofReal_lt_ofReal_iff hr']
    exact hr
  obtain ⟨γ,hp,hx,hγ,hl⟩ := exists_lt_of_riemannianEDist_lt hd
  have hf : ContinuousOn (fun a => dist (γ a) p) (Icc (0:ℝ) 1) :=
    fun i hi => (hγ.continuousOn i hi).dist continuousWithinAt_const
  have he : t * dist x p ∈ Icc (dist (γ 0) p) (dist (γ 1) p) := by
    rw [hp,hx,dist_self]
    exact ⟨mul_nonneg ht.1 dist_nonneg,mul_le_of_le_one_left dist_nonneg ht.2⟩
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc zero_le_one hf he
  refine ⟨γ a,ha',?_⟩
  have h1 := riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc le_rfl ha.2)) hp rfl ha.1
  have h2 := riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc ha.1 le_rfl)) rfl hx ha.2
  have h := add_le_add h1 h2
  rw [pathELength_add ha.1 ha.2, ← IsRiemannianManifold.out, ← IsRiemannianManifold.out,
    edist_dist,edist_dist,dist_comm p,← ENNReal.ofReal_add dist_nonneg dist_nonneg] at h
  exact (ENNReal.ofReal_lt_ofReal_iff hr').mp (h.trans_lt hl)

theorem hasSegments_of_riemannian [CompactSpace M] : HasSegments M := by
  intro p x t ht
  obtain ⟨y,hy,_⟩ := exists_on_sphere I p x ht (lt_add_one _)
  have hc : IsCompact (sphere p (t*dist x p)) := isClosed_sphere.isCompact
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn ⟨y,hy⟩
    (show Continuous (fun u => dist u x) by fun_prop).continuousOn
  refine ⟨z,hz,?_⟩
  rw [mem_sphere] at hz
  apply le_antisymm
  · by_contra! h
    obtain ⟨w,hw,h'⟩ := exists_on_sphere I p x ht
      (show dist x p < dist z p + dist z x by linarith)
    rw [mem_sphere] at hw
    have he : dist z x ≤ dist w x := hmin hw
    linarith only [he,hw,hz,h']
  · linarith only [dist_triangle x z p,dist_comm x z,hz]

end Riemannian

open scoped unitInterval

namespace HasSegments
variable {p x : M}
def Divisible (p x : M) : Prop :=
  ∀ z, dist z p + dist x z = dist x p →
    ∀ t ∈ Icc (0:ℝ) 1, ∃ w, AtFraction z x w t

variable (hs : Divisible p x)

include hs in
theorem advance {z : M} {s t : I} (h : AtFraction p x z s) (hlt : s < t) :
    ∃ w, AtFraction p x w t ∧ dist w z = ((t:ℝ)-s) * dist x p := by
  have hlt' : (s : ℝ) < t := hlt
  have h1 : 0 < 1 - (s:ℝ) := sub_pos.mpr (hlt'.trans_le t.2.2)
  let a : ℝ := ((t:ℝ)-s)/(1-(s:ℝ))
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hlt'.le) h1.le,
    (div_le_one h1).mpr (by linarith only [t.2.2])⟩
  obtain ⟨w,hw,hw'⟩ := hs z (by linarith only [dist_comm x z,h.1,h.2]) a ha
  have he : a * (1-(s:ℝ)) = (t:ℝ)-s := div_mul_cancel₀ _ h1.ne'
  rw [dist_comm x z,h.2,← mul_assoc,he] at hw
  rw [dist_comm x z,h.2,← mul_assoc,sub_mul,he] at hw'
  refine ⟨w,⟨?_,by linarith only [hw']⟩,hw⟩
  apply le_antisymm
  · linarith only [dist_triangle w z p,hw,h.1]
  · linarith only [dist_triangle x w p,dist_comm x w,hw']

def FiniteSegment (p x : M) (S : Finset I) (f : I → M) : Prop :=
  ∀ s ∈ S, AtFraction p x (f s) s ∧
    ∀ t ∈ S, dist (f s) (f t) ≤ dist x p * dist s t

include hs in
theorem finite (S : Finset I) : ∃ f, FiniteSegment p x S f := by
  classical
  induction S using Finset.induction_on_max with
  | h0 => exact ⟨fun _ => p,by simp [FiniteSegment]⟩
  | step t S hlt ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨w,hw,he⟩ : ∃ w, AtFraction p x w t ∧
        ∀ u ∈ S, dist w (f u) ≤ dist x p * dist t u := by
      rcases S.eq_empty_or_nonempty with e|e
      · obtain ⟨w,hw⟩ := hs p (by simp) t t.2
        exact ⟨w,hw,by simp [e]⟩
      let s := S.max' e
      have hsm : s ∈ S := S.max'_mem e
      obtain ⟨w,hw,hd⟩ := advance hs (hf s hsm).1 (hlt s hsm)
      refine ⟨w,hw,fun u hu => ?_⟩
      have hus : (u:ℝ) ≤ s := S.le_max' u hu
      have hut : (u:ℝ) ≤ t := (hlt u hu).le
      have hsu := (hf s hsm).2 u hu
      rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hus)] at hsu
      rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hut)]
      linarith only [dist_triangle w (f s) (f u),hd,hsu]
    let g : I → M := Function.update f t w
    have gt : g t = w := Function.update_self _ _ _
    have gu (u : I) (hu : u ∈ S) : g u = f u :=
      Function.update_of_ne (hlt _ hu).ne _ _
    refine ⟨g,fun s hsm => ?_⟩
    rcases Finset.mem_insert.mp hsm with rfl|hs'
    · rw [gt]
      refine ⟨hw,fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp [gt]
      rw [gu u hu]
      exact he u hu
    rw [gu s hs']
    refine ⟨(hf s hs').1,fun u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl|hu
    · rw [gt,dist_comm,dist_comm s u]
      exact he s hs'
    rw [gu u hu]
    exact (hf s hs').2 u hu

include hs in
theorem geodesicOn (hk : IsCompact (closedBall p (dist x p))) :
    ∃ f : I → M, f 0 = p ∧ f 1 = x ∧
      ∀ s t : I, dist (f s) (f t) = |(s:ℝ)-t| * dist x p := by
  classical
  let K := closedBall p (dist x p)
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let F : Finset I → Set (I → K) := fun S => {f | FiniteSegment p x S (fun t => f t)}
  have hd : Directed (· ⊇ ·) F := by
    have mono (S T : Finset I) (h : S ⊆ T) : F T ⊆ F S :=
      fun _ hf s hsm => ⟨(hf s (h hsm)).1, fun t ht => (hf s (h hsm)).2 t (h ht)⟩
    exact fun S T => ⟨S ∪ T,mono S _ Finset.subset_union_left,mono T _ Finset.subset_union_right⟩
  have hn (S : Finset I) : (F S).Nonempty := by
    obtain ⟨f,hf⟩ := finite hs S
    let g : I → M := fun t => if t ∈ S then f t else p
    have hg (t : I) : g t ∈ K := by
      unfold g
      split
      · rename_i ht
        exact mem_closedBall.mpr (((hf t ht).1.1).trans_le
          (mul_le_of_le_one_left dist_nonneg t.2.2))
      · exact mem_closedBall_self dist_nonneg
    refine ⟨fun t => ⟨g t,hg t⟩,fun t ht => ?_⟩
    dsimp only [g]
    rw [if_pos ht]
    exact ⟨(hf t ht).1,fun u hu => by rw [if_pos hu]; exact (hf t ht).2 u hu⟩
  have hc (S : Finset I) : IsClosed (F S) := by
    simp only [F,FiniteSegment,AtFraction,setOf_forall,setOf_and]
    refine isClosed_iInter fun s => isClosed_iInter fun _ =>
      IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · apply isClosed_eq <;> fun_prop
    · apply isClosed_eq <;> fun_prop
    · refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
      apply isClosed_le <;> fun_prop
  obtain ⟨f₀,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hd hn
    (fun S => (hc S).isCompact) hc
  let f : I → M := fun t => f₀ t
  have he (S : Finset I) : FiniteSegment p x S f := mem_iInter.mp hf S
  have ht (s : I) := (he {s} s (by simp)).1
  have h0 : f 0 = p := dist_eq_zero.mp (by simpa using (ht 0).1)
  have h1 : f 1 = x := dist_eq_zero.mp (by simpa using (ht 1).2)
  refine ⟨f,h0,h1,fun s t => le_antisymm ?_ ?_⟩
  · rw [mul_comm, ← Real.dist_eq, ← Subtype.dist_eq]
    exact (he {s,t} s (by simp)).2 t (by simp)
  have h := abs_dist_sub_le (f s) (f t) p
  rw [(ht s).1,(ht t).1,← sub_mul,abs_mul,abs_of_nonneg dist_nonneg] at h
  exact h

variable [CompactSpace M] (seg : HasSegments M)
include seg

theorem geodesic (p x : M) :
    ∃ γ : Path p x, ∀ s : I, AtFraction p x (γ s) s := by
  obtain ⟨f,h0,h1,hf⟩ := geodesicOn (p:=p) (x:=x) (fun z _ => seg z x)
    isClosed_closedBall.isCompact
  have hl : LipschitzWith ⟨dist x p,dist_nonneg⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hf,Subtype.dist_eq,Real.dist_eq,mul_comm]
    exact le_rfl
  refine ⟨⟨⟨f,hl.continuous⟩,h0,h1⟩,fun s => ?_⟩
  have h₀ := hf s 0
  have h₁ := hf s 1
  rw [h0,show ((0:I):ℝ) = 0 by rfl,sub_zero,abs_of_nonneg s.2.1] at h₀
  rw [h1,show ((1:I):ℝ) = 1 by rfl,abs_of_nonpos (sub_nonpos.mpr s.2.2),neg_sub] at h₁
  exact ⟨h₀,h₁⟩

theorem ball_connected (p : M) (r : ℝ) (hr : 0 < r) : IsPathConnected (ball p r) := by
  refine ⟨p,mem_ball_self hr,fun x hx => ?_⟩
  obtain ⟨γ,hγ⟩ := seg.geodesic p x
  refine ⟨γ,fun t => mem_ball.mpr ?_⟩
  rw [(hγ t).1]
  exact (mul_le_of_le_one_left dist_nonneg t.2.2).trans_lt (mem_ball.mp hx)

end HasSegments
end Betti
