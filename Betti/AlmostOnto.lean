import Betti.InfinitesimalBase
import Mathlib.Data.Fintype.Pigeonhole

/-! Uniform approximate surjectivity for nearly noncontracting self-maps
of a compact metric space. Continuity is unnecessary. -/
noncomputable section
namespace Betti
open Metric Set Function
variable {E : Type*} [MetricSpace E]

theorem almost_onto {S : Set E} (hs : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ f : E → E, MapsTo f S S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist (f x) (f y) + η) →
      ∀ x ∈ S, ∃ y ∈ S, dist (f y) x ≤ ε := by
  classical
  obtain ⟨B,_,hB,hc⟩ := hs.finite_cover_balls (show 0 < ε/4 by positivity)
  letI := hB.fintype
  let m := Fintype.card B
  let η := ε / (2*((m:ℝ)+1))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,fun f hf hd x hx => ?_⟩
  have ha (i : ℕ) {y : E} (hy : y ∈ S) :
      dist x y ≤ dist (f^[i] x) (f^[i] y) + (i:ℝ)*η := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,iterate_succ_apply',iterate_succ_apply']
      linarith only [ih, hd _ (hf.iterate i hx) _ (hf.iterate i hy)]
  have hb (i : Fin (m+1)) : ∃ y : B, dist (f^[i.val] x) y.val < ε/4 := by
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (hc (hf.iterate i.val hx))
    exact ⟨⟨y,hy⟩,mem_ball.mp h⟩
  choose g hg using hb
  have aux (i j : Fin (m+1)) (hij : i < j) (heq : g i = g j) :
      ∃ y ∈ S, dist (f y) x ≤ ε := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (show i.val < j.val from hij)
    have h1 := hg i
    have h2 := hg j
    rw [heq] at h1
    have h3 : dist (f^[i.val] x) (f^[j.val] x) ≤ ε/2 := by
      linarith only [h1,h2,dist_triangle_right (f^[i.val] x) (f^[j.val] x) (g j).val]
    rw [hk,Nat.add_assoc,iterate_add_apply,iterate_succ_apply' f k] at h3
    have hi : (i.val:ℝ)*η ≤ ε/2 := by
      have hi' : (i.val:ℝ) ≤ m + (1:ℝ) := by exact_mod_cast i.isLt.le
      apply le_trans (mul_le_mul_of_nonneg_right hi' hη.le)
      unfold η
      field_simp
      linarith
    refine ⟨f^[k] x, hf.iterate k hx, ?_⟩
    rw [dist_comm]
    linarith only [ha i.val (hf (hf.iterate k hx)),hi,h3]
  obtain ⟨i,j,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self m)
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux _ _ h heq
  · exact aux _ _ h heq.symm

end Betti
