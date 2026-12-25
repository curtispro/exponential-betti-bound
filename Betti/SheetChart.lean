import Betti.ShortCover
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Convex

/-! # Uniform uniqueness of short path classes on compact subsets of a ball

On a chart whose inverse maps a Euclidean ball into the prescribed open
set, straight-line interpolation of coordinate paths fixes both endpoints.
Compactness supplies a uniform radius.
-/
noncomputable section
namespace Betti
open Set Metric Filter
open scoped Topology unitInterval
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Tangent n) M]
include n

private theorem homotopy_window {U : Set M} (ho : IsOpen U) {p : M} (hp : p ∈ U) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
      ∀ y z : U, ∀ γ η : Path y z, (∀ t, (γ t).val ∈ V) →
        (∀ t, (η t).val ∈ V) → γ.Homotopic η := by
  let e := chartAt (Tangent n) p
  have he : p ∈ e.source := mem_chart_source _ p
  have hn : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e p) :=
    inter_mem (e.open_target.mem_nhds (e.map_source he))
      ((e.symm.continuousAt (e.map_source he)).preimage_mem_nhds
        (ho.mem_nhds (by rw [e.left_inv he]; exact hp)))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  let V := e.source ∩ e ⁻¹' ball (e p) r
  have hv : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  refine ⟨V,hv,⟨he,mem_ball_self hr⟩,?_⟩
  intro y z γ η hγ hη
  let L : I × I → Tangent n := fun q =>
    (1 - (q.1:ℝ)) • e (γ q.2).val + (q.1:ℝ) • e (η q.2).val
  have hl (q : I × I) : L q ∈ e.target ∩ e.symm ⁻¹' U :=
    hs (convex_ball (e p) r (hγ q.2).2 (hη q.2).2 (sub_nonneg.mpr q.1.2.2)
      q.1.2.1 (by ring))
  have hc (γ : Path y z) (hγ : ∀ t, (γ t).val ∈ V) :
      Continuous (fun q : I × I => e (γ q.2).val) :=
    e.continuousOn.comp_continuous (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))
      (fun q => (hγ q.2).1)
  have hL : Continuous L :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hc γ hγ)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hc η hη))
  let H : C(I × I,U) := ⟨fun q => ⟨e.symm (L q),(hl q).2⟩,
    (e.symm.continuousOn.comp_continuous hL (fun q => (hl q).1)).subtype_mk _⟩
  refine ⟨⟨⟨H,?_,?_⟩,?_⟩⟩
  · intro t
    apply Subtype.ext
    change e.symm (L (0,t)) = (γ t).val
    simp [L,e.left_inv (hγ t).1]
  · intro t
    apply Subtype.ext
    change e.symm (L (1,t)) = (η t).val
    simp [L,e.left_inv (hη t).1]
  · intro u t ht
    apply Subtype.ext
    change e.symm (L (u,t)) = (γ t).val
    have heq : η t = γ t := by
      rcases ht with rfl | ht
      · rw [γ.source,η.source]
      · rw [Set.mem_singleton_iff] at ht
        rw [ht,γ.target,η.target]
    dsimp only [L]
    rw [heq,← add_smul,sub_add_cancel,one_smul,e.left_inv (hγ t).1]

variable [CompactSpace M]

theorem small_homotopies (a : M) (R s : ℝ) (hs : s < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y z : ball a R, dist y.val a ≤ s →
      ∀ γ η : Path y z, (∀ t, dist (γ t) y ≤ δ) →
      (∀ t, dist (η t) y ≤ δ) → γ.Homotopic η := by
  have h (p : closedBall a s) :=
    homotopy_window (n := n) isOpen_ball (closedBall_subset_ball hs p.property)
  choose V ho hp hV using h
  have hc : closedBall a s ⊆ ⋃ i, V i :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hp ⟨x,hx⟩⟩
  obtain ⟨r,hr,hw⟩ := lebesgue_number_lemma_of_metric isClosed_closedBall.isCompact ho hc
  refine ⟨r/2,by positivity,?_⟩
  intro y z hy γ η hγ hη
  obtain ⟨i,hi⟩ := hw y.val (mem_closedBall.mpr hy)
  exact hV i y z γ η
    (fun t => hi (mem_ball.mpr (lt_of_le_of_lt (hγ t) (by linarith))))
    (fun t => hi (mem_ball.mpr (lt_of_le_of_lt (hη t) (by linarith))))

end Betti
