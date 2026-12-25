import Betti.InfinitesimalUpper
import Betti.InfinitesimalLower

/-! # First-order Euclidean coordinates for Riemannian manifolds

At the center of the chart we adjust its coordinates using an orthonormal
basis of the actual tangent metric. The two path-length estimates hold
uniformly for all pairs in a sufficiently small ball.
-/
open Bundle Manifold Metric
noncomputable section
namespace Betti
set_option maxHeartbeats 800000

private def modelIso {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Tangent n ≃ₗ[ℝ] V) : V ≃ₗᵢ[ℝ] Tangent n := by
  letI : FiniteDimensional ℝ V := Module.Finite.of_surjective L.toLinearMap L.surjective
  have h : Module.finrank ℝ V = n := L.finrank_eq.symm.trans finrank_euclideanSpace_fin
  exact ((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr

open Infinitesimal

/-- The only regularity used here is continuous differentiability of the
atlas and continuity of the Riemannian metric in the tangent bundle. -/
theorem infinitesimal_of_riemannian {n : ℕ} {M : Type*} [MetricSpace M]
    [ChartedSpace (Tangent n) M] [IsManifold 𝓘(ℝ,Tangent n) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,Tangent n) x)]
    [IsContinuousRiemannianBundle (Tangent n) (fun x : M => TangentSpace 𝓘(ℝ,Tangent n) x)]
    [IsRiemannianManifold 𝓘(ℝ,Tangent n) M] : Infinitesimal n M := by
  intro p
  let e := chartAt (Tangent n) p
  let L := frame (Tangent n) p
  let J := modelIso (V := TangentSpace 𝓘(ℝ,Tangent n) p) (n := n) L.toLinearEquiv
  let w := J (L (e p))
  let f := e.transHomeomorph (L.toHomeomorph.trans
    (J.toHomeomorph.trans (Homeomorph.subRight w)))
  have h (x : M) : f x = J (L (e x)) - w := rfl
  refine ⟨f,mem_chart_source _ _,by rw [h]; exact sub_self _,?_⟩
  intro ε hε
  have hr : 1 < 1+ε := by linarith
  obtain ⟨δ,hδ,hd⟩ := lower (E := Tangent n) p hr
  obtain ⟨σ,hσ,hs⟩ := upper (E := Tangent n) p hr
  refine ⟨min δ σ,lt_min hδ hσ,?_⟩
  intro x hx y hy
  have h₁ := hd x (ball_subset_ball (min_le_left _ _) hx)
    y (ball_subset_ball (min_le_left _ _) hy)
  have h₂ := hs x (ball_subset_ball (min_le_right _ _) hx)
    y (ball_subset_ball (min_le_right _ _) hy)
  rw [h,h,dist_sub_right,J.isometry.dist_eq]
  change dist (L (e x)) (L (e y)) ≤ (1+ε) * dist x y at h₁
  change dist x y ≤ (1+ε) * dist (L (e x)) (L (e y)) at h₂
  rw [abs_le]
  refine ⟨?_,by linarith⟩
  rcases le_total (dist (L (e x)) (L (e y))) (dist x y) with hle|hle
  · linarith [mul_le_mul_of_nonneg_left hle hε.le]
  · linarith [mul_nonneg hε.le (dist_nonneg (x := x) (y := y))]

end Betti
