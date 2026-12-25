import Betti.ComparisonBound
import Betti.Infinitesimal
import Betti.FullTangent

/-!
# A universal exponential bound on second Betti numbers

The lower sectional curvature bound is stated in its metric triangle
comparison form. No choice of exponential chart, covering space, finite
homology basis, or distribution appears among the hypotheses. We include
finite dimensionality explicitly because Lean's finrank alone does not
distinguish dimension zero from infinite dimension.
-/
noncomputable section
namespace Betti
open Bundle Manifold
universe u

theorem hinge_of_infinitesimal {n : ℕ} {M : Type*} [MetricSpace M]
    (charts : Infinitesimal n M) (seg : HasSegments M) (cmp : TriangleComparison M) :
    HingeComparison n M := by
  intro p
  obtain ⟨v,rad,hinge⟩ := tangent_log charts seg cmp p
  exact ⟨⟨v,rad,hinge,full_tangent charts p v rad hinge⟩⟩

/-- An explicit constant for any field, with curvature in comparison form. -/
theorem exponential_b2 (K : Type u) [Field K] {n : ℕ} {M : Type u}
    [MetricSpace M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Tangent n) M]
    [IsManifold 𝓘(ℝ,Tangent n) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,Tangent n) x)]
    [IsContinuousRiemannianBundle (Tangent n) (fun x : M => TangentSpace 𝓘(ℝ,Tangent n) x)]
    [IsRiemannianManifold 𝓘(ℝ,Tangent n) M]
    (curvature : TriangleComparison M) :
    FiniteDimensional K (H₂ K M) ∧
      (Module.finrank K (H₂ K M) : ℝ) ≤ Real.exp (10^14) ^ n := by
  have seg := hasSegments_of_riemannian (M := M) 𝓘(ℝ,Tangent n)
  exact bound_of_hinges K seg (hinge_of_infinitesimal
    (infinitesimal_of_riemannian (n := n)) seg curvature)

/-- The quantifier on C precedes the choices of dimension, field and space. -/
theorem theoremA :
    ∃ C : ℝ, 1 < C ∧ ∀ (n : ℕ) (K : Type u) [Field K] (M : Type u)
      [MetricSpace M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Tangent n) M]
      [IsManifold 𝓘(ℝ,Tangent n) 1 M]
      [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,Tangent n) x)]
      [IsContinuousRiemannianBundle (Tangent n) (fun x : M => TangentSpace 𝓘(ℝ,Tangent n) x)]
      [IsRiemannianManifold 𝓘(ℝ,Tangent n) M],
      TriangleComparison M → FiniteDimensional K (H₂ K M) ∧
        (Module.finrank K (H₂ K M) : ℝ) ≤ C ^ n := by
  refine ⟨base, one_lt_base, ?_⟩
  intro n K _ M _ _ _ _ _ _ _ _ h
  exact exponential_b2 (n := n) K h

open scoped ContDiff

set_option maxHeartbeats 800000 in
/-- The smooth Riemannian case, spelling out the curvature comparison. -/
theorem smooth_b2 (K : Type u) [Field K] {n : ℕ} {M : Type u}
    [MetricSpace M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Tangent n) M]
    [IsManifold 𝓘(ℝ,Tangent n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,Tangent n) x)]
    [smooth : IsContMDiffRiemannianBundle 𝓘(ℝ,Tangent n) ∞ (Tangent n)
      (fun x : M => TangentSpace 𝓘(ℝ,Tangent n) x)]
    [IsRiemannianManifold 𝓘(ℝ,Tangent n) M]
    (curvature : ∀ p x y z : M, ∀ t ∈ Set.Icc (0:ℝ) 1,
      dist z p = t * dist x p → dist z x = (1-t) * dist x p →
      (1-t)*dist y p^2 + t*dist x y^2 - t*(1-t)*dist x p^2 ≤ dist z y^2) :
    FiniteDimensional K (H₂ K M) ∧
      (Module.finrank K (H₂ K M) : ℝ) ≤ Real.exp (10^14) ^ n := by
  letI : IsContinuousRiemannianBundle (Tangent n) (fun x : M => TangentSpace 𝓘(ℝ,Tangent n) x) := by
    obtain ⟨g,hg,he⟩ := smooth.exists_contMDiff
    exact ⟨g,hg.continuous,he⟩
  exact exponential_b2 (n := n) K fun p x y z t ht hz => curvature p x y z t ht hz.1 hz.2

/-- An intrinsic statement using asymptotically Euclidean charts. -/
theorem comparison_b2 (K : Type u) [Field K] {n : ℕ} {M : Type u}
    [MetricSpace M] [CompactSpace M] [Nonempty M] (seg : HasSegments M)
    (curvature : TriangleComparison M) (charts : Infinitesimal n M) :
    FiniteDimensional K (H₂ K M) ∧
      (Module.finrank K (H₂ K M) : ℝ) ≤ Real.exp (10^14) ^ n := by
  have hc := hinge_of_infinitesimal charts seg curvature
  choose e he _h0 _hd using charts
  letI : ChartedSpace (Tangent n) M := {
    atlas := Set.range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := fun p => ⟨p,rfl⟩ }
  exact bound_of_hinges K seg hc

end Betti
