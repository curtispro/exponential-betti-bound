import Betti.CoverLoops

/-!
# Local requirements on the metric cover of an enlarged ball

The curve hypothesis is only imposed when the entire closed ball about
the first endpoint with radius equal to the distance between the endpoints
stays below the distance to the boundary. No global completeness of the
cover is required.
-/
noncomputable section
namespace Betti
open Set Metric

universe u
variable {M D : Type u} [MetricSpace M] [MetricSpace D]

structure MetricSegment (p x : D) where
  f : ℝ → D
  start : f 0 = p
  finish : f 1 = x
  speed : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    dist (f s) (f t) = |s-t| * dist x p

/-- A local distance-preserving projection. -/
def LocalProjection (π : D → M) : Prop :=
  ∀ z, ∃ ε : ℝ, 0 < ε ∧
    (∀ x ∈ ball z ε, ∀ y ∈ ball z ε, dist (π x) (π y) = dist x y) ∧
    ball (π z) ε ⊆ π '' ball z ε

def ShortCover (M : Type u) [MetricSpace M] : Prop :=
  ∀ (a : M) (r : ℝ) (hr : 0 < r),
    let h := ballStep a hr
    let x : ball a r := ⟨a, mem_ball_self hr⟩
    let Γ := FundamentalGroup (ball a (8 * r)) (emb h x)
    ∃ (D : Type u) (_ : MetricSpace D) (o : Γ → D) (π : D → M),
      Function.Injective o ∧
      (∀ g k, dist (o 1) (o (g⁻¹ * k)) = dist (o g) (o k)) ∧
      (∀ g, π (o g) = a) ∧
      LocalProjection π ∧
      (∀ x y, dist (π x) (π y) ≤ dist x y) ∧
      IsCompact (closedBall (o 1) (7*r)) ∧
      (∀ p x, dist (π p) a + dist x p < 8*r → Nonempty (MetricSegment p x)) ∧
      (∀ γ : FundamentalGroup (ball a r) x,
        JoinedIn (⋃ g, ball (o g) r) (o 1) (o (incπ h x γ)))

end Betti
