import Betti.Hinge
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! # Coordinates that asymptotically preserve distances at a point -/
namespace Betti
open Metric
def Infinitesimal (n : ℕ) (M : Type*) [MetricSpace M] : Prop :=
  ∀ p : M, ∃ e : OpenPartialHomeomorph M (Tangent n), p ∈ e.source ∧ e p = 0 ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball p δ, ∀ y ∈ ball p δ,
      |dist (e x) (e y) - dist x y| ≤ ε * dist x y
end Betti
