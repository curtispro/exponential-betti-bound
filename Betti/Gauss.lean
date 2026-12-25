import Betti.Projection

/-! # Euclidean probability law and translation estimates -/
noncomputable section
namespace Betti
open Real MeasureTheory
open scoped RealInnerProductSpace

structure Gauss (n : ℕ) where
  μ : Measure (Tangent n)
  prob : IsProbabilityMeasure μ
  second : Integrable (fun g => ‖g‖ ^ 2) μ
  budget : (∫ g, ‖g‖ ^ 2 ∂μ) ≤ (n:ℝ)
  linear : ∀ x : Tangent n, Integrable (fun g => ⟪g,x⟫) μ
  centered : ∀ x : Tangent n, (∫ g, ⟪g,x⟫ ∂μ) = 0
  symm : ∀ f : Tangent n → ℝ, Integrable f μ →
    Integrable (fun x => f (-x)) μ ∧ (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ
  shift : ∀ (S : Set (Tangent n)), MeasurableSet S → ∀ w : Tangent n,
    exp (-‖w‖^2) * (μ.real S)^2 ≤ μ.real {g | g - w ∈ S}

end Betti
