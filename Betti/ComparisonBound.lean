import Betti.Reduction
import Betti.SheetCover
import Betti.Lift
import Betti.Subdivision
import Betti.CoverContraction
import Betti.Sudakov
import Betti.Gaussian

/-! End-to-end version in metric comparison form. -/
noncomputable section
namespace Betti
universe u
variable (K : Type u) [Field K] {M : Type u} [MetricSpace M] [CompactSpace M] [Nonempty M]
  {n : ℕ}

theorem bound_of_hinges [ChartedSpace (Tangent n) M]
    (seg : HasSegments M) (comp : HingeComparison n M) :
    FiniteDimensional K (H₂ K M) ∧ (Module.finrank K (H₂ K M) : ℝ) ≤ base ^ n :=
  reduction comp (liftedBallGeometry_of_cover comp (shortCover_of_segments (n := n) seg))
    (Cech.openCover K (Cech.smallChains K M)) seg.ball_connected (gauss n).some.probe

theorem bound_in_normal_coordinates (seg : HasSegments M) (comp : TriangleComparison M)
    (normal : NormalCoordinates n M) :
    FiniteDimensional K (H₂ K M) ∧
      (Module.finrank K (H₂ K M) : ℝ) ≤ Real.exp (10^14) ^ n := by
  letI := normal.charted
  exact bound_of_hinges K seg (hingeComparison_of_triangle comp seg normal)

end Betti
