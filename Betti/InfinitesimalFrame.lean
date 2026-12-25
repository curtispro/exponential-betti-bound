import Betti.InfinitesimalBase

/-! # Infinitesimal estimates on the derivative of a coordinate chart

We measure coordinate vectors in the metric at the fixed center of the
chart. Continuity of the Riemannian bundle then bounds the derivative of
the chart and its inverse by any prescribed factor larger than one.
-/
open Bundle Bornology Set MeasureTheory Manifold Filter Metric
open scoped ENNReal ContDiff Topology NNReal
noncomputable section
namespace Betti.Infinitesimal
set_option maxHeartbeats 600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [IsManifold 𝓘(ℝ, E) 1 M]
  [bc : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

def frame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [MetricSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (p : M) : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) p :=
  ((trivializationAt E (fun x : M => TangentSpace 𝓘(ℝ, E) x) p).continuousLinearEquivAt ℝ p
    (FiberBundle.mem_baseSet_trivializationAt' p)).symm

include bc

theorem forward (p : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 p, y ∈ (chartAt E p).source ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) y,
        ‖frame E p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) y v)‖ ≤ r * ‖v‖ := by
  have h := eventually_norm_symmL_trivializationAt_self_comp_lt E
    (fun x : M => TangentSpace 𝓘(ℝ, E) x) p hr
  filter_upwards [h, chart_source_mem_nhds E p] with y hy h'y
  refine ⟨h'y, fun v => ?_⟩
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt h'y]
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right hy.le (norm_nonneg v))

theorem backward_base (p : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 p, ∀ v : E, ‖(trivializationAt E (fun x : M => TangentSpace 𝓘(ℝ, E) x) p).symmL ℝ y v‖
      ≤ r * ‖frame E p v‖ := by
  have h := eventually_norm_symmL_trivializationAt_comp_self_lt E
    (fun x : M => TangentSpace 𝓘(ℝ, E) x) p hr
  filter_upwards [h] with y hy
  intro v
  have H := (ContinuousLinearMap.le_opNorm _ (frame E p v)).trans
    (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))
  rw [ContinuousLinearMap.comp_apply,
    ← Trivialization.coe_continuousLinearEquivAt_eq _ (FiberBundle.mem_baseSet_trivializationAt' p)]
    at H
  unfold frame at H
  rwa [ContinuousLinearEquiv.apply_symm_apply] at H

theorem backward (p : M) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, E) p p), z ∈ (extChartAt 𝓘(ℝ, E) p).target ∧
      ∀ v : E, ‖mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z v‖ ≤
        r * ‖frame E p v‖ := by
  have h : ContinuousAt (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p) :=
    continuousAt_extChartAt_symm _
  have h' : (extChartAt 𝓘(ℝ, E) p).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) p p) := by
    exact extChartAt_target_mem_nhds p
  have h₀ := backward_base (E := E) p hr
  rw [show 𝓝 p = 𝓝 ((extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p)) by simp] at h₀
  filter_upwards [h',h.preimage_mem_nhds h₀] with z hz hy
  refine ⟨hz,fun v => ?_⟩
  have hx : (extChartAt 𝓘(ℝ, E) p).symm z ∈ (chartAt E p).source :=
    by simpa using (extChartAt 𝓘(ℝ, E) p).map_target hz
  have he := hy v
  rw [TangentBundle.symmL_trivializationAt hx, (extChartAt 𝓘(ℝ, E) p).right_inv hz] at he
  simpa using he

end Betti.Infinitesimal
