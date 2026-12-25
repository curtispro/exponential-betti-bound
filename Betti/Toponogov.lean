import Betti.Hinge
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# From triangle comparison to the logarithms used in the proof

We use the squared-distance formulation of triangle comparison with a
Euclidean model triangle. Applying it twice compares points at a common
fraction along the two legs. Sending the fraction to zero in a normal
chart gives the hinge inequality, including for endpoints beyond the chart.
The chosen logarithms agree with chart coordinates inside the chart.
-/
noncomputable section

open Set Filter Metric
open scoped Topology
namespace Betti

variable {M : Type*} [MetricSpace M] {n : ℕ}

/-- A point at fraction `t` along a shortest segment. -/
def AtFraction (p x z : M) (t : ℝ) : Prop :=
  dist z p = t * dist x p ∧ dist z x = (1-t) * dist x p

/-- The point on a side of a triangle is at least as far from the opposite
vertex as its counterpart in the Euclidean triangle. -/
def TriangleComparison (M : Type*) [MetricSpace M] : Prop :=
  ∀ p x y z : M, ∀ t ∈ Icc (0:ℝ) 1, AtFraction p x z t →
    (1-t) * dist y p ^ 2 + t * dist x y ^ 2 - t*(1-t)*dist x p ^ 2 ≤ dist z y ^ 2

/-- Metric properties of normal coordinates with orthonormal frame.
The infinitesimal limit is taken only along straight rays in the chart. -/
structure NormalChart (p : M) (n : ℕ) where
  chart : OpenPartialHomeomorph M (Tangent n)
  source : p ∈ chart.source
  center : chart p = 0
  radial : ∀ x ∈ chart.source, ‖chart x‖ = dist x p
  segment : ∀ x ∈ chart.source, ∀ t ∈ Icc (0:ℝ) 1,
    AtFraction p x (chart.symm (t • chart x)) t
  tangent : ∀ v w : Tangent n, Tendsto
    (fun t : ℝ => dist (chart.symm (t • v)) (chart.symm (t • w)) / t)
    (𝓝[>] 0) (𝓝 ‖v-w‖)

def NormalCoordinates (n : ℕ) (M : Type*) [MetricSpace M] : Prop :=
  ∀ p : M, Nonempty (NormalChart p n)

/-- Construction of a point at each prescribed fraction of the distance. -/
def HasSegments (M : Type*) [MetricSpace M] : Prop :=
  ∀ p x : M, ∀ t ∈ Icc (0:ℝ) 1, ∃ z, AtFraction p x z t

def NormalCoordinates.charted (h : NormalCoordinates n M) : ChartedSpace (Tangent n) M where
  atlas := range fun p => (h p).some.chart
  chartAt p := (h p).some.chart
  mem_chart_source p := (h p).some.source
  chart_mem_atlas p := ⟨p,rfl⟩

theorem TriangleComparison.two_legs (h : TriangleComparison M) {p x y z w : M}
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : AtFraction p x z t) (hw : AtFraction p y w t) :
    t * dist x y ≤ dist z w := by
  have h₁ := h p x y z t ht hz
  have h₂ := h p y z w t ht hw
  rw [hz.1, dist_comm y z, dist_comm w z] at h₂
  apply le_of_sq_le_sq _ dist_nonneg
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ ht.1]

namespace NormalChart

variable {p : M} (N : NormalChart p n)

theorem subsegment {x z u : M} {a b : ℝ} (h : AtFraction p x z a)
    (g : AtFraction p z u b) : AtFraction p x u (b*a) := by
  refine ⟨by rw [g.1,h.1,mul_assoc],?_⟩
  have g₁ := g.1
  have g₂ := g.2
  rw [h.1] at g₁ g₂
  apply le_antisymm
  · linarith only [dist_triangle u z x,h.2,g₂]
  · linarith only [dist_triangle x u p,dist_comm x u,g₁]

theorem short_point (seg : HasSegments M) (x : M) :
    ∃ a : ℝ, 0 < a ∧ ∃ z ∈ N.chart.source, AtFraction p x z a ∧
      (x ∈ N.chart.source → a = 1 ∧ z = x) := by
  by_cases hx : x ∈ N.chart.source
  · exact ⟨1,zero_lt_one,x,hx,by simp [AtFraction],fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (N.chart.open_source.mem_nhds N.source)
  have ht : Tendsto (fun a : ℝ => a * dist x p) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun a : ℝ => a * dist x p) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousAt.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
  obtain ⟨a,⟨ha,ha'⟩,ha''⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).and
      (ht.eventually (gt_mem_nhds hr))).exists
  obtain ⟨z,hz⟩ := seg p x a ⟨(show 0 < a from ha).le,ha'.le⟩
  exact ⟨a,ha,z,hr' (mem_ball.mpr (hz.1.trans_lt ha'')),hz,fun h => (hx h).elim⟩

theorem lift (seg : HasSegments M) (x : M) :
    ∃ v : Tangent n, ‖v‖ = dist x p ∧
      (x ∈ N.chart.source → v = N.chart x) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, AtFraction p x (N.chart.symm (t • v)) t := by
  obtain ⟨a,ha,z,hz,hseg,hx⟩ := N.short_point seg x
  refine ⟨a⁻¹ • N.chart z,?_,?_,?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, N.radial z hz, hseg.1,
      inv_mul_cancel_left₀ ha.ne']
  · intro h
    rw [(hx h).1,(hx h).2,inv_one,one_smul]
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with t ht ht'
  have ht₀ : 0 < t := ht
  have ht₁ : t * a⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one ha).mpr ht'.le
  have h := subsegment hseg (N.segment z hz (t*a⁻¹) ⟨by positivity,ht₁⟩)
  rw [mul_smul,mul_assoc,inv_mul_cancel₀ ha.ne',mul_one] at h
  exact h

end NormalChart

theorem hingeComparison_of_triangle (h : TriangleComparison M) (seg : HasSegments M)
    (charts : NormalCoordinates n M) : HingeComparison n M := by
  intro p
  let N := (charts p).some
  choose v hv hv' he using N.lift seg
  refine ⟨⟨v,hv,?_,?_⟩⟩
  · intro x y
    apply ge_of_tendsto (N.tangent (v x) (v y))
    filter_upwards [he x,he y,eventually_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t hx hy ht ht'
    rw [le_div_iff₀ (show 0 < t from ht),mul_comm]
    exact h.two_legs ⟨(show 0 < t from ht).le,ht'.le⟩ hx hy
  have h₀ := N.chart.map_source N.source
  rw [N.center] at h₀
  intro w δ hδ
  have he : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t • w) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousAt.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
  filter_upwards [eventually_mem_nhdsWithin,
    he.eventually (N.chart.open_target.mem_nhds h₀)] with t ht hw
  have ht' : 0 < t := ht
  refine ⟨N.chart.symm (t • w), ?_⟩
  rw [hv' _ (N.chart.map_target hw), N.chart.right_inv hw, sub_self, norm_zero,
    norm_smul, Real.norm_of_nonneg ht'.le]
  exact ⟨(mul_pos ht' hδ).le,le_rfl⟩

end Betti
