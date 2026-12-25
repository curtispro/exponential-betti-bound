import Betti.AlmostOnto
import Betti.TangentLimit

/-! An expanding choice of radial logarithms has full infinitesimal image.
Compose the rescaled logarithm with a contracted inverse chart and apply
approximate surjectivity on a fixed closed Euclidean ball. -/
noncomputable section
namespace Betti
open Set Metric Function Filter
open scoped Topology
variable {M : Type*} [MetricSpace M] {n : ℕ}

theorem full_tangent (charts : Infinitesimal n M) (p : M) (v : M → Tangent n)
    (rad : ∀ x, ‖v x‖ = dist x p) (hinge : ∀ x y, dist x y ≤ ‖v x - v y‖)
    (w : Tangent n) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ u : M, ‖v u - t • w‖ ≤ t * δ ∧ ‖v u‖ ≤ t * ‖w‖ := by
  let S := closedBall (0 : Tangent n) ‖w‖
  have hw (z : Tangent n) : z ∈ S ↔ ‖z‖ ≤ ‖w‖ := by simp [S]
  obtain ⟨η,hη,onto⟩ := almost_onto (show IsCompact S from isCompact_closedBall _ _) hδ
  let ε := min (1/2) (η / (4 * (‖w‖+1)))
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : 0 < 1 - ε := by linarith [show ε ≤ 1/2 from min_le_left _ _]
  have he₂ : ε * (4 * (‖w‖+1)) ≤ η :=
    (le_div_iff₀ (by positivity : 0 < 4 * (‖w‖+1))).mp (min_le_right _ _)
  obtain ⟨e,hep,h0,he'⟩ := charts p
  obtain ⟨ρ,hρ,hr⟩ := he' ε he
  have h₀ : (0 : Tangent n) ∈ e.target := h0 ▸ e.map_source hep
  have hpre : e.target ∩ e.symm ⁻¹' ball p ρ ∈ 𝓝 (0 : Tangent n) := by
    refine inter_mem (e.open_target.mem_nhds h₀) ((e.symm.continuousAt h₀).preimage_mem_nhds ?_)
    rw [← h0,e.left_inv hep]
    exact ball_mem_nhds _ hρ
  obtain ⟨r,hR,hr'⟩ := Metric.mem_nhds_iff.mp hpre
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (1-ε) * ‖w‖ < r := by
    have ht : Tendsto (fun t : ℝ => t * (1-ε) * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt] using ((continuous_id.mul continuous_const).mul continuous_const :
        Continuous (fun t : ℝ => t * (1-ε) * ‖w‖)).continuousWithinAt (s := Ioi 0) (x := 0)
    exact ht.eventually (gt_mem_nhds hR)
  filter_upwards [hsmall,self_mem_nhdsWithin] with t ht hpos
  have ht₀ : 0 < t := hpos
  let u := fun z => e.symm ((t * (1-ε)) • z)
  let F := fun z => t⁻¹ • v (u z)
  have hub (z : Tangent n) (hz : z ∈ S) :
      e (u z) = (t * (1-ε)) • z ∧ u z ∈ ball p ρ := by
    have hb : (t * (1-ε)) • z ∈ ball (0 : Tangent n) r := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((hw z).mp hz) (by positivity)).trans_lt ht
    exact ⟨e.right_inv (hr' hb).1,(hr' hb).2⟩
  have hs (z : Tangent n) : t • F z = v (u z) := smul_inv_smul₀ ht₀.ne' _
  have hF : MapsTo F S S := by
    intro z hz
    obtain ⟨heq,hz'⟩ := hub z hz
    have h := (abs_le.mp (hr _ hz' _ (mem_ball_self hρ))).1
    rw [heq,h0,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),← rad,← hs,
      norm_smul,Real.norm_of_nonneg ht₀.le] at h
    apply (hw _).mpr
    refine le_trans ?_ ((hw z).mp hz)
    apply le_of_mul_le_mul_left _ (mul_pos ht₀ he₁)
    linarith only [h]
  have bound (z : Tangent n) (hz : z ∈ S) (y : Tangent n) (hy : y ∈ S) :
      dist z y ≤ 2 * ‖w‖ := by
    have h := dist_triangle z 0 y
    rw [dist_zero_right,dist_zero_left] at h
    linarith only [h,(hw z).mp hz,(hw y).mp hy]
  have hsep (z : Tangent n) (hz : z ∈ S) (y : Tangent n) (hy : y ∈ S) :
      dist z y ≤ dist (F z) (F y) + η := by
    have h := (abs_le.mp (hr _ (hub z hz).2 _ (hub y hy).2)).2
    have hh := hinge (u z) (u y)
    rw [(hub z hz).1,(hub y hy).1, dist_eq_norm,← smul_sub,norm_smul,
      Real.norm_of_nonneg (by positivity),← dist_eq_norm] at h
    rw [← hs,← hs,← smul_sub,norm_smul,Real.norm_of_nonneg ht₀.le,← dist_eq_norm] at hh
    have hg : (1-ε)*dist z y ≤ dist (F z) (F y) + ε * dist (F z) (F y) := by
      apply le_of_mul_le_mul_left _ ht₀
      linarith only [h,hh,mul_le_mul_of_nonneg_left hh he.le]
    linarith only [hg,he₂,he,mul_le_mul_of_nonneg_left (bound z hz y hy) he.le,
      mul_le_mul_of_nonneg_left (bound _ (hF hz) _ (hF hy)) he.le]
  obtain ⟨z,hz,hd⟩ := onto F hF hsep w ((hw _).mpr le_rfl)
  refine ⟨u z,?_,?_⟩
  · rw [← hs,← smul_sub,norm_smul,Real.norm_of_nonneg ht₀.le,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hd ht₀.le
  · rw [← hs,norm_smul,Real.norm_of_nonneg ht₀.le]
    exact mul_le_mul_of_nonneg_left ((hw _).mp (hF hz)) ht₀.le
end Betti
