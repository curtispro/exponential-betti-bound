import Betti.InfinitesimalBase
import Betti.Toponogov

/-!
# A common tangent logarithm by compactness

Subdivide every segment at the same fraction, then rescale chart coordinates.
Only a first-order metric approximation in the chart is needed. A single
ultrafilter selects simultaneous limits for all endpoints, so every pairwise
inequality survives the limit.
-/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Betti

variable {M : Type*} [MetricSpace M] {n : ℕ}

private theorem eps_bound {a b c : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε*c) : a ≤ b := by
  have hc : Continuous (fun ε : ℝ => b + ε*c) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => b + ε*c) (𝓝[>] 0) (𝓝 b) := by
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => h ε hε)

theorem tangent_log (charts : Infinitesimal n M) (seg : HasSegments M)
    (cmp : TriangleComparison M) (p : M) :
    ∃ v : M → Tangent n, (∀ x, ‖v x‖ = dist x p) ∧
      (∀ x y, dist x y ≤ ‖v x - v y‖) := by
  classical
  obtain ⟨e,_,h0,he⟩ := charts p
  have hex (x : M) (t : ℝ) : ∃ z, t ∈ Icc (0:ℝ) 1 → AtFraction p x z t := by
    by_cases h : t ∈ Icc (0:ℝ) 1
    · obtain ⟨z,hz⟩ := seg p x t h
      exact ⟨z,fun _ => hz⟩
    exact ⟨p,fun ht => (h ht).elim⟩
  choose f hf using hex
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  let F : Filter ℝ := ↑U
  haveI : F.NeBot := by unfold F; infer_instance
  have hF : F ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have ht : ∀ᶠ t in F, 0 < t ∧ t ≤ 1 := by
    refine Filter.Eventually.filter_mono hF ?_
    exact eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le)
  have near (x : M) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in F, f x t ∈ ball p δ := by
    have hc : Continuous (fun t : ℝ => t * dist x p) := by fun_prop
    have h : Tendsto (fun t : ℝ => t * dist x p) F (𝓝 0) := by
      simpa [ContinuousAt] using (hc.continuousAt (x := 0)).mono_left
        (hF.trans nhdsWithin_le_nhds)
    filter_upwards [ht,h.eventually (gt_mem_nhds hδ)] with t hi hs
    exact mem_ball.mpr ((hf x t ⟨hi.1.le,hi.2⟩).1.trans_lt hs)
  let g (x : M) (t : ℝ) := t⁻¹ • e (f x t)
  have upper (x : M) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ t in F, ‖g x t‖ ≤ dist x p + ε * dist x p := by
    obtain ⟨δ,hδ,h⟩ := he ε hε
    filter_upwards [ht,near x hδ] with t hi hx
    have hh := (abs_le.mp (h _ hx _ (mem_ball_self hδ))).2
    rw [h0,dist_zero_right,(hf x t ⟨hi.1.le,hi.2⟩).1] at hh
    unfold g
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hi.1).le,inv_mul_le_iff₀ hi.1]
    linarith only [hh]
  have lim (x : M) : ∃ z, Tendsto (g x) F (𝓝 z) := by
    let A := closedBall (0 : Tangent n) (dist x p + 1 * dist x p)
    have hA : A ∈ Ultrafilter.map (g x) U := by
      change ∀ᶠ t in F, g x t ∈ A
      exact (upper x zero_lt_one).mono fun t h => by simpa [A,mem_closedBall] using h
    obtain ⟨z,_,hz⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall _ _) _ hA
    rw [Ultrafilter.coe_map] at hz
    exact ⟨z,hz⟩
  choose v hv using lim
  have norm (x : M) : ‖v x‖ ≤ dist x p :=
    eps_bound (c := dist x p) fun _ hε => le_of_tendsto (hv x).norm (upper x hε)
  have lower (x y : M) : dist x y ≤ ‖v x - v y‖ := by
    apply eps_bound (c := dist x p + dist y p)
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := he ε hε
    apply ge_of_tendsto (((hv x).sub (hv y)).norm.add_const (ε * (dist x p + dist y p)))
    filter_upwards [ht,near x hδ,near y hδ] with t hi hx hy
    have hi' : t ∈ Icc (0:ℝ) 1 := ⟨hi.1.le,hi.2⟩
    have h₁ := (abs_le.mp (h _ hx _ hy)).1
    have h₂ := cmp.two_legs hi' (hf x t hi') (hf y t hi')
    have h₃ := dist_triangle (f x t) p (f y t)
    rw [(hf x t hi').1,dist_comm p,(hf y t hi').1] at h₃
    dsimp only [g]
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hi.1).le,← dist_eq_norm]
    apply le_of_mul_le_mul_left _ hi.1
    rw [mul_add,mul_inv_cancel_left₀ hi.1.ne']
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hε.le]
  have hp : v p = 0 := norm_eq_zero.mp (le_antisymm
    ((norm p).trans_eq (dist_self p)) (norm_nonneg _))
  exact ⟨v,fun x => le_antisymm (norm x) (by simpa [hp] using lower x p),lower⟩

end Betti
