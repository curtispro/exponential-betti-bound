import Betti.SheetOrbit

/-! The required short cover exists for compact geodesic manifolds. -/
noncomputable section
namespace Betti
open CategoryTheory Metric Set Sheet
open scoped unitInterval FundamentalGroupoid
attribute [local instance] Path.Homotopic.setoid
universe u
variable {M : Type u} [MetricSpace M] [CompactSpace M] {n : ℕ}
  [ch : ChartedSpace (Tangent n) M]

include ch in
theorem shortCover_of_segments (seg : HasSegments M) : ShortCover M := by
  intro a r hr
  let x : ball a r := ⟨a,mem_ball_self hr⟩
  let h := ballStep a hr
  let o := emb h x
  let X := ↥(ball a (8*r))
  have hc : 0 < 16*r := by positivity
  have hd : ∀ y z : X, dist y z ≤ 16*r := by
    intro y z
    rw [Subtype.dist_eq]
    linarith only [mem_ball.mp y.property,mem_ball.mp z.property,dist_triangle y.val a z.val,
      dist_comm a z.val]
  have sm : ∀ y : X, ∃ δ : ℝ, 0 < δ ∧ ∀ γ η : Path y y, (∀ t, dist (γ t) y ≤ δ) →
      (∀ t, dist (η t) y ≤ δ) → γ.Homotopic η := by
    intro y
    obtain ⟨δ,hδ,hh⟩ := small_homotopies (n := n) a _ _ (mem_ball.mp y.property)
    exact ⟨δ,hδ,hh y y le_rfl⟩
  letI := Sheet.metric o hc hd sm
  let P := fun p : Sheet o => p.tip.val
  have hu : UniformProjection P a r :=
    uniform_proj (n := n) seg hr (run_dist hc hd sm) (tip_dist hc hd sm) (run_lt hc hd sm)
  have hl : ∀ p q : Sheet o, dist (P p) (P q) ≤ dist p q := tip_dist hc hd sm
  have cs := coverSegments a r hr P hu hl (Sheet.approxMid o hc hd sm)
  refine ⟨Sheet o,inferInstance,orbit,P,orbit_inj,?_,fun _ => rfl,?_,hl,?_,?_,?_⟩
  · intro g k
    have ht := act_dist hc hd sm g (orbit 1) (orbit (g⁻¹*k))
    rw [orbit_mul,orbit_mul,mul_one,mul_inv_cancel_left] at ht
    exact ht.symm
  · intro z
    obtain ⟨δ,hδ,he⟩ := hu _ (mem_ball.mp z.tip.property)
    exact ⟨δ,hδ,he z le_rfl⟩
  · exact (cs (orbit 1) (7*r) (by change dist a a + _ < _; rw [dist_self]; linarith)).1
  · intro p q hq
    exact (cs p _ hq).2 q (mem_closedBall.mpr le_rfl)
  · intro g
    let v : Path.Homotopic.Quotient x x := g.inv
    obtain ⟨γ,hγ⟩ := Quotient.exists_rep v
    let η := γ.map (emb h).continuous
    have e : (incπ h x g).inv = cls η := by
      change Path.Homotopic.Quotient.mapFn v (emb h) = _
      rw [← hγ]
      rfl
    change JoinedIn _ (orbit (x := o) 1) (⟨o,(incπ h x g).inv⟩ : Sheet o)
    rw [e]
    exact Sheet.joined (n := n) seg (run_dist hc hd sm) (tip_dist hc hd sm) hr rfl η
      (fun t => mem_ball.mp (γ t).property)

end Betti
