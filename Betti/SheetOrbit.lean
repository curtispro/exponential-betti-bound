import Betti.SheetLocal

/-! The orbit of the initial lift, with the left-invariant metric and
lifting of every loop contained in the smaller ball. -/
noncomputable section
namespace Betti.Sheet
open CategoryTheory Metric Set
open scoped unitInterval FundamentalGroupoid
attribute [local instance] Path.Homotopic.setoid
universe u
variable {X : Type u} [MetricSpace X] {x : X}

def orbit (g : FundamentalGroup X x) : Sheet x := ⟨x,g.inv⟩

theorem orbit_inj : Function.Injective (orbit (x := x)) := by
  intro g k h
  apply inv_injective
  apply Iso.ext
  exact eq_of_heq (Sheet.mk.inj h).2

theorem orbit_onto {p : Sheet x} (h : p.tip = x) : ∃ g, orbit g = p := by
  obtain ⟨y,path⟩ := p
  change y = x at h
  subst y
  exact ⟨(asIso path).symm,rfl⟩

theorem orbit_mul (g k : FundamentalGroup X x) : act g (orbit k) = orbit (g*k) := rfl

variable {M : Type u} [MetricSpace M] [CompactSpace M] {n : ℕ}
  [ch : ChartedSpace (Tangent n) M] {a : M} {r : ℝ} {o : ball a (8*r)}
  [MetricSpace (Sheet o)] (seg : HasSegments M)
  (rd : ∀ {p q : Sheet o} {d : ℝ}, Run p q d → dist p q ≤ d)
  (td : ∀ p q : Sheet o, dist p.tip q.tip ≤ dist p q)

include seg ch rd td in
theorem joined (hr : 0 < r) (ho : o.val = a) (γ : Path o o)
    (hg : ∀ t, dist (γ t).val a < r) :
    JoinedIn (⋃ g, ball (orbit (x := o) g) r) (orbit 1) ⟨o,cls γ⟩ := by
  obtain ⟨f,h0,h1,ht,h⟩ := lift_path γ (𝟙 (FundamentalGroupoid.mk o))
  rw [Category.id_comp] at h1
  obtain ⟨δ,hδ,hl⟩ := link_distance (n := n) seg rd td r (by linarith)
  have hf : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro t ε hε
    obtain ⟨η,hη,hh⟩ := Metric.continuous_iff.mp γ.continuous t (min ε δ) (lt_min hε hδ)
    refine ⟨η,hη,fun s hs => ?_⟩
    have hlink : Link (f t) (f s) δ := by
      apply h
      intro u
      exact (hh _ ((part_le _ _ _).trans_lt (by rwa [dist_comm]))).le.trans (min_le_right _ _)
    rw [dist_comm,hl _ _ (by rw [ht]; exact (hg t).le) hlink,ht,ht,dist_comm]
    exact (hh _ hs).trans_le (min_le_left _ _)
  refine ⟨⟨⟨f,hf⟩,h0,h1⟩,fun t => ?_⟩
  have htp : dist (f t).tip.val a < r := by rw [ht]; exact hg t
  have hh : dist (f t).tip o < r := by rw [Subtype.dist_eq,ho]; exact htp
  obtain ⟨q,hq,hq'⟩ := run_to seg (f t) o (by linarith)
  obtain ⟨g,rfl⟩ := orbit_onto hq
  exact mem_iUnion.mpr ⟨g,mem_ball.mpr ((rd hq').trans_lt hh)⟩

end Betti.Sheet
