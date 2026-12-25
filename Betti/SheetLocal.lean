import Betti.SheetMetric
import Betti.SheetPath
import Betti.SheetChart

/-! Small links in a single chart determine the endpoint uniquely.
Consequently the projection is a uniform local isometry on compact subballs. -/
noncomputable section
namespace Betti.Sheet
open CategoryTheory Metric Set
open scoped unitInterval FundamentalGroupoid
attribute [local instance] Path.Homotopic.setoid
universe u
variable {X : Type u} [MetricSpace X] {x : X}

theorem link_unique {p q q' : Sheet x} {d : ℝ} (h : Link p q d) (h' : Link p q' d)
    (ht : q.tip = q'.tip) (hs : ∀ γ η : Path p.tip q.tip, (∀ t, dist (γ t) p.tip ≤ d) →
      (∀ t, dist (η t) p.tip ≤ d) → γ.Homotopic η) : q = q' := by
  rcases q with ⟨y,v⟩
  rcases q' with ⟨z,w⟩
  change y = z at ht
  subst z
  obtain ⟨γ,hγ,eγ⟩ := h
  obtain ⟨η,hη,eη⟩ := h'
  have he : cls γ = cls η := Quotient.sound (hs γ η hγ hη)
  change p.path ≫ cls γ = v at eγ
  change p.path ≫ cls η = w at eη
  rw [← eγ,← eη,he]

variable {M : Type u} [MetricSpace M] [CompactSpace M] {n : ℕ} [ch : ChartedSpace (Tangent n) M]
  {a : M} {R : ℝ} {x₀ : ball a R} [MetricSpace (Sheet x₀)]
  (seg : HasSegments M) (runD : ∀ {p q : Sheet x₀} {d : ℝ}, Run p q d → dist p q ≤ d)
  (tipD : ∀ p q : Sheet x₀, dist p.tip q.tip ≤ dist p q)

include ch seg runD tipD in
theorem link_distance (s : ℝ) (hs : s < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : Sheet x₀, dist p.tip.val a ≤ s → Link p q δ →
      dist p q = dist p.tip q.tip := by
  obtain ⟨ε,hε,h⟩ := small_homotopies (n := n) a R s hs
  let δ := min ε ((R-s)/2)
  refine ⟨δ,lt_min hε (by linarith),fun p q hp hl => ?_⟩
  have hd := hl.dist
  obtain ⟨q',hq',hr⟩ := run_to seg p q.tip (by linarith [show δ ≤ (R-s)/2 from min_le_right _ _])
  have he := link_unique (hl.mono (show δ ≤ ε from min_le_left _ _))
    (hr.link.mono (hd.trans (min_le_left _ _))) hq'.symm (h _ _ hp)
  subst q'
  exact le_antisymm (runD hr) (tipD p q)

variable {r : ℝ} {o : ball a (8*r)} [MetricSpace (Sheet o)]
include ch seg in
theorem uniform_proj (hr : 0 < r)
    (rd : ∀ {p q : Sheet o} {d : ℝ}, Run p q d → dist p q ≤ d)
    (td : ∀ p q : Sheet o, dist p.tip q.tip ≤ dist p q)
    (rl : ∀ {p q : Sheet o} {b : ℝ}, dist p q < b → b ≤ 16*r → ∃ d, Run p q d ∧ d < b) :
    UniformProjection (fun p : Sheet o => p.tip.val) a r := by
  intro s hs
  obtain ⟨δ,hδ,h⟩ := link_distance (n := n) seg rd td ((s+8*r)/2) (by linarith)
  let ε := min (min (δ/2) r) ((8*r-s)/2)
  have he : 0 < ε := lt_min (lt_min (by linarith) hr) (by linarith)
  have he₁ : ε ≤ δ/2 := (min_le_left _ _).trans (min_le_left _ _)
  have he₂ : ε ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have he₃ : ε ≤ (8*r-s)/2 := min_le_right _ _
  refine ⟨ε,he,fun z hz => ⟨?_,?_⟩⟩
  · intro p hp q hq
    have hp' := mem_ball.mp hp
    have hq' := mem_ball.mp hq
    have ht : dist p q < 2*ε := by linarith [dist_triangle p z q,dist_comm z q]
    obtain ⟨d,hd,hd'⟩ := rl ht (by linarith)
    have hs' : dist p.tip.val a ≤ (s+8*r)/2 := by
      apply (dist_triangle _ z.tip.val _).trans
      change dist p.tip z.tip + dist z.tip.val a ≤ _
      linarith [td p z]
    exact (h p q hs' (hd.link.mono (by linarith))).symm
  · intro y hy
    have hy' := mem_ball.mp hy
    have hy₁ : dist y z.tip.val < ε := hy'
    have hym : y ∈ ball a (8*r) := mem_ball.mpr (by linarith [dist_triangle y z.tip.val a])
    let v : ball a (8*r) := ⟨y,hym⟩
    have hv : dist z.tip v < ε := by rw [dist_comm]; exact hy₁
    obtain ⟨q,hq,hrun⟩ := run_to seg z v (by linarith)
    exact ⟨q,mem_ball.mpr (by rw [dist_comm]; exact (rd hrun).trans_lt hv),congrArg Subtype.val hq⟩

end Betti.Sheet
