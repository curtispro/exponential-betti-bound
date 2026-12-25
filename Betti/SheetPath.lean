import Betti.SheetBase
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-! Prefixes of paths supply the lifted curves. -/
noncomputable section
namespace Betti.Sheet
open CategoryTheory Metric Set
open scoped unitInterval FundamentalGroupoid
attribute [local instance] Path.Homotopic.setoid
universe u
variable {X : Type u} [MetricSpace X] {x : X}

def part (s t : I) : Path s t where
  toFun u := ⟨(1-(u:ℝ))*s+(u:ℝ)*t, convex_Icc (0:ℝ) 1 s.property t.property
    (sub_nonneg.mpr u.2.2) u.2.1 (by ring)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem part_le (s t u : I) : dist (part s t u) s ≤ dist s t := by
  rw [Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq]
  change |(1-(u:ℝ))*s+(u:ℝ)*t-(s:ℝ)| ≤ _
  rw [show (1-(u:ℝ))*s+(u:ℝ)*t-(s:ℝ) = u.val*(t.val-s.val) by ring,
    abs_mul,abs_of_nonneg u.2.1,abs_sub_comm]
  exact mul_le_of_le_one_left (abs_nonneg _) u.2.2

theorem part_comp (g : C(I,X)) (s t u : I) :
    cls ((part s t).map g.continuous) ≫ cls ((part t u).map g.continuous) =
      cls ((part s u).map g.continuous) := by
  letI : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩
  have hh := (SimplyConnectedSpace.paths_homotopic ((part s t).trans (part t u)) (part s u)).map g
  rw [Path.map_trans] at hh
  exact Quotient.sound hh

theorem lift_path {a b : X} (γ : Path a b) (w : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk a) :
    ∃ f : I → Sheet x, f 0 = ⟨a,w⟩ ∧ f 1 = ⟨b,w ≫ cls γ⟩ ∧ (∀ t, (f t).tip = γ t) ∧
    ∀ s t : I, ∀ d : ℝ, (∀ u, dist (γ (part s t u)) (γ s) ≤ d) → Link (f s) (f t) d := by
  obtain ⟨g,h0,h1⟩ := γ
  subst a b
  let f := fun t => (⟨g t, w ≫ cls ((part 0 t).map g.continuous)⟩ : Sheet x)
  refine ⟨f,?_,?_,fun _ => rfl,?_⟩
  · have he : (part 0 0).map g.continuous = Path.refl (g 0) := by
      ext t
      change g (part 0 0 t) = g 0
      exact congrArg g (Subtype.ext (by simp [part]))
    unfold f
    rw [he]
    change (⟨_,w ≫ 𝟙 _⟩ : Sheet x) = _
    rw [Category.comp_id]
  · have he : (part 0 1).map g.continuous = (⟨g,rfl,rfl⟩ : Path (g 0) (g 1)) := by
      ext t
      change g (part 0 1 t) = g t
      exact congrArg g (Subtype.ext (by simp [part]))
    unfold f
    rw [he]
    rfl
  · intro s t d h
    refine ⟨(part s t).map g.continuous,h,?_⟩
    simp only [f,Category.assoc,part_comp]

theorem lift_speed {a b : X} (γ : Path a b) (w : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk a)
    {d : ℝ} (hd : 0 < d) (hs : ∀ s t : I, dist (γ s) (γ t) ≤ dist s t * d) :
    Run (⟨a,w⟩ : Sheet x) ⟨b,w ≫ cls γ⟩ d := by
  obtain ⟨f,h0,h1,_,h⟩ := lift_path γ w
  let c : ℝ → I := fun t => if h : t ∈ Icc (0:ℝ) d then
    ⟨t/d,div_nonneg h.1 hd.le,(div_le_one hd).mpr h.2⟩ else 0
  have hc (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) : (c s).val = s/d := by simp only [c,dif_pos hs]
  refine ⟨hd.le,fun t => f (c t),?_,?_,?_⟩
  · dsimp only; rw [show c 0 = 0 from Subtype.ext (by rw [hc _ ⟨le_rfl,hd.le⟩,zero_div];rfl),h0]
  · dsimp only; rw [show c d = 1 from Subtype.ext (by rw [hc _ ⟨hd.le,le_rfl⟩,div_self hd.ne'];rfl),h1]
  intro s h₁ t h₂
  apply h
  intro u
  refine (hs _ _).trans ((mul_le_mul_of_nonneg_right (part_le _ _ _) hd.le).trans_eq ?_)
  rw [Subtype.dist_eq, Real.dist_eq,hc _ h₁,hc _ h₂,← sub_div,abs_div,abs_of_pos hd,
    div_mul_cancel₀ _ hd.ne']

variable {M : Type u} [MetricSpace M] [CompactSpace M] {a : M} {R : ℝ}
  {x₀ : ball a R} (seg : HasSegments M)

include seg in
theorem run_to (p : Sheet x₀) (y : ball a R)
    (hr : dist p.tip.val a + dist p.tip y < R) :
    ∃ q : Sheet x₀, q.tip = y ∧ Run p q (dist p.tip y) := by
  rcases eq_or_ne p.tip y with hy|hy
  · subst y
    rw [dist_self]
    refine ⟨p,rfl,le_rfl,fun _ => p,rfl,rfl,fun s hs t ht => ?_⟩
    refine ⟨Path.refl _,fun u => ?_,Category.comp_id _⟩
    simp
  have hp := dist_pos.mpr hy
  obtain ⟨g,h0,h1,h⟩ := HasSegments.geodesicOn (p:=p.tip.val) (x:=y.val)
    (fun z _ => seg z y.val) isClosed_closedBall.isCompact
  rw [Subtype.dist_eq,dist_comm p.tip.val y.val] at hr
  have hg (t : I) : g t ∈ ball a R := by
    have ht := h t 0
    simp only [h0,show ((0 : I) : ℝ) = 0 from rfl,sub_zero,abs_of_nonneg t.2.1] at ht
    refine mem_ball.mpr ((dist_triangle _ p.tip.val _).trans_lt ?_)
    linarith only [hr,ht,mul_le_of_le_one_left (dist_nonneg (x := y.val) (y := p.tip.val)) t.2.2]
  have hl : LipschitzWith ⟨dist y.val p.tip.val,dist_nonneg⟩ g :=
    LipschitzWith.of_dist_le_mul fun s t => (h s t).le.trans_eq (mul_comm _ _)
  let γ : Path p.tip y := ⟨⟨fun t => ⟨g t,hg t⟩,hl.continuous.subtype_mk _⟩,
    Subtype.ext h0,Subtype.ext h1⟩
  refine ⟨p.step γ,rfl,lift_speed γ p.path hp ?_⟩
  intro s t
  change dist (g s) (g t) ≤ _
  rw [h,Subtype.dist_eq,Real.dist_eq,Subtype.dist_eq,dist_comm p.tip.val]
end Betti.Sheet
