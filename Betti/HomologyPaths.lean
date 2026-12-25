import Betti.HomologyChains

/-! # Path classes in singular chains modulo boundaries

Triangulating the unit square gives the concatenation and homotopy
identities. We use these identities for paths with arbitrary endpoints,
before restricting to loops.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial Opposite
open scoped unitInterval FundamentalGroupoid
noncomputable section
namespace Betti.Prism
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X} (K : Type u) [Field K]

def vertex (x : X) : Sing X 0 := (View X 0).symm (ContinuousMap.const _ x)

def val (s : Sing X 0) : X := View X 0 s default

theorem val_vertex (x : X) : val (vertex x) = x := by
  rw [val, vertex, Equiv.apply_symm_apply]; rfl

theorem vertex_val (s : Sing X 0) : vertex (val s) = s := by
  apply (View X 0).injective
  rw [vertex, Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro i
  rw [Subsingleton.elim i default]
  rfl

def v : ⦋1⦌.toTopObj ≃ₜ I :=
  SimplexCategory.toTopObjOneHomeo.trans unitInterval.symmHomeomorph

theorem v_zero (i : ⦋0⦌.toTopObj) :
    v (SimplexCategory.toTopMap (SimplexCategory.δ (n := 0) 0) i) = 1 := by
  have h : SimplexCategory.δ (n := 0) 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
    ext i; fin_cases i; rfl
  rw [h]
  change unitInterval.symm (time _ _) = 1
  rw [time_zero, unitInterval.symm_zero]

theorem v_one (i : ⦋0⦌.toTopObj) :
    v (SimplexCategory.toTopMap (SimplexCategory.δ (n := 0) 1) i) = 0 := by
  have h : SimplexCategory.δ (n := 0) 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
    ext i; fin_cases i; rfl
  rw [h]
  change unitInterval.symm (time _ _) = 0
  rw [time_one, unitInterval.symm_one]

def seg (p : C(I,X)) : Sing X 1 :=
  (View X 1).symm (p.comp ⟨v,v.continuous⟩)

theorem view_seg (p : C(I,X)) (i : ⦋1⦌.toTopObj) :
    View X 1 (seg p) i = p (v i) := by
  rw [seg, Equiv.apply_symm_apply]; rfl

def edge (p : Path x y) : Sing X 1 := seg p.toContinuousMap

theorem view_edge (p : Path x y) (i : ⦋1⦌.toTopObj) :
    View X 1 (edge p) i = p (v i) := view_seg _ _

theorem edge_target (p : Path x y) : face 0 (edge p) = vertex y := by
  apply (View X 0).injective
  apply ContinuousMap.ext
  intro i
  rw [view_face, view_edge, v_zero, p.target, vertex, Equiv.apply_symm_apply]; rfl

theorem edge_source (p : Path x y) : face 1 (edge p) = vertex x := by
  apply (View X 0).injective
  apply ContinuousMap.ext
  intro i
  rw [view_face, view_edge, v_one, p.source, vertex, Equiv.apply_symm_apply]; rfl

theorem edge_surj (s : Sing X 1) : ∃ x y : X, ∃ p : Path x y, s = edge p := by
  let f := (View X 1 s).comp ⟨v.symm,v.symm.continuous⟩
  refine ⟨f 0, f 1, ⟨f,rfl,rfl⟩,?_⟩
  apply (View X 1).injective
  apply ContinuousMap.ext
  intro i
  rw [view_edge]
  change _ = View X 1 s (v.symm (v i))
  rw [Homeomorph.symm_apply_apply]

theorem edge_map (f : C(X,Y)) (p : Path x y) :
    applyMap f (edge p) = edge (p.map f.continuous) := by
  apply (View Y 1).injective
  apply ContinuousMap.ext
  intro i
  rw [view_map, view_edge, view_edge]; rfl

abbrev pathClass (p : Path x y) := simplexClass K (edge p)

def squareCoord (i : Fin 2) (p : ⦋2⦌.toTopObj) : I :=
  v (SimplexCategory.toTopMap (cut (m := 1) i) p)

@[fun_prop] lemma continuous_squareCoord (i : Fin 2) : Continuous (squareCoord i) := by
  unfold squareCoord; fun_prop

theorem squareTriangle (f : C(I × I,X)) :
    simplexClass K (seg ⟨fun t => f (t,t), by fun_prop⟩) =
    simplexClass K (seg ⟨fun t => f (t,0), by fun_prop⟩) +
    simplexClass K (seg ⟨fun t => f (1,t), by fun_prop⟩) := by
  let T := (View X 2).symm
    (⟨fun i => f (squareCoord 0 i, squareCoord 1 i), by fun_prop⟩ : C(⦋2⦌.toTopObj,X))
  have hf (j : Fin 3) (i : ⦋1⦌.toTopObj) : View X 1 (face j T) i =
      f (v (SimplexCategory.toTopMap (SimplexCategory.δ j ≫ cut 0) i),
         v (SimplexCategory.toTopMap (SimplexCategory.δ j ≫ cut 1) i)) := by
    rw [view_face, top_comp, top_comp]
    unfold T
    rw [Equiv.apply_symm_apply]; rfl
  have h1 : face 1 T = seg ⟨fun t => f (t,t), by fun_prop⟩ := by
    have a : SimplexCategory.δ (n := 1) 1 ≫ cut 0 = 𝟙 _ := by ext i; fin_cases i <;> rfl
    have b : SimplexCategory.δ (n := 1) 1 ≫ cut 1 = 𝟙 _ := by ext i; fin_cases i <;> rfl
    apply (View X 1).injective
    apply ContinuousMap.ext
    intro i
    rw [hf, a, b, top_id, view_seg]; rfl
  have h2 : face 2 T = seg ⟨fun t => f (t,0), by fun_prop⟩ := by
    have a : SimplexCategory.δ (n := 1) 2 ≫ cut 0 = 𝟙 _ := by ext i; fin_cases i <;> rfl
    have b : SimplexCategory.δ (n := 1) 2 ≫ cut 1 =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by ext i; fin_cases i <;> rfl
    apply (View X 1).injective
    apply ContinuousMap.ext
    intro i
    rw [hf, a, b, top_id, view_seg]
    change f (v i, unitInterval.symm (time _ _)) = f (v i,0)
    rw [time_one, unitInterval.symm_one]
  have h0 : face 0 T = seg ⟨fun t => f (1,t), by fun_prop⟩ := by
    have a : SimplexCategory.δ (n := 1) 0 ≫ cut 0 =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by ext i; fin_cases i <;> rfl
    have b : SimplexCategory.δ (n := 1) 0 ≫ cut 1 = 𝟙 _ := by ext i; fin_cases i <;> rfl
    apply (View X 1).injective
    apply ContinuousMap.ext
    intro i
    rw [hf, a, b, top_id, view_seg]
    change f (unitInterval.symm (time _ _), v i) = f (1,v i)
    rw [time_zero, unitInterval.symm_zero]
  rw [← h1, ← h2, ← h0]
  exact triangle K T

theorem class_const (x : X) : simplexClass K (seg (ContinuousMap.const I x)) = 0 := by
  have h := squareTriangle K (ContinuousMap.const _ x)
  exact add_left_cancel (show simplexClass K (seg (ContinuousMap.const I x)) + _ =
    simplexClass K (seg (ContinuousMap.const I x)) + 0 from h.symm.trans (add_zero _).symm)

def pathMid (a b : I) : I :=
  ⟨((a : ℝ) + b)/2, by
    constructor <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2]⟩

lemma pathMid_self (a : I) : pathMid a a = a := by
  apply Subtype.ext
  change ((a : ℝ) + a)/2 = a
  ring

lemma trans_left (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (pathMid t 0) = p t := by
  rw [Path.trans_apply]
  have h : ((pathMid t 0 : I) : ℝ) ≤ 1/2 := by
    change ((t : ℝ) + 0)/2 ≤ 1/2
    linarith [t.2.2]
  rw [dif_pos h]
  apply congrArg p
  apply Subtype.ext
  change 2 * (((t : ℝ)+0)/2) = t
  ring

lemma trans_right (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (pathMid 1 t) = q t := by
  rw [Path.trans_apply]
  split_ifs with h
  · change (1 + (t : ℝ))/2 ≤ 1/2 at h
    have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1])
    exact (congrArg p (Subtype.ext (show 2 * ((1 + (t : ℝ))/2) = 1 by
      linarith [t.2.1]))).trans (p.target.trans (by rw [ht,q.source]))
  · apply congrArg q
    apply Subtype.ext
    change 2 * ((1+(t : ℝ))/2) - 1 = t
    ring

theorem pathClass_trans (p : Path x y) (q : Path y z) :
    pathClass K (p.trans q) = pathClass K p + pathClass K q := by
  let f : C(I × I,X) := ⟨fun t => (p.trans q) (pathMid t.1 t.2), by unfold pathMid; fun_prop⟩
  have hd : (⟨fun t => f (t,t), by fun_prop⟩ : C(I,X)) = (p.trans q).toContinuousMap := by
    ext t
    change (p.trans q) (pathMid t t) = (p.trans q) t
    rw [pathMid_self]
  have hl : (⟨fun t => f (t,0), by fun_prop⟩ : C(I,X)) = p.toContinuousMap :=
    ContinuousMap.ext (trans_left p q)
  have hr : (⟨fun t => f (1,t), by fun_prop⟩ : C(I,X)) = q.toContinuousMap :=
    ContinuousMap.ext (trans_right p q)
  have h := squareTriangle K f
  rw [hd,hl,hr] at h
  exact h

theorem pathClass_homotopy {p q : Path x y} (H : p.Homotopy q) :
    pathClass K p = pathClass K q := by
  let f : C(I × I,X) := ⟨fun t => H (t.2,t.1), by fun_prop⟩
  let g : C(I × I,X) := ⟨fun t => H t, by fun_prop⟩
  have hp : (⟨fun t => f (t,0), by fun_prop⟩ : C(I,X)) = p.toContinuousMap :=
    ContinuousMap.ext H.apply_zero
  have hy : (⟨fun t => f (1,t), by fun_prop⟩ : C(I,X)) = ContinuousMap.const I y :=
    ContinuousMap.ext (Path.Homotopy.target H)
  have hq : (⟨fun t => g (1,t), by fun_prop⟩ : C(I,X)) = q.toContinuousMap :=
    ContinuousMap.ext H.apply_one
  have hx : (⟨fun t => g (t,0), by fun_prop⟩ : C(I,X)) = ContinuousMap.const I x :=
    ContinuousMap.ext (Path.Homotopy.source H)
  have h := squareTriangle K f
  have h' := squareTriangle K g
  rw [hp,hy,class_const,add_zero] at h
  rw [hq,hx,class_const,zero_add] at h'
  exact h.symm.trans h'

end Betti.Prism
