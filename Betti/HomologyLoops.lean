import Betti.HomologyPaths

/-! # The degree-zero bound and the degree-one Hurewicz map

The fundamental group of a path-connected space generates its first singular
homology over any field. We verify naturality under arbitrary continuous maps.
To show generation, connect every point to the basepoint. The error in replacing
each edge by a difference of based loops factors through the boundary, and so
vanishes on cycles.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial Opposite
open scoped unitInterval FundamentalGroupoid
noncomputable section
namespace Betti.Prism
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} (K : Type u) [Field K]

theorem zero_bound (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] :
    DimBound (⊤ : Submodule K (Hdeg K 0 X)) 1 := by
  let x : X := Classical.arbitrary X
  let w := simplexClass K (vertex x)
  let f := (LinearMap.id : K →ₗ[K] K).smulRight w
  have hf : DimBound (LinearMap.range f) 1 := by
    simpa only [Module.finrank_self] using (DimBound.range_of_domain f)
  have h : ∀ s : Sing X 0, projection K X 0 (unitChain K s) ∈ LinearMap.range f := by
    intro s
    have h := sameVertex K (edge (PathConnectedSpace.somePath x (val s)))
    rw [edge_source,edge_target,vertex_val] at h
    exact ⟨1, (show f 1 = w by simp [f]).trans h.symm⟩
  let T := (⊤ : Submodule K (Hdeg K 0 X))
  let g := (embH K X 0).comp T.subtype
  have hg : ∀ z, g z ∈ LinearMap.range f := by
    intro z
    obtain ⟨c,hc,_⟩ := representative K z.val
    change embH K X 0 z.val ∈ _
    rw [hc]
    exact unitChain_all K _ _ h c
  let r := g.codRestrict (LinearMap.range f) hg
  have hi : Function.Injective r := fun _ _ e =>
    Subtype.ext (embH_inj K X 0 (congrArg Subtype.val e))
  letI := hf.1
  exact ⟨Module.Finite.of_injective r hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans hf.2⟩

def loop (p : Path x x) : Hdeg K 1 X :=
  Classical.choose (class_lift K (edge p) (by rw [edge_source,edge_target]))

theorem loop_eq (p : Path x x) : embH K X 1 (loop K p) = pathClass K p :=
  Classical.choose_spec (class_lift K (edge p) (by rw [edge_source,edge_target]))

theorem loop_homotopic (p q : Path x x) (h : p.Homotopic q) : loop K p = loop K q := by
  obtain ⟨H⟩ := h
  apply embH_inj K X 1
  rw [loop_eq,loop_eq]
  exact pathClass_homotopy K H

theorem loop_trans (p q : Path x x) : loop K (p.trans q) = loop K p + loop K q := by
  apply embH_inj K X 1
  rw [map_add,loop_eq,loop_eq,loop_eq,pathClass_trans]

theorem loop_natural (f : C(X,Y)) (p : Path x x) :
    ((Hfun K 1).map (TopCat.ofHom f)).hom (loop K p) = loop K (p.map f.continuous) := by
  apply embH_inj K Y 1
  have he : embH K Y 1 (((Hfun K 1).map (TopCat.ofHom f)).hom (loop K p)) =
      (HomologicalComplex.opcyclesMap ((chains K).map (TopCat.ofHom f)) 1).hom
        (embH K X 1 (loop K p)) :=
    congrArg (fun F => F.hom (loop K p))
      (HomologicalComplex.homologyι_naturality ((chains K).map (TopCat.ofHom f)) 1)
  rw [he,loop_eq,loop_eq]
  unfold pathClass
  rw [class_natural,edge_map]

attribute [local instance] Path.Homotopic.setoid

def qloop : Path.Homotopic.Quotient x x → Hdeg K 1 X :=
  Quotient.lift (loop K) (loop_homotopic K)

theorem qloop_comp (p q : Path.Homotopic.Quotient x x) :
    qloop K (p.comp q) = qloop K p + qloop K q := by
  refine Quotient.inductionOn₂ p q ?_
  intro a b
  exact loop_trans K a b

theorem qloop_natural (f : C(X,Y)) (p : Path.Homotopic.Quotient x x) :
    ((Hfun K 1).map (TopCat.ofHom f)).hom (qloop K p) = qloop K (p.mapFn f) := by
  refine Quotient.inductionOn p ?_
  intro a
  exact loop_natural K f a

def hur (x : X) (g : FundamentalGroup X x) : Hdeg K 1 X :=
  qloop K (FundamentalGroup.toPath (X := TopCat.of X) g)

theorem hur_mul (g h : FundamentalGroup X x) :
    hur K x (g*h) = hur K x g + hur K x h := by
  rw [add_comm]
  exact qloop_comp K (FundamentalGroup.toPath (X := TopCat.of X) h)
    (FundamentalGroup.toPath (X := TopCat.of X) g)

theorem hur_natural (f : C(X,Y)) (g : FundamentalGroup X x) :
    ((Hfun K 1).map (TopCat.ofHom f)).hom (hur K x g) =
      hur K (f x) ((Functor.mapAut (FundamentalGroupoid.mk x) (πₘ (TopCat.ofHom f))) g) :=
  qloop_natural K f (FundamentalGroup.toPath (X := TopCat.of X) g)

def correction (P : ∀ y, Path x y) :
    (chain K X).X 0 →ₗ[K] opQ K X 1 :=
  (projection K X 1).comp (lift K (fun s : Sing X 0 => edge (P (val s)))).hom

theorem correction_vertex (P : ∀ y, Path x y) (y : X) :
    correction K P (unitChain K (vertex y)) = pathClass K (P y) := by
  have he : (lift K (fun s : Sing X 0 => edge (P (val s)))).hom
      (unitChain K (vertex y)) = unitChain K (edge (P (val (vertex y)))) :=
    congrArg (fun F => F.hom (1:K))
      (gen_lift K (fun s : Sing X 0 => edge (P (val s))) (vertex y))
  rw [correction,LinearMap.comp_apply,he,val_vertex]
  rfl

theorem hur_gen [PathConnectedSpace X] (x : X) :
    Submodule.span K (Set.range (hur K x)) = ⊤ := by
  let W := Submodule.span K (Set.range (hur K x))
  let V := W.map (embH K X 1)
  have hloops (p : Path x x) : pathClass K p ∈ V := by
    refine ⟨loop K p, Submodule.subset_span ?_, loop_eq K p⟩
    exact ⟨FundamentalGroup.fromPath (X := TopCat.of X) ⟦p⟧,rfl⟩
  let P := fun y => PathConnectedSpace.somePath x y
  let d := ((chain K X).d 1 0).hom
  let F := projection K X 1 - (correction K P).comp d
  have hgenerators (s : Sing X 1) : F (unitChain K s) ∈ V := by
    obtain ⟨a,b,p,rfl⟩ := edge_surj s
    change pathClass K p - correction K P (((chain K X).d 1 0).hom (unitChain K (edge p))) ∈ V
    rw [boundary1, map_sub, edge_target, edge_source, correction_vertex, correction_vertex]
    have he : pathClass K p - (pathClass K (P b) - pathClass K (P a)) =
        pathClass K (((P a).trans p).trans (P b).symm) -
        pathClass K ((P b).trans (P b).symm) := by
      rw [pathClass_trans,pathClass_trans,pathClass_trans]
      abel
    rw [he]
    exact V.sub_mem (hloops _) (hloops _)
  refine top_unique (fun z _ => ?_)
  obtain ⟨c,hc,hz⟩ := representative K z
  have hmem : embH K X 1 z ∈ V := by
    have h := unitChain_all K F V hgenerators c
    change projection K X 1 c - correction K P (((chain K X).d 1 0).hom c) ∈ V at h
    rw [hz 0,map_zero,sub_zero,← hc] at h
    exact h
  obtain ⟨w,hw,he⟩ := hmem
  exact (embH_inj K X 1 he) ▸ hw

end Betti.Prism

namespace Betti
universe u

/-- The natural low-dimensional singular homology statements apply to every
metric space. Openness of the subsets is unnecessary here. -/
def lowHomology (K M : Type u) [Field K] [MetricSpace M] : LowHomology K M where
  zero U _ hp := by
    letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hp
    exact Prism.zero_bound K U
  hur _ x := Prism.hur K x
  mul _ _ g h := Prism.hur_mul K g h
  gen U x _ hp := by
    letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hp
    exact Prism.hur_gen K x
  natural h _ g := Prism.hur_natural K (emb h) g

end Betti
