import Betti.MixedPrism
import Betti.CoverLoops
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial Opposite
open scoped unitInterval FundamentalGroupoid
noncomputable section
namespace Betti.Prism
universe u

/-! # Generators and the quotient by boundaries

A generator is the image of 1 in the appropriate summand of Mathlib's
coproduct of modules. We compute classes in the quotient by boundaries,
where each homology module embeds naturally.
-/

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
  (K : Type u) [Field K]

abbrev opQ (X : Type u) [TopologicalSpace X] (m : ℕ) :=
  (chain K X).opcycles m

abbrev unitChain (x : Sing X m) : (chain K X).X m := (gen K x).hom (1 : K)

abbrev projection (X : Type u) [TopologicalSpace X] (m : ℕ) :=
  ((chain K X).pOpcycles m).hom

def simplexClass (x : Sing X m) : opQ K X m := projection K X m (unitChain K x)

def embH (X : Type u) [TopologicalSpace X] (m : ℕ) :
    Hdeg K m X →ₗ[K] opQ K X m :=
  ((chain K X).homologyι m).hom

theorem embH_inj (X : Type u) [TopologicalSpace X] (m : ℕ) :
    Function.Injective (embH K X m) :=
  (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono ((chain K X).homologyι m))

theorem representative (z : Hdeg K m X) : ∃ c : (chain K X).X m,
    embH K X m z = projection K X m c ∧ ∀ j, ((chain K X).d m j).hom c = 0 := by
  let B := chain K X
  obtain ⟨u,hu⟩ := ((ModuleCat.epi_iff_surjective (B.homologyπ m)).mp inferInstance) z
  refine ⟨(B.iCycles m).hom u,?_,?_⟩
  · change (B.homologyι m).hom z = (B.pOpcycles m).hom ((B.iCycles m).hom u)
    rw [← hu]
    exact congrArg (fun F => F.hom u) (B.homology_π_ι m)
  · intro j
    exact congrArg (fun F => F.hom u) (B.iCycles_d m j)

theorem unitChain_ext {V : Type u} [AddCommGroup V] [Module K V]
    (f g : (chain K X).X m →ₗ[K] V)
    (h : ∀ x : Sing X m, f (unitChain K x) = g (unitChain K x)) : f = g := by
  have he : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply Sigma.hom_ext (f := fun _ : Sing X m => ModuleCat.of K K)
    intro x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change f ((gen K x).hom r) = g ((gen K x).hom r)
    have hr : (gen K x).hom r = (r : K) • unitChain K x := by
      unfold unitChain
      rw [← map_smul]
      simp
    rw [hr, map_smul, map_smul, h]
  exact congrArg ModuleCat.Hom.hom he

theorem unitChain_all {V : Type u} [AddCommGroup V] [Module K V]
    (f : (chain K X).X m →ₗ[K] V) (W : Submodule K V)
    (h : ∀ x : Sing X m, f (unitChain K x) ∈ W) (c : (chain K X).X m) :
    f c ∈ W := by
  have he : W.mkQ.comp f = 0 :=
    unitChain_ext K _ _ (fun x => (Submodule.Quotient.mk_eq_zero W).mpr (h x))
  exact (Submodule.Quotient.mk_eq_zero W).mp
    (show (W.mkQ.comp f) c = 0 by rw [he]; rfl)

theorem gen_d1 (x : Sing X 1) :
    gen K x ≫ (chain K X).d 1 0 = gen K (face 0 x) - gen K (face 1 x) := by
  rw [gen_d K (m := 0)]
  norm_num [Fin.sum_univ_succ, sub_eq_add_neg]

theorem boundary1 (x : Sing X 1) :
    ((chain K X).d 1 0).hom (unitChain K x) =
      unitChain K (face 0 x) - unitChain K (face 1 x) :=
  congrArg (fun F => F.hom (1:K)) (gen_d1 K x)

theorem sameVertex (x : Sing X 1) :
    simplexClass K (face 0 x) = simplexClass K (face 1 x) := by
  have he : projection K X 0 (((chain K X).d 1 0).hom (unitChain K x)) = 0 :=
    congrArg (fun F => F.hom (unitChain K x)) ((chain K X).d_pOpcycles 1 0)
  rw [boundary1, map_sub] at he
  exact sub_eq_zero.mp he

theorem triangle (x : Sing X 2) :
    simplexClass K (face 1 x) = simplexClass K (face 2 x) + simplexClass K (face 0 x) := by
  have he : projection K X 1 (((chain K X).d 2 1).hom (unitChain K x)) = 0 :=
    congrArg (fun F => F.hom (unitChain K x)) ((chain K X).d_pOpcycles 2 1)
  have hd : ((chain K X).d 2 1).hom (unitChain K x) =
      unitChain K (face 0 x) - unitChain K (face 1 x) + unitChain K (face 2 x) :=
    congrArg (fun F => F.hom (1:K)) (gen_d2 K x)
  rw [hd, map_add, map_sub] at he
  unfold simplexClass
  exact sub_eq_zero.mp (by rw [← neg_eq_zero, ← he]; abel)

theorem class_natural (f : C(X,Y)) (x : Sing X m) :
    (HomologicalComplex.opcyclesMap ((chains K).map (TopCat.ofHom f)) m).hom
      (simplexClass K x) = simplexClass K (applyMap f x) := by
  have he := HomologicalComplex.p_opcyclesMap ((chains K).map (TopCat.ofHom f)) m
  have he' := congrArg (fun F => gen K x ≫ F) he
  dsimp only at he'
  rw [← Category.assoc, ← Category.assoc, gen_f] at he'
  exact congrArg (fun F => F.hom (1:K)) he'

theorem class_lift (x : Sing X 1) (hx : face 0 x = face 1 x) :
    ∃ c : Hdeg K 1 X, embH K X 1 c = simplexClass K x := by
  let B := chain K X
  have hb : gen K x ≫ B.d 1 0 = 0 := by rw [gen_d1, hx, sub_self]
  let h := B.liftCycles (gen K x) 0 ((ComplexShape.down ℕ).next_eq' (by rfl)) hb
  refine ⟨(h ≫ B.homologyπ 1).hom (1:K),?_⟩
  have he : (h ≫ B.homologyπ 1) ≫ B.homologyι 1 = gen K x ≫ B.pOpcycles 1 := by
    rw [Category.assoc, B.homology_π_ι, ← Category.assoc]
    unfold h
    rw [HomologicalComplex.liftCycles_i]
  exact congrArg (fun F => F.hom (1:K)) he

end Betti.Prism
