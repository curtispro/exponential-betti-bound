import Betti.Support
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Homotopy invariance in degree two, via triangular prisms

The simplicial chain groups here are precisely the ones used by Mathlib's
singular homology functor. We only need the prism operators in dimensions one
and two. The face identities are verified on the order maps of finite ordinals.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial Opposite
open scoped unitInterval
noncomputable section
namespace Betti.Prism
universe u

section
open HomologicalComplex
variable {K : Type u} [Field K]
theorem induced_eq_of_prism {A B : ChainComplex (ModuleCat K) ℕ} (f g : A ⟶ B)
    (p₁ : A.X 1 ⟶ B.X 2) (p₂ : A.X 2 ⟶ B.X 3)
    (he : f.f 2 - g.f 2 = p₂ ≫ B.d 3 2 + A.d 2 1 ≫ p₁) :
    homologyMap f 2 = homologyMap g 2 := by
  have h : cyclesMap f 2 - cyclesMap g 2 = A.iCycles 2 ≫ p₂ ≫ B.toCycles 3 2 := by
    apply (cancel_mono (B.iCycles 2)).mp
    rw [Preadditive.sub_comp, cyclesMap_i, cyclesMap_i, ← Preadditive.comp_sub, he,
      Preadditive.comp_add, ← Category.assoc (A.iCycles 2) (A.d _ _), iCycles_d,
      zero_comp, add_zero, Category.assoc, Category.assoc, toCycles_i]
  apply (cancel_epi (A.homologyπ 2)).mp
  rw [homologyπ_naturality, homologyπ_naturality, ← sub_eq_zero,
    ← Preadditive.sub_comp, h, Category.assoc, Category.assoc, toCycles_comp_homologyπ,
    comp_zero, comp_zero]
end

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {f g : C(X,Y)} (H : f.Homotopy g)

abbrev Sing (X : Type u) [TopologicalSpace X] (m : ℕ) :=
  (TopCat.toSSet.obj (TopCat.of X)).obj (op ⦋m⦌)

abbrev View (X : Type u) [TopologicalSpace X] (m : ℕ) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m⦌)

def face {m : ℕ} (j : Fin (m+2)) (x : Sing X (m+1)) : Sing X m :=
  (TopCat.toSSet.obj (TopCat.of X)).δ j x

def applyMap {m : ℕ} (f : C(X,Y)) (x : Sing X m) : Sing Y m :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋m⦌) x

theorem view_face {m : ℕ} (j : Fin (m+2)) (x : Sing X (m+1))
    (p : ⦋m⦌.toTopObj) :
    View X m (face j x) p =
    View X (m+1) x (SimplexCategory.toTopMap (SimplexCategory.δ j) p) := rfl

theorem view_map {m : ℕ} (f : C(X,Y)) (x : Sing X m) (p : ⦋m⦌.toTopObj) :
    View Y m (applyMap f x) p = f (View X m x p) := rfl

def cut {m : ℕ} (i : Fin (m+1)) : ⦋m+1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom {
    toFun := fun j => if j.val ≤ i.val then 0 else 1
    monotone' := by
      intro a b h
      have hab : a.val ≤ b.val := h
      dsimp only
      split <;> split <;> first | decide | omega
  }

def time {m : ℕ} (τ : ⦋m⦌ ⟶ ⦋1⦌) (p : ⦋m⦌.toTopObj) : I :=
  SimplexCategory.toTopObjOneHomeo (SimplexCategory.toTopMap τ p)

lemma time_zero {m : ℕ} (p : ⦋m⦌.toTopObj) :
    time (SimplexCategory.const ⦋m⦌ ⦋1⦌ 1) p = 0 := by
  apply Subtype.ext
  change ((SimplexCategory.toTopMap (SimplexCategory.const ⦋m⦌ ⦋1⦌ 1) p 0 : NNReal) : ℝ) = 0
  rw [SimplexCategory.coe_toTopMap]
  have he : ∀ i : ToType ⦋m⦌, (SimplexCategory.const ⦋m⦌ ⦋1⦌ 1) i = 1 := fun _ => rfl
  simp only [Finset.sum_filter, he, if_neg (show (1 : ToType ⦋1⦌) ≠ 0 by decide), Finset.sum_const_zero, NNReal.coe_zero]

lemma time_one {m : ℕ} (p : ⦋m⦌.toTopObj) :
    time (SimplexCategory.const ⦋m⦌ ⦋1⦌ 0) p = 1 := by
  apply Subtype.ext
  change ((SimplexCategory.toTopMap (SimplexCategory.const ⦋m⦌ ⦋1⦌ 0) p 0 : NNReal) : ℝ) = 1
  rw [SimplexCategory.coe_toTopMap]
  have hp : ∑ i, p i = 1 := p.2
  have he : ∀ i : ToType ⦋m⦌, (SimplexCategory.const ⦋m⦌ ⦋1⦌ 0) i = 0 := fun _ => rfl
  simp only [Finset.sum_filter, he, if_true, hp, NNReal.coe_one]

def piece {m n : ℕ} (x : Sing X n) (τ : ⦋m⦌ ⟶ ⦋1⦌) (r : ⦋m⦌ ⟶ ⦋n⦌) :
    Sing Y m :=
  (View Y m).symm ⟨fun p => H (time τ p, View X n x (SimplexCategory.toTopMap r p)),
    by unfold time; fun_prop⟩

theorem view_piece {m n : ℕ} (x : Sing X n) (τ : ⦋m⦌ ⟶ ⦋1⦌) (r : ⦋m⦌ ⟶ ⦋n⦌)
    (p : ⦋m⦌.toTopObj) :
    View Y m (piece H x τ r) p =
    H (time τ p, View X n x (SimplexCategory.toTopMap r p)) := by
  unfold piece
  rw [Equiv.apply_symm_apply]
  rfl

theorem top_comp {m n k : ℕ} (r : ⦋m⦌ ⟶ ⦋n⦌) (s : ⦋n⦌ ⟶ ⦋k⦌)
    (p : ⦋m⦌.toTopObj) :
    SimplexCategory.toTopMap (r ≫ s) p =
      SimplexCategory.toTopMap s (SimplexCategory.toTopMap r p) :=
  ConcreteCategory.congr_hom (SimplexCategory.toTop₀.map_comp r s) p

theorem top_id {m : ℕ} (p : ⦋m⦌.toTopObj) :
    SimplexCategory.toTopMap (𝟙 ⦋m⦌) p = p :=
  ConcreteCategory.congr_hom (SimplexCategory.toTop₀.map_id ⦋m⦌) p

def tri {m : ℕ} (i : Fin (m+1)) (x : Sing X m) : Sing Y (m+1) :=
  piece H x (cut i) (SimplexCategory.σ i)

theorem face_tri {m : ℕ} (i : Fin (m+1)) (j : Fin (m+2)) (x : Sing X m) :
    face j (tri H i x) = piece H x (SimplexCategory.δ j ≫ cut i)
      (SimplexCategory.δ j ≫ SimplexCategory.σ i) := by
  apply (View Y m).injective
  apply ContinuousMap.ext
  intro p
  rw [view_face, tri, view_piece, view_piece, top_comp]
  unfold time
  rw [top_comp]

theorem tri_face {m : ℕ} (i : Fin (m+1)) (j : Fin (m+2)) (x : Sing X (m+1)) :
    tri H i (face j x) = piece H x (cut i) (SimplexCategory.σ i ≫ SimplexCategory.δ j) := by
  apply (View Y (m+1)).injective
  apply ContinuousMap.ext
  intro p
  rw [tri, view_piece, view_piece, view_face, top_comp]

theorem start (x : Sing X 2) : face 0 (tri H 0 x) = applyMap f x := by
  have hτ : SimplexCategory.δ (n := 2) 0 ≫ cut 0 = SimplexCategory.const ⦋2⦌ ⦋1⦌ 1 := by
    ext i; fin_cases i <;> rfl
  have hr : SimplexCategory.δ (n := 2) 0 ≫ SimplexCategory.σ 0 = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  rw [face_tri, hτ, hr]
  apply (View Y 2).injective
  apply ContinuousMap.ext
  intro p
  rw [view_piece, time_zero, top_id, H.apply_zero, view_map]

theorem finish (x : Sing X 2) : face 3 (tri H 2 x) = applyMap g x := by
  have hτ : SimplexCategory.δ (n := 2) 3 ≫ cut 2 = SimplexCategory.const ⦋2⦌ ⦋1⦌ 0 := by
    ext i; fin_cases i <;> rfl
  have hr : SimplexCategory.δ (n := 2) 3 ≫ SimplexCategory.σ 2 = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  rw [face_tri, hτ, hr]
  apply (View Y 2).injective
  apply ContinuousMap.ext
  intro p
  rw [view_piece, time_one, top_id, H.apply_one, view_map]

theorem edge01 (x : Sing X 2) :
    face 1 (tri H 0 x) = face 1 (tri H 1 x) := by
  rw [face_tri, face_tri]
  apply congrArg₂ (piece H x) <;> ext i <;> fin_cases i <;> rfl

theorem edge12 (x : Sing X 2) :
    face 2 (tri H 1 x) = face 2 (tri H 2 x) := by
  rw [face_tri, face_tri]
  apply congrArg₂ (piece H x) <;> ext i <;> fin_cases i <;> rfl

theorem edge02 (x : Sing X 2) :
    face 2 (tri H 0 x) = tri H 0 (face 1 x) := by
  rw [face_tri, tri_face]
  apply congrArg₂ (piece H x) <;> ext i <;> fin_cases i <;> rfl

theorem edge03 (x : Sing X 2) :
    face 3 (tri H 0 x) = tri H 0 (face 2 x) := by
  rw [face_tri, tri_face]
  apply congrArg₂ (piece H x) <;> ext i <;> fin_cases i <;> rfl

theorem edge10 (x : Sing X 2) :
    face 0 (tri H 1 x) = tri H 0 (face 0 x) := by
  rw [face_tri, tri_face]
  apply congrArg₂ (piece H x) <;> ext i <;> fin_cases i <;> rfl

theorem edge13 (x : Sing X 2) :
    face 3 (tri H 1 x) = tri H 1 (face 2 x) := by
  rw [face_tri, tri_face]
  apply congrArg₂ (piece H x) <;> ext i <;> fin_cases i <;> rfl

theorem edge20 (x : Sing X 2) :
    face 0 (tri H 2 x) = tri H 1 (face 0 x) := by
  rw [face_tri, tri_face]
  apply congrArg₂ (piece H x) <;> ext i <;> fin_cases i <;> rfl

theorem edge21 (x : Sing X 2) :
    face 1 (tri H 2 x) = tri H 1 (face 1 x) := by
  rw [face_tri, tri_face]
  apply congrArg₂ (piece H x) <;> ext i <;> fin_cases i <;> rfl

variable (K : Type u) [Field K]

abbrev chains := (singularChainComplexFunctor.{u} (ModuleCat.{u} K)).obj (ModuleCat.of K K)

abbrev chain (X : Type u) [TopologicalSpace X] := (chains K).obj (TopCat.of X)

abbrev linearize := sigmaConst.{u}.obj (ModuleCat.of K K)

def gen {n : ℕ} (x : Sing X n) : ModuleCat.of K K ⟶ (chain K X).X n :=
  Sigma.ι (fun _ : Sing X n => ModuleCat.of K K) x

def lift {m n : ℕ} (p : Sing X m → Sing Y n) :
    (chain K X).X m ⟶ (chain K Y).X n :=
  (linearize K).map (X := Sing X m) (Y := Sing Y n) p

theorem gen_lift {m n : ℕ} (p : Sing X m → Sing Y n) (x : Sing X m) :
    gen K x ≫ lift K p = gen K (p x) := by
  change Sigma.ι (fun _ : Sing X m => ModuleCat.of K K) x ≫
    Sigma.map' (f := fun _ : Sing X m => ModuleCat.of K K)
      (g := fun _ : Sing Y n => ModuleCat.of K K) p (fun _ => 𝟙 _) = _
  rw [Sigma.ι_comp_map', Category.id_comp]
  rfl

theorem gen_f {m : ℕ} (f : C(X,Y)) (x : Sing X m) :
    gen K x ≫ ((chains K).map (TopCat.ofHom f)).f m = gen K (applyMap f x) :=
  gen_lift K (applyMap f) x

abbrev simplicial (X : Type u) [TopologicalSpace X] :
    SimplicialObject (ModuleCat K) := (TopCat.toSSet.obj (TopCat.of X)) ⋙ linearize K

theorem gen_d {m : ℕ} (x : Sing X (m+1)) :
    gen K x ≫ (chain K X).d (m+1) m =
      ∑ j : Fin (m+2), (-1 : ℤ)^(j : ℕ) • gen K (face j x) := by
  change gen K x ≫ (AlternatingFaceMapComplex.obj (simplicial K X)).d (m+1) m = _
  rw [AlternatingFaceMapComplex.obj_d_eq, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Preadditive.comp_zsmul, show gen K x ≫ (simplicial K X).δ j =
    gen K (face j x) from gen_lift K (face j) x]

theorem gen_d2 (x : Sing X 2) :
    gen K x ≫ (chain K X).d 2 1 =
      gen K (face 0 x) - gen K (face 1 x) + gen K (face 2 x) := by
  rw [gen_d K (m := 1)]
  norm_num [Fin.sum_univ_succ]
  abel

theorem gen_d3 (x : Sing X 3) :
    gen K x ≫ (chain K X).d 3 2 =
      gen K (face 0 x) - gen K (face 1 x) + gen K (face 2 x) - gen K (face 3 x) := by
  rw [gen_d K (m := 2)]
  norm_num [Fin.sum_univ_succ]
  abel

def P₁ : (chain K X).X 1 ⟶ (chain K Y).X 2 :=
  lift K (tri H 0) - lift K (tri H 1)

def P₂ : (chain K X).X 2 ⟶ (chain K Y).X 3 :=
  lift K (tri H 0) - lift K (tri H 1) + lift K (tri H 2)

theorem prism_identity :
    ((chains K).map (TopCat.ofHom f)).f 2 - ((chains K).map (TopCat.ofHom g)).f 2 =
      P₂ H K ≫ (chain K Y).d 3 2 + (chain K X).d 2 1 ≫ P₁ H K := by
  apply Sigma.hom_ext (f := fun _ : Sing X 2 => ModuleCat.of K K)
  intro x
  change gen K x ≫ _ = gen K x ≫ _
  rw [Preadditive.comp_sub, gen_f, gen_f, Preadditive.comp_add,
    ← Category.assoc, ← Category.assoc, gen_d2, P₂, P₁]
  simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
    Preadditive.sub_comp, gen_lift, gen_d3, start, finish, edge01, edge12,
    edge02, edge03, edge10, edge13, edge20, edge21]
  abel

end Betti.Prism

namespace Betti
universe u
variable {X Y K : Type u} [TopologicalSpace X] [TopologicalSpace Y] [Field K]
theorem induced_homotopy (K : Type u) [Field K] {f g : C(X,Y)}
    (H : f.Homotopy g) : induced K f = induced K g := by
  have he := Prism.induced_eq_of_prism _ _ (Prism.P₁ H K) (Prism.P₂ H K)
    (Prism.prism_identity H K)
  exact congrArg (fun v => v.hom) he
end Betti
