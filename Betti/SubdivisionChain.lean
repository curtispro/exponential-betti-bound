import Betti.SubdivisionMaps

/-! # The subdivision operator and its chain homotopy in degree two -/
open CategoryTheory
open scoped NNReal
noncomputable section
namespace Betti.Subdiv
open Prism Cech
universe u
variable (K : Type u) [Field K] {X : Type u} [TopologicalSpace X]

theorem boundary2 (s : Sing X 2) : δ K 1 (unitChain K s) =
    unitChain K (face 0 s) - unitChain K (face 1 s) + unitChain K (face 2 s) :=
  congrArg (fun f => f.hom (1:K)) (gen_d2 K s)

theorem cone_boundary (s : Sing X 2) (a b c : Δ 2) :
    δ K 2 (unitChain K (cone a b c s)) =
      unitChain K (tri a b c s) - unitChain K (tri A b c s) +
      unitChain K (tri A a c s) - unitChain K (tri A a b s) := by
  have h : δ K 2 (unitChain K (cone a b c s)) =
      unitChain K (face 0 (cone a b c s)) - unitChain K (face 1 (cone a b c s)) +
      unitChain K (face 2 (cone a b c s)) - unitChain K (face 3 (cone a b c s)) :=
    congrArg (fun f => f.hom (1:K)) (gen_d3 K (cone a b c s))
  rw [h,cone0,cone1,cone2,cone3]

def subdiv : Cech.C K 2 X →ₗ[K] Cech.C K 2 X :=
  (lift K (tri A D E)).hom + (lift K (tri D B F)).hom +
  (lift K (tri E F C)).hom - (lift K (tri D E F)).hom

theorem lift_unit {m n : ℕ} (f : Sing X m → Sing X n) (s : Sing X m) :
    (lift K f).hom (unitChain K s) = unitChain K (f s) :=
  congrArg (fun F => F.hom (1:K)) (gen_lift K f s)

theorem subdiv_unit (s : Sing X 2) :
    subdiv K (unitChain K s) =
      unitChain K (tri A D E s) + unitChain K (tri D B F s) +
      unitChain K (tri E F C s) - unitChain K (tri D E F s) := by
  simp only [subdiv,LinearMap.add_apply,LinearMap.sub_apply,lift_unit]

theorem subdiv_boundary (x : Cech.C K 2 X) (hx : δ K 1 x = 0) :
    ∃ y, δ K 2 y = subdiv K x - x := by
  let p : Cech.C K 2 X →ₗ[K] Cech.C K 2 X :=
    subdiv K - LinearMap.id - (lift K err).hom.comp (δ K 1)
  have h (s : Sing X 2) : p (unitChain K s) ∈ LinearMap.range (δ K 2) := by
    refine ⟨unitChain K (cone D B F s) + unitChain K (cone E F C s) -
      unitChain K (cone D E F s) - unitChain K (cone B F C s),?_⟩
    simp only [p,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
      map_sub,map_add,cone_boundary,tri_eq,subdiv_unit,boundary2,lift_unit,err0,err1,err2]
    abel
  have h' := unitChain_all K p _ h x
  simp only [p,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hx,map_zero,sub_zero] at h'
  exact h'

def refineN : ℕ → Cech.C K 2 X →ₗ[K] Cech.C K 2 X
  | 0 => LinearMap.id
  | n+1 => (refineN n).comp (subdiv K)

theorem refineN_cycle (n : ℕ) (x : Cech.C K 2 X) (hx : δ K 1 x = 0) :
    δ K 1 (refineN K n x) = 0 ∧ cl K 2 X (refineN K n x) = cl K 2 X x := by
  induction n generalizing x with
  | zero => exact ⟨hx,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := subdiv_boundary K x hx
    have h : subdiv K x = δ K 2 y + x := by rw [hy,sub_add_cancel]
    have hz : δ K 1 (subdiv K x) = 0 := by rw [h,map_add,δδ,hx,add_zero]
    have hc : cl K 2 X (subdiv K x) = cl K 2 X x := by rw [h,map_add,cl_boundary,zero_add]
    exact ⟨(ih _ hz).1,(ih _ hz).2.trans hc⟩

end Betti.Subdiv
