import Betti.HomologyChains
import Betti.CoverMV

/-! # Working with representatives of actual singular homology classes -/
noncomputable section
namespace Betti.Cech
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Prism
universe u
variable (K : Type u) [Field K] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev C (d : ℕ) (X : Type u) [TopologicalSpace X] := (chain K X).X d
def δ (d : ℕ) : C K (d+1) X →ₗ[K] C K d X := ((chain K X).d (d+1) d).hom

def mapC (d : ℕ) (f : C(X,Y)) : C K d X →ₗ[K] C K d Y :=
  (((chains K).map (TopCat.ofHom f)).f d).hom

theorem naturalδ (d : ℕ) (f : C(X,Y)) (x : C K (d+1) X) :
    δ K d (mapC K (d+1) f x) = mapC K d f (δ K d x) :=
  congrArg (fun F => F.hom x) (((chains K).map (TopCat.ofHom f)).comm (d+1) d)

theorem δδ (d : ℕ) (x : C K (d+2) X) : δ K d (δ K (d+1) x) = 0 :=
  congrArg (fun F => F.hom x) ((chain K X).d_comp_d (d+2) (d+1) d)

theorem projection_ker (d : ℕ) (x : C K d X) :
    projection K X d x = 0 ↔ ∃ y, δ K d y = x := by
  constructor
  · intro h
    let B := chain K X
    let W := LinearMap.range (δ K (X := X) d)
    let f : B.X d ⟶ ModuleCat.of K ((B.X d) ⧸ W) := ModuleCat.ofHom W.mkQ
    have hf : B.d (d+1) d ≫ f = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      exact (Submodule.Quotient.mk_eq_zero W).mpr ⟨y,rfl⟩
    have he := congrArg (fun F => F.hom x) (B.p_descOpcycles f (d+1) (ChainComplex.prev ℕ d) hf)
    change (B.descOpcycles f (d+1) (ChainComplex.prev ℕ d) hf).hom (projection K X d x) = W.mkQ x at he
    rw [h, map_zero] at he
    exact (Submodule.Quotient.mk_eq_zero W).mp he.symm
  · rintro ⟨y,rfl⟩
    exact congrArg (fun F => F.hom y) ((chain K X).d_pOpcycles (d+1) d)

/-- Linear extension of the homology class map from cycles. All uses below
that involve naturality or boundaries are restricted to cycles. -/
def cl (d : ℕ) (X : Type u) [TopologicalSpace X] : C K d X →ₗ[K] Hdeg K d X :=
  (Classical.choose ((embH K X d).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (embH_inj K X d)))).comp (projection K X d)

theorem cl_eq {d : ℕ} {x : C K d X} {z : Hdeg K d X}
    (h : embH K X d z = projection K X d x) : cl K d X x = z := by
  unfold cl
  rw [LinearMap.comp_apply, ← h]
  exact LinearMap.congr_fun (Classical.choose_spec ((embH K X d).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (embH_inj K X d)))) z

theorem cl_cycle (d : ℕ) (x : C K d X)
    (hx : ((chain K X).d d (d-1)).hom x = 0) :
    embH K X d (cl K d X x) = projection K X d x := by
  let B := chain K X
  let f : ModuleCat.of K K ⟶ B.X d := ModuleCat.ofHom (LinearMap.toSpanSingleton K _ x)
  have hf : f ≫ B.d d (d-1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change ((chain K X).d d (d-1)).hom (t • x) = 0
    rw [map_smul, hx, smul_zero]
  let g := B.liftCycles f (d-1) (by cases d <;> simp) hf
  let z := (g ≫ B.homologyπ d).hom (1 : K)
  have hz : embH K X d z = projection K X d x := by
    have he : (g ≫ B.homologyπ d) ≫ B.homologyι d = f ≫ B.pOpcycles d := by
      rw [Category.assoc, B.homology_π_ι, ← Category.assoc]
      unfold g
      rw [HomologicalComplex.liftCycles_i]
    have hh := congrArg (fun F => F.hom (1:K)) he
    change embH K X d z = projection K X d ((1:K) • x) at hh
    simpa using hh
  rw [cl_eq K hz, hz]

theorem cl_zero {d : ℕ} (x : C K d X)
    (hx : ((chain K X).d d (d-1)).hom x = 0) (hz : cl K d X x = 0) :
    ∃ y, δ K d y = x := by
  rw [← projection_ker, ← cl_cycle K d x hx, hz, map_zero]

theorem cl_boundary (d : ℕ) (x : C K (d+1) X) :
    cl K d X (δ K d x) = 0 := by
  unfold cl
  rw [LinearMap.comp_apply, (projection_ker K d _).mpr ⟨x,rfl⟩, map_zero]

theorem cycle0 (x : C K 0 X) : ((chain K X).d 0 (0-1)).hom x = 0 := by
  rw [(chain K X).shape 0 (0-1) (by decide)]
  rfl

theorem natural_cl {M : Type u} [MetricSpace M] {U V : Set M} (h : U ⊆ V)
    {d : ℕ} (x : C K d U) (hx : ((chain K U).d d (d-1)).hom x = 0) :
    incH K d h (cl K d U x) = cl K d V (mapC K d (emb h) x) := by
  symm
  apply cl_eq
  let F := (chains K).map (TopCat.ofHom (emb h))
  have h₁ := congrArg (fun G => G.hom (cl K d U x)) (HomologicalComplex.homologyι_naturality F d)
  have h₂ := congrArg (fun G => G.hom x) (HomologicalComplex.p_opcyclesMap F d)
  change embH K V d (incH K d h (cl K d U x)) =
    (HomologicalComplex.opcyclesMap F d).hom (embH K U d (cl K d U x)) at h₁
  rw [h₁, cl_cycle K d x hx]
  exact h₂

end Betti.Cech
