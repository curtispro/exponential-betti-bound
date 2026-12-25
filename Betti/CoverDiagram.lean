import Betti.CoverRows

/-! # Diagram chase for the open-cover filtration in total degree two -/
noncomputable section
namespace Betti.Cech.Rows
open Prism
set_option maxHeartbeats 650000
universe u
variable {K M : Type u} [Field K] [MetricSpace M] {s : Finset M}
  (R : Rows K s) (A : M → Set M)

def E1 : Submodule K (L0 K s A 2 × L K s A 2 1) where
  carrier := {w | v0 K s A 1 w.1 = R.h1 A 1 w.2 ∧ v K s A 2 0 w.2 = 0}
  add_mem' := by
    rintro x y ⟨h,k⟩ ⟨l,m⟩
    simp [h,k,l,m]
  zero_mem' := by simp
  smul_mem' := by
    rintro t x ⟨h,k⟩
    simp [h,k]

def E2 : Submodule K (L0 K s A 2 × L K s A 2 1 × L K s A 3 0) where
  carrier := {w | v0 K s A 1 w.1 = R.h1 A 1 w.2.1 ∧ v K s A 2 0 w.2.1 = R.h2 A 0 w.2.2}
  add_mem' := by
    rintro x y ⟨h,k⟩ ⟨l,m⟩
    simp [h,k,l,m]
  zero_mem' := by simp
  smul_mem' := by
    rintro t x ⟨h,k⟩
    simp [h,k]

def Z1 : R.E1 A →ₗ[K] Hdeg K 2 (setsUnion s A) where
  toFun w := cl K 2 _ (aug K s A 2 w.val.1)
  map_add' a b := by simp
  map_smul' a b := by simp

def Z2 : R.E2 A →ₗ[K] Hdeg K 2 (setsUnion s A) where
  toFun w := cl K 2 _ (aug K s A 2 w.val.1)
  map_add' a b := by simp
  map_smul' a b := by simp

def X1 : R.E1 A →ₗ[K] (∀ I : Faces s 2, Hdeg K 1 (meetAt A I)) where
  toFun w := cls K s A 2 1 w.val.2
  map_add' a b := by simp
  map_smul' a b := by simp

def X2 : R.E2 A →ₗ[K] (∀ I : Faces s 3, Hdeg K 0 (meetAt A I)) where
  toFun w := cls K s A 3 0 w.val.2.2
  map_add' a b := by simp
  map_smul' a b := by simp

def F := LinearMap.range (R.Z1 A)

theorem full (small : SmallChains K M) (o : ∀ i, IsOpen (A i)) :
    Function.Surjective (R.Z2 A) := by
  intro z
  obtain ⟨c, hc, hz⟩ := small s A o z
  rw [augδ] at hc
  obtain ⟨e, he⟩ := R.exact0 A _ hc
  have hh : R.h1 A 0 (v K s A 2 0 e) = 0 := by
    rw [← R.comm1, he]
    exact funext fun i => δδ K 0 (c i)
  obtain ⟨p,hp⟩ := R.exact1 A _ hh
  exact ⟨⟨(c,e,p),he.symm,hp.symm⟩,hz⟩

theorem lead1 (w : R.E1 A) (h : R.X1 A w = 0) : R.Z1 A w ∈ edgeSpace K s A := by
  rcases w with ⟨⟨c,e⟩,hc,he⟩
  change v0 K s A 1 c = R.h1 A 1 e at hc
  change v K s A 2 0 e = 0 at he
  have hx : ∀ i, ∃ f, δ K 1 f = e i :=
    fun i => cl_zero K (e i) (congrFun he i) (congrFun h i)
  choose f hf using hx
  have h' : v K s A 2 1 f = e := funext hf
  have hz : v0 K s A 1 (c - R.h1 A 2 f) = 0 := by rw [map_sub,R.comm1,h',hc,sub_self]
  have hm := aug_mem K s A _ hz
  rw [map_sub, R.aug_h1, sub_zero] at hm
  exact hm

theorem lead2 (w : R.E2 A) (h : R.X2 A w = 0) : R.Z2 A w ∈ R.F A := by
  rcases w with ⟨⟨c,e,p⟩,hc,he⟩
  change v0 K s A 1 c = R.h1 A 1 e at hc
  change v K s A 2 0 e = R.h2 A 0 p at he
  have hx : ∀ i, ∃ f, δ K 0 f = p i :=
    fun i => cl_zero K (p i) (cycle0 K _) (congrFun h i)
  choose f hf using hx
  have h' : v K s A 3 0 f = p := funext hf
  have hz : v K s A 2 0 (e - R.h2 A 1 f) = 0 := by rw [map_sub,R.comm2,h',he,sub_self]
  have ht : v0 K s A 1 c = R.h1 A 1 (e - R.h2 A 1 f) := by rw [map_sub,R.h1_h2,sub_zero,hc]
  exact ⟨⟨(c,e-R.h2 A 1 f),ht,hz⟩,rfl⟩

variable {A} {B : M → Set M} (h : ∀ i, A i ⊆ B i)

def move1 (w : R.E1 A) : R.E1 B := by
  refine ⟨(incl0 K s h 2 w.val.1, incl K s h 2 1 w.val.2), ?_⟩
  constructor
  · dsimp only
    rw [incl0_v,w.property.1,R.nat1]
  · dsimp only
    rw [incl_v,w.property.2,map_zero]

def move2 (w : R.E2 A) : R.E2 B := by
  refine ⟨(incl0 K s h 2 w.val.1, incl K s h 2 1 w.val.2.1, incl K s h 3 0 w.val.2.2), ?_⟩
  constructor
  · dsimp only
    rw [incl0_v,w.property.1,R.nat1]
  · dsimp only
    rw [incl_v,w.property.2,R.nat2]

theorem move_cl (c : L0 K s A 2) (e : L K s A 2 1) (he : v0 K s A 1 c = R.h1 A 1 e) :
    incH K 2 (unionMono s h) (cl K 2 _ (aug K s A 2 c)) =
      cl K 2 _ (aug K s B 2 (incl0 K s h 2 c)) := by
  have hc : δ K 1 (aug K s A 2 c) = 0 := by rw [augδ,he,R.aug_h1]
  rw [natural_cl K _ _ hc,incl_aug]

theorem move_Z1 (w : R.E1 A) :
    incH K 2 (unionMono s h) (R.Z1 A w) = R.Z1 B (R.move1 h w) :=
  R.move_cl h _ _ w.property.1

theorem move_Z2 (w : R.E2 A) :
    incH K 2 (unionMono s h) (R.Z2 A w) = R.Z2 B (R.move2 h w) :=
  R.move_cl h _ _ w.property.1

theorem move_X1 (w : R.E1 A) :
    pageMap K s 2 1 h (R.X1 A w) = R.X1 B (R.move1 h w) :=
  incl_cls K s h 2 _ w.property.2

theorem move_X2 (w : R.E2 A) :
    pageMap K s 3 0 h (R.X2 A w) = R.X2 B (R.move2 h w) :=
  incl_cls0 K s h 3 _

theorem openCover (small : SmallChains K M) (rows : ∀ s : Finset M, Rows K s) :
    OpenCoverMV K M := by
  intro s
  let D := rows s
  refine ⟨D.F, fun A B o _ h => ?_⟩
  constructor
  · apply induced _ _ _ (D.X2 A) (D.Z2 A) (D.full A small o) _ (D.lead2 A)
    · intro w hw
      rw [D.move_X2 h] at hw
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change incH K 2 (unionMono s h) (D.Z2 A w) ∈ D.F B
      rw [D.move_Z2 h]
      exact D.lead2 B _ hw
    · rintro _ ⟨w,rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨D.move1 h w,(D.move_Z1 h w).symm⟩
  · apply induced _ _ _ (D.X1 A) (D.Z1 A).rangeRestrict
      (LinearMap.range_eq_top.mp (D.Z1 A).range_rangeRestrict)
    · intro z hz
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact incl_edge K s h hz
    · exact D.lead1 A
    · intro w hw
      rw [D.move_X1 h] at hw
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change incH K 2 (unionMono s h) (D.Z1 A w) ∈ edgeSpace K s B
      rw [D.move_Z1 h]
      exact D.lead1 B _ hw

end Betti.Cech.Rows
