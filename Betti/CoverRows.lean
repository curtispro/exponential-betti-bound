import Betti.CoverChains

/-! # Double-complex proof of the two open-cover graded maps -/
noncomputable section
namespace Betti.Cech
open Prism
section
variable {K X Y Z V E : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E]

theorem factor (x : E →ₗ[K] X) (y : E →ₗ[K] Y) (h : ∀ e, x e = 0 → y e = 0) :
    ∃ p : X →ₗ[K] Y, ∀ e, p (x e) = y e := by
  obtain ⟨r,hr⟩ := x.rangeRestrict.exists_rightInverse_of_surjective
    x.range_rangeRestrict
  obtain ⟨l,hl⟩ := (LinearMap.range x).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (LinearMap.range x).subtype_injective)
  refine ⟨y.comp (r.comp l), fun e => ?_⟩
  change y (r (l ((LinearMap.range x).subtype (x.rangeRestrict e)))) = y e
  rw [show l ((LinearMap.range x).subtype (x.rangeRestrict e)) = x.rangeRestrict e from
    LinearMap.congr_fun hl (x.rangeRestrict e)]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hr (x.rangeRestrict e)))

theorem induced (a : X →ₗ[K] Y) (N : Submodule K Z) (b : Z →ₗ[K] V)
    (x : E →ₗ[K] X) (z : E →ₗ[K] Z) (hz : Function.Surjective z) (hN : N ≤ LinearMap.ker b)
    (hx : ∀ e, x e = 0 → z e ∈ N) (hb : ∀ e, a (x e) = 0 → b (z e) = 0) :
    InducedPage a N b := by
  obtain ⟨p,hp⟩ := factor x (N.mkQ.comp z)
    (fun e he => (Submodule.Quotient.mk_eq_zero N).mpr (hx e he))
  obtain ⟨q,hq⟩ := factor (a.comp x) (b.comp z) hb
  refine ⟨N.liftQ b hN, ⟨LinearMap.range x, ⊤, fun _ => trivial,
    p.comp (LinearMap.range x).subtype, q.comp (⊤ : Submodule K Y).subtype, ?_, ?_⟩, rfl⟩
  · intro w
    obtain ⟨u,rfl⟩ := N.mkQ_surjective w
    obtain ⟨e,rfl⟩ := hz u
    exact ⟨x.rangeRestrict e, hp e⟩
  · rintro ⟨_,e,rfl⟩
    change N.liftQ b hN (p (x e)) = q ((a.comp x) e)
    rw [hp, hq]
    rfl

end

universe u
variable (K : Type u) [Field K] {M : Type u} [MetricSpace M] (s : Finset M)
  (A : M → Set M)

abbrev L0 (d : ℕ) := ∀ i : s, C K d (A i)
abbrev L (k d : ℕ) := ∀ I : Faces s k, C K d (meetAt A I)

def v0 (d : ℕ) : L0 K s A (d+1) →ₗ[K] L0 K s A d :=
  LinearMap.pi fun i => (δ K d).comp (LinearMap.proj i)

def v (k d : ℕ) : L K s A k (d+1) →ₗ[K] L K s A k d :=
  LinearMap.pi fun i => (δ K d).comp (LinearMap.proj i)

def cls (k d : ℕ) : L K s A k d →ₗ[K] (∀ I : Faces s k, Hdeg K d (meetAt A I)) :=
  LinearMap.pi fun i => (cl K d _).comp (LinearMap.proj i)

def aug (d : ℕ) : L0 K s A d →ₗ[K] C K d (setsUnion s A) :=
  ∑ i : s, (mapC K d (emb (intoUnion A i.property))).comp (LinearMap.proj i)

theorem aug_apply (d : ℕ) (c : L0 K s A d) :
    aug K s A d c = ∑ i : s, mapC K d (emb (intoUnion A i.property)) (c i) := by
  unfold aug
  rw [LinearMap.sum_apply]
  rfl

theorem augδ (d : ℕ) (c : L0 K s A (d+1)) :
    δ K d (aug K s A (d+1) c) = aug K s A d (v0 K s A d c) := by
  rw [aug_apply, aug_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => naturalδ K d _ _

theorem aug_mem (c : L0 K s A 2) (hc : v0 K s A 1 c = 0) :
    cl K 2 _ (aug K s A 2 c) ∈ edgeSpace K s A := by
  rw [aug_apply, map_sum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.mem_iSup_of_mem i.val
  apply Submodule.mem_iSup_of_mem i.property
  exact ⟨cl K 2 _ (c i), natural_cl K _ _ (congrFun hc i)⟩

variable {A} {B : M → Set M} (h : ∀ i, A i ⊆ B i)

def incl0 (d : ℕ) : L0 K s A d →ₗ[K] L0 K s B d :=
  LinearMap.pi fun i => (mapC K d (emb (h i))).comp (LinearMap.proj i)

def incl (k d : ℕ) : L K s A k d →ₗ[K] L K s B k d :=
  LinearMap.pi fun I => (mapC K d (emb (meetMono h I))).comp (LinearMap.proj I)

theorem incl0_v (d : ℕ) (c : L0 K s A (d+1)) :
    v0 K s B d (incl0 K s h (d+1) c) = incl0 K s h d (v0 K s A d c) :=
  funext fun _ => naturalδ K _ _ _

theorem incl_v (k d : ℕ) (c : L K s A k (d+1)) :
    v K s B k d (incl K s h k (d+1) c) = incl K s h k d (v K s A k d c) :=
  funext fun _ => naturalδ K _ _ _

theorem incl_cls (k : ℕ) (e : L K s A k 1) (he : v K s A k 0 e = 0) :
    pageMap K s k 1 h (cls K s A k 1 e) = cls K s B k 1 (incl K s h k 1 e) :=
  funext fun i => natural_cl K _ _ (congrFun he i)

theorem incl_cls0 (k : ℕ) (e : L K s A k 0) :
    pageMap K s k 0 h (cls K s A k 0 e) = cls K s B k 0 (incl K s h k 0 e) :=
  funext fun _ => natural_cl K _ _ (cycle0 K _)

open CategoryTheory
theorem mapC_comp {U V W : Set M} (e : U ⊆ V) (f : V ⊆ W) (d : ℕ) (x : C K d U) :
    mapC K d (emb f) (mapC K d (emb e) x) = mapC K d (emb (e.trans f)) x := by
  have eq : emb (e.trans f) = (emb f).comp (emb e) := rfl
  unfold mapC
  rw [eq, TopCat.ofHom_comp, Functor.map_comp]
  rfl

theorem incl_aug (d : ℕ) (c : L0 K s A d) :
    mapC K d (emb (unionMono s h)) (aug K s A d c) = aug K s B d (incl0 K s h d c) := by
  rw [aug_apply, aug_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = mapC K d _ (mapC K d (emb (h i)) (c i))
  rw [mapC_comp, mapC_comp]

theorem incl_edge : edgeSpace K s A ≤ (edgeSpace K s B).comap (incH K 2 (unionMono s h)) := by
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  rintro _ ⟨x,rfl⟩
  apply Submodule.mem_iSup_of_mem i
  apply Submodule.mem_iSup_of_mem hi
  refine ⟨incH K 2 (h i) x, ?_⟩
  simp only [← LinearMap.comp_apply, ← incH_comp]

set_option maxHeartbeats 800000 in
/-- The finite Čech boundary in the first two horizontal degrees. -/
structure Rows where
  h1 : ∀ A d, L K s A 2 d →ₗ[K] L0 K s A d
  h2 : ∀ A d, L K s A 3 d →ₗ[K] L K s A 2 d
  aug_h1 : ∀ A d e, aug K s A d (h1 A d e) = 0
  h1_h2 : ∀ A d p, h1 A d (h2 A d p) = 0
  comm1 : ∀ A d e, v0 K s A d (h1 A (d+1) e) = h1 A d (v K s A 2 d e)
  comm2 : ∀ A d p, v K s A 2 d (h2 A (d+1) p) = h2 A d (v K s A 3 d p)
  nat1 : ∀ {A B : M → Set M} (h : ∀ i, A i ⊆ B i) d e,
    incl0 K s h d (h1 A d e) = h1 B d (incl K s h 2 d e)
  nat2 : ∀ {A B : M → Set M} (h : ∀ i, A i ⊆ B i) d p,
    incl K s h 2 d (h2 A d p) = h2 B d (incl K s h 3 d p)
  exact0 : ∀ A (x : L0 K s A 1), aug K s A 1 x = 0 → ∃ y, h1 A 1 y = x
  exact1 : ∀ A (x : L K s A 2 0), h1 A 0 x = 0 → ∃ y, h2 A 0 y = x

/-- Surjectivity in degree two of the small-chain theorem. -/
def SmallChains (M : Type u) [MetricSpace M] : Prop :=
  ∀ (s : Finset M) (A : M → Set M), (∀ i, IsOpen (A i)) →
  ∀ z : Hdeg K 2 (setsUnion s A), ∃ c : L0 K s A 2,
    δ K 1 (aug K s A 2 c) = 0 ∧ cl K 2 _ (aug K s A 2 c) = z

end Betti.Cech
