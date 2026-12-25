import Betti.Threshold
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-! Singular homology with field coefficients. Images are taken after
applying a linear projection, so a finite quotient can be used even
when the dimension of the original homology is unknown. -/
noncomputable section
namespace Betti
open AlgebraicTopology CategoryTheory Metric Filter
open scoped Topology
universe u
variable (K : Type u) [Field K]
abbrev H₂functor := (singularHomologyFunctor.{u} (ModuleCat.{u} K) 2).obj (ModuleCat.of K K)
abbrev H₂ (M : Type u) [TopologicalSpace M] := (H₂functor K).obj (TopCat.of M)

section
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
def induced (f : C(X,Y)) : H₂ K X →ₗ[K] H₂ K Y :=
  ((H₂functor K).map (TopCat.ofHom f)).hom

theorem induced_comp (f : C(X,Y)) (g : C(Y,Z)) (a : H₂ K X) :
    induced K (g.comp f) a = induced K g (induced K f a) := by
  unfold induced
  rw [TopCat.ofHom_comp, Functor.map_comp]
  rfl

theorem induced_id (a : H₂ K X) : induced K (ContinuousMap.id X) a = a := by
  unfold induced
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl

theorem H₂_trivial [TotallyDisconnectedSpace X] : Subsingleton (H₂ K X) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat K) 2 (ModuleCat.of K K) (TopCat.of X) (by decide))

end
variable {K} {M : Type u} [MetricSpace M] {V : Type*} [AddCommGroup V] [Module K V]
  (π : H₂ K M →ₗ[K] V)

def incl (U : Set M) : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
def imageIn (U : Set M) : Submodule K V :=
  LinearMap.range (π.comp (induced K (incl U)))

def W (x : M) (r : ℝ) := imageIn π (ball x r)
def Wplus (x : M) (r : ℝ) : Submodule K V := ⨅ t > r, W π x t

theorem imageIn_push {U T : Set M} (f : C(M,M)) (hf : Set.MapsTo f U T)
    (hπ : ∀ a, π (induced K f a) = π a) : imageIn π U ≤ imageIn π T := by
  let F : C(U,T) := ⟨fun u => ⟨f u, hf u.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have he : (incl T).comp F = f.comp (incl U) := rfl
  rintro _ ⟨a, rfl⟩
  refine ⟨induced K F a, ?_⟩
  simp only [LinearMap.comp_apply]
  rw [← induced_comp, he, induced_comp, hπ]

theorem imageIn_mono {U T : Set M} (h : U ⊆ T) : imageIn π U ≤ imageIn π T :=
  imageIn_push π (ContinuousMap.id M) (fun _ hx => h hx) (fun a => by rw [induced_id])

theorem imageIn_whole (hπ : Function.Surjective π) : imageIn π Set.univ = ⊤ := by
  let f : C(M, (Set.univ : Set M)) := ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩
  apply top_unique
  intro x _
  obtain ⟨a,rfl⟩ := hπ x
  refine ⟨induced K f a, ?_⟩
  rw [LinearMap.comp_apply, ← induced_comp,
    show (incl Set.univ).comp f = ContinuousMap.id M from rfl, induced_id]

theorem W_mono {x y : M} {r s : ℝ} (h : r + dist x y ≤ s) :
    W π x r ≤ W π y s := by
  apply imageIn_mono
  intro z hz
  simp only [mem_ball] at hz ⊢
  linarith [dist_triangle z x y]

theorem W_le_plus (x : M) (r : ℝ) : W π x r ≤ Wplus π x r :=
  le_iInf fun _ => le_iInf fun h => W_mono π (by simpa using h.le)

theorem Wplus_le_W {x y : M} {r s : ℝ} (h : r + dist x y < s) :
    Wplus π x r ≤ W π y s := by
  refine le_trans (b := W π x (s - dist x y)) (iInf₂_le (s - dist x y) ?_) (W_mono π (by linarith))
  linarith

theorem Wplus_mono {x y : M} {r s : ℝ} (h : r + dist x y ≤ s) :
    Wplus π x r ≤ Wplus π y s :=
  le_iInf fun _ => le_iInf fun ht => Wplus_le_W π (h.trans_lt ht)

theorem Wplus_diam [CompactSpace M] (hπ : Function.Surjective π) (x : M) :
    Wplus π x (diam (Set.univ : Set M)) = ⊤ := by
  apply top_unique
  apply le_iInf₂
  intro s hs
  rw [← imageIn_whole π hπ]
  apply imageIn_mono
  intro y hy
  exact mem_ball.mpr ((dist_le_diam_of_mem isCompact_univ.isBounded hy (Set.mem_univ x)).trans_lt hs)

/-- Arbitrary positive scaling, in particular the factor exp(t) of Section 14. -/
theorem Wplus_push (x : M) (r : ℝ) (f : C(M,M)) {a : ℝ} (ha : 0 < a)
    (hlip : ∀ y, dist (f y) (f x) ≤ a * dist y x)
    (hπ : ∀ u, π (induced K f u) = π u) :
    Wplus π x r ≤ Wplus π (f x) (a * r) := by
  refine le_iInf₂ fun t ht => le_trans (b := W π x (t/a)) ?_ ?_
  · apply Wplus_le_W
    rw [dist_self, add_zero, lt_div_iff₀ ha, mul_comm]
    exact ht
  apply imageIn_push π f _ hπ
  intro y hy
  apply mem_ball.mpr
  apply lt_of_le_of_lt (hlip y)
  rw [mul_comm]
  exact (lt_div_iff₀ ha).mp (mem_ball.mp hy)

variable [FiniteDimensional K V]
theorem stabilizes (x : M) (r : ℝ) :
    ∃ t > r, Wplus π x r = W π x t := by
  classical
  have ex : ∃ m : ℕ, ∃ t > r, Module.finrank K (W π x t) = m :=
    ⟨_, r+1, by linarith, rfl⟩
  obtain ⟨t,ht,he⟩ := Nat.find_spec ex
  refine ⟨t,ht, le_antisymm (iInf₂_le t ht) (le_iInf₂ fun s hs => ?_)⟩
  rcases le_total t s with h|h
  · exact W_mono π (by simpa using h)
  · have hg : W π x s ≤ W π x t := W_mono π (by simpa using h)
    have hd : Module.finrank K (W π x t) ≤ Module.finrank K (W π x s) := by
      rw [he]
      exact Nat.find_min' ex ⟨s, hs, rfl⟩
    exact (Submodule.eq_of_le_of_finrank_le hg hd).symm.le

theorem support_eventually_le (p : M × ℝ) :
    ∀ᶠ q : M × ℝ in 𝓝 p, Wplus π q.1 q.2 ≤ Wplus π p.1 p.2 := by
  obtain ⟨s, hs, he⟩ := stabilizes π p.1 p.2
  rw [he]
  have hc : Continuous (fun q : M × ℝ => q.2 + dist q.1 p.1) :=
    continuous_snd.add (continuous_fst.dist continuous_const)
  have h : p.2 + dist p.1 p.1 < s := by simpa using hs
  filter_upwards [hc.continuousAt (eventually_lt_nhds h)] with q hq
  exact Wplus_le_W π hq

/-- At the limit we may reuse one entire basis. No topology on the field
or on the set of bases is needed. -/
theorem closed_feasible (ι : Type*) [Finite ι] :
    IsClosed {p : ι → M × ℝ | ∃ B : Module.Basis ι K V,
      ∀ i, B i ∈ Wplus π (p i).1 (p i).2} := by
  rw [isClosed_iff_frequently]
  intro p hp
  have h : ∀ᶠ q : ι → M × ℝ in 𝓝 p, ∀ i, Wplus π (q i).1 (q i).2 ≤
      Wplus π (p i).1 (p i).2 :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (support_eventually_le π (p i))
  obtain ⟨q, ⟨B,hB⟩, hq⟩ := (hp.and_eventually h).exists
  exact ⟨B, fun i => hq i (hB i)⟩

end Betti
