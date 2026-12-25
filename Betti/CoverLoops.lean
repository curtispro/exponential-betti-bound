import Betti.CoverPacking
import Betti.Hinge
import Betti.Support
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.Endomorphism

/-!
# Lower-degree homology of the ball inclusions

This uses actual singular homology and the fundamental group. The inputs
`LowHomology` and `LiftedBallGeometry` below are separate. The former is
about degree zero and the natural degree-one map of based loops. The latter
specifies orbit geometry and the endpoints of lifts, with no homology or
rank hypothesis. The short-loop spanning argument uses connectedness of
the lifted path inside the union of balls about the orbit.
-/

noncomputable section
namespace Betti
open AlgebraicTopology CategoryTheory Metric Module Submodule
open scoped FundamentalGroupoid

universe u
variable (K : Type u) [Field K] {M : Type u} [MetricSpace M]

abbrev Hfun (d : ℕ) := (singularHomologyFunctor.{u} (ModuleCat.{u} K) d).obj (ModuleCat.of K K)
abbrev Hdeg (d : ℕ) (X : Type u) [TopologicalSpace X] :=
  (Hfun K d).obj (TopCat.of X)

def emb {U V : Set M} (h : U ⊆ V) : C(U,V) :=
  ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩

def incH (d : ℕ) {U V : Set M} (h : U ⊆ V) : Hdeg K d U →ₗ[K] Hdeg K d V :=
  ((Hfun K d).map (TopCat.ofHom (emb h))).hom

theorem incH_comp (d : ℕ) {U V W : Set M} (e : U ⊆ V) (f : V ⊆ W) :
    incH K d (e.trans f) = (incH K d f).comp (incH K d e) := by
  have eq : emb (e.trans f) = (emb f).comp (emb e) := rfl
  unfold incH
  rw [eq, TopCat.ofHom_comp, Functor.map_comp]
  rfl

def incπ {U V : Set M} (h : U ⊆ V) (a : U) :
    FundamentalGroup U a →* FundamentalGroup V (emb h a) :=
  Functor.mapAut (FundamentalGroupoid.mk a) (πₘ (TopCat.ofHom (emb h)))

/-- The low-dimensional singular homology statements needed here. The
degree-one class map is additive and natural and its image spans on each
path-connected open set. -/
structure LowHomology (M : Type u) [MetricSpace M] where
  zero : ∀ U : Set M, IsOpen U → IsPathConnected U →
    DimBound (⊤ : Submodule K (Hdeg K 0 U)) 1
  hur : ∀ (U : Set M) (x : U), FundamentalGroup U x → Hdeg K 1 U
  mul : ∀ (U : Set M) (x : U) g h, hur U x (g * h) = hur U x g + hur U x h
  gen : ∀ (U : Set M) (x : U), IsOpen U → IsPathConnected U →
    span K (Set.range (hur U x)) = ⊤
  natural : ∀ {U V : Set M} (h : U ⊆ V) (x : U) g,
    incH K 1 h (hur U x g) = hur V (emb h x) (incπ h x g)

variable {K}
def ballStep (a : M) {r : ℝ} (hr : 0 < r) : ball a r ⊆ ball a (8 * r) :=
  ball_subset_ball (by linarith)

/-- Local data on the universal cover of the enlarged ball. The norm and
distance comparison are only needed for the finite set of nearby translates.
The index convention for the orbit uses left multiplication. -/
def LiftedBallGeometry (M : Type u) [MetricSpace M] (n : ℕ) : Prop :=
  ∀ (a : M) (r : ℝ) (hr : 0 < r),
    let h := ballStep a hr
    let x : ball a r := ⟨a, mem_ball_self hr⟩
    let Γ := FundamentalGroup (ball a (8 * r)) (emb h x)
    ∃ (D : Type u) (_ : MetricSpace D) (o : Γ → D) (v : Γ → Tangent n),
      Function.Injective o ∧
      (∀ g k, dist (o 1) (o (g⁻¹ * k)) = dist (o g) (o k)) ∧
      {g | dist (o 1) (o g) < 2 * r}.Finite ∧
      (∀ g, dist (o 1) (o g) < 2 * r → ‖v g‖ = dist (o 1) (o g)) ∧
      (∀ g k, dist (o 1) (o g) < 2 * r → dist (o 1) (o k) < 2 * r →
        dist (o g) (o k) ≤ ‖v g - v k‖) ∧
      (∀ γ : FundamentalGroup (ball a r) x,
        JoinedIn (⋃ g, ball (o g) r) (o 1) (o (incπ h x γ)))

section Orbit
variable {Γ D V : Type*} [Group Γ] [MetricSpace D] [AddCommGroup V] [Module K V]
  {r : ℝ} {n : ℕ}

private theorem diffClass (c : Γ → V) (hc : ∀ g h, c (g * h) = c g + c h) (g k : Γ) :
    c (g⁻¹ * k) = c k - c g := by
  rw [eq_sub_iff_add_eq, add_comm, ← hc, mul_inv_cancel_left]

/-- A lift staying in the union of the radius-r orbit balls cannot pass
from one coset of the short-loop span to another. -/
theorem orbitSpan (hr : 0 < r) (o : Γ → D)
    (ho : ∀ g k, dist (o 1) (o (g⁻¹ * k)) = dist (o g) (o k))
    (c : Γ → V) (hc : ∀ g h, c (g * h) = c g + c h)
    (γ : Γ) (hγ : JoinedIn (⋃ g, ball (o g) r) (o 1) (o γ)) :
    c γ ∈ span K (c '' {g | g ≠ 1 ∧ dist (o 1) (o g) < 2 * r}) := by
  classical
  let S := span K (c '' {g | g ≠ 1 ∧ dist (o 1) (o g) < 2 * r})
  let U := ⋃ g, ⋃ (_ : c g ∈ S), ball (o g) r
  let T := ⋃ g, ⋃ (_ : c g ∉ S), ball (o g) r
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hT : IsOpen T := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hdis : Disjoint U T := by
    apply Set.disjoint_left.mpr
    intro p hu ht
    obtain ⟨g, hg, hp⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨k, hk, hq⟩ := Set.mem_iUnion₂.mp ht
    have hne : g⁻¹ * k ≠ 1 := fun h => hk ((inv_mul_eq_one.mp h : g = k) ▸ hg)
    have hlt : dist (o 1) (o (g⁻¹ * k)) < 2 * r := by
      rw [ho]
      linarith [mem_ball.mp hp, mem_ball.mp hq, dist_triangle_left (o g) (o k) p]
    have hd : c (g⁻¹ * k) ∈ S := subset_span ⟨_, ⟨hne, hlt⟩, rfl⟩
    rw [diffClass c hc] at hd
    exact hk (by simpa using S.add_mem hd hg)
  have hcover : Set.range hγ.somePath ⊆ U ∪ T := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp (hγ.somePath_mem t)
    by_cases h : c g ∈ S
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨g, h, hg⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨g, h, hg⟩)
  have h1 : c 1 ∈ S := by
    have hh : c 1 = 0 := by simpa using diffClass c hc 1 1
    exact hh.symm ▸ S.zero_mem
  have hstart : (Set.range hγ.somePath ∩ U).Nonempty :=
    ⟨o 1, ⟨0, hγ.somePath.source⟩, Set.mem_iUnion₂.mpr ⟨1, h1, mem_ball_self hr⟩⟩
  have hend := (isPreconnected_range hγ.somePath.continuous).subset_left_of_subset_union
    hU hT hdis hcover hstart (show o γ ∈ Set.range hγ.somePath from ⟨1, hγ.somePath.target⟩)
  by_contra hn
  exact Set.disjoint_left.mp hdis hend (Set.mem_iUnion₂.mpr ⟨γ, hn, mem_ball_self hr⟩)

/-- The shortest-outside-span algorithm applies to the finite family of
nonidentity short translates. No bound on the number of translates enters. -/
theorem orbitRank (o : Γ → D) (v : Γ → Tangent n) (hinj : Function.Injective o)
    (ho : ∀ g k, dist (o 1) (o (g⁻¹ * k)) = dist (o g) (o k))
    (hfin : {g | dist (o 1) (o g) < 2 * r}.Finite)
    (hrad : ∀ g, dist (o 1) (o g) < 2 * r → ‖v g‖ = dist (o 1) (o g))
    (hhinge : ∀ g k, dist (o 1) (o g) < 2 * r → dist (o 1) (o k) < 2 * r →
        dist (o g) (o k) ≤ ‖v g - v k‖)
    (c : Γ → V) (hc : ∀ g h, c (g * h) = c g + c h) :
    DimBound (span K (c '' {g | g ≠ 1 ∧ dist (o 1) (o g) < 2 * r})) (3 ^ n) := by
  classical
  let T := {g | g ≠ 1 ∧ dist (o 1) (o g) < 2 * r}
  letI : Fintype T := (hfin.subset (show T ⊆ _ from fun _ h => h.2)).fintype
  let l : T → ℝ := fun g => dist (o 1) (o g)
  have hl : ∀ g, 0 < l g :=
    fun g => dist_pos.mpr (fun he => g.property.1 (hinj he.symm))
  let w : T → Tangent n := fun g => (l g)⁻¹ • v g
  have hu : ∀ g, ‖w g‖ = 1 := by
    intro g
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hl g).le),
      hrad _ g.property.2]
    exact inv_mul_cancel₀ (hl g).ne'
  have hv : ∀ g : T, v g = l g • w g := by
    intro g
    unfold w
    rw [smul_inv_smul₀ (hl g).ne']
  let gap : T → T → ℝ := fun g k => dist (o g) (o k)
  let C : T → V := fun g => c g
  have hdim : finrank ℝ (Tangent n) = n := by simp [Tangent]
  rw [← hdim]
  refine rankFromShortLoops _ C l w gap ?_ ?_ hl hu ?_ ?_
  · rw [Set.image_eq_range]
  · intro S hs
    let I := Finset.univ.filter (fun i => C i ∉ S)
    have hn : I.Nonempty := by
      obtain ⟨i, hi⟩ := hs
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨j, hj, hm⟩ := Finset.exists_min_image I l hn
    exact ⟨j, (Finset.mem_filter.mp hj).2, fun i hi =>
      hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
  · intro i j _
    have h := pow_le_pow_left₀ dist_nonneg (hhinge i j i.property.2 j.property.2) 2
    rw [norm_sub_sq_real, hrad _ i.property.2, hrad _ j.property.2, hv i, hv j,
      real_inner_smul_left, real_inner_smul_right] at h
    unfold gap l
    unfold l at h
    linarith
  · intro i j hshort
    by_cases heq : i = j
    · rw [heq, sub_self]
      exact zero_mem _
    have hne : (i : Γ)⁻¹ * j ≠ 1 := by
      intro he
      have he' : i = j := Subtype.ext (inv_mul_eq_one.mp he)
      exact heq he'
    have hlen : dist (o 1) (o ((i : Γ)⁻¹ * j)) < l j := by
      rw [ho]
      exact hshort
    let k : T := ⟨(i : Γ)⁻¹ * j, hne, hlen.trans j.property.2⟩
    exact subset_span ⟨k, hlen, diffClass c hc i j⟩

end Orbit

/-- The rank of the inclusion from a ball to its eightfold enlargement. -/
theorem ballH₁ {n : ℕ} (L : LowHomology K M) (G : LiftedBallGeometry M n)
    (a : M) {r : ℝ} (hr : 0 < r) (hc : IsPathConnected (ball a r)) :
    DimBound (LinearMap.range (incH K 1 (ballStep a hr))) (3 ^ n) := by
  let e := ballStep a hr
  let x : ball a r := ⟨a, mem_ball_self hr⟩
  let c := L.hur (ball a (8 * r)) (emb e x)
  obtain ⟨D, hD, o, v, hi, ho, hf, hv, hh, hp⟩ := G a r hr
  apply (orbitRank o v hi ho hf hv hh c (L.mul _ _)).mono
  let S := span K (c '' {g | g ≠ 1 ∧ dist (o 1) (o g) < 2 * r})
  have htop : ⊤ ≤ S.comap (incH K 1 e) := by
    rw [← L.gen _ x isOpen_ball hc]
    apply span_le.mpr
    rintro _ ⟨γ, rfl⟩
    change incH K 1 e (L.hur (ball a r) x γ) ∈ S
    rw [L.natural]
    exact orbitSpan hr o ho c (L.mul _ _) _ (hp γ)
  rintro _ ⟨z, rfl⟩
  exact htop (Submodule.mem_top (x := z))

end Betti
