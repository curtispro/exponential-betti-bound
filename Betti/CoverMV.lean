import Betti.CoverLoops
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The Mayer–Vietoris inputs and the first page

The input `OpenCoverMV` gives the two associated graded maps in total degree
two for arbitrary nested finite open covers. It refers to singular homology
with field coefficients. There are no constants or rank bounds in this input.
The rank estimates here are proved for the actual inclusion maps.
-/

noncomputable section
namespace Betti
open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric Module Submodule

section
variable {K X Y Z V : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] [AddCommGroup V] [Module K V]

/-- The domain of a graded map is a quotient of the given filtration term.
The graded target can be included in a larger quotient. -/
def InducedPage (a : X →ₗ[K] Y) (N : Submodule K Z) (b : Z →ₗ[K] V) : Prop :=
  ∃ q : (Z ⧸ N) →ₗ[K] V, SubquotientMap a q ∧ b = q.comp N.mkQ

theorem InducedPage.bound {a : X →ₗ[K] Y} {N : Submodule K Z} {b : Z →ₗ[K] V}
    {r : ℕ} (h : InducedPage a N b) (ha : DimBound (LinearMap.range a) r) :
    DimBound (LinearMap.range b) r := by
  obtain ⟨q, hq, rfl⟩ := h
  apply (hq.bound ha).mono
  rintro _ ⟨x, rfl⟩
  exact ⟨N.mkQ x, rfl⟩

end

universe u
variable (K : Type u) [Field K] {M : Type u} [MetricSpace M]

def setsUnion (s : Finset M) (A : M → Set M) := ⋃ i ∈ s, A i
/-- Ordered tuples with repetitions give the unreduced Čech complex. -/
abbrev Faces (s : Finset M) (k : ℕ) := Fin k → s

def meetAt (A : M → Set M) {s : Finset M} {k : ℕ} (I : Faces s k) :=
  ⋂ i ∈ Set.range (fun j => (I j).val), A i

omit [MetricSpace M] in
theorem unionMono (s : Finset M) {A B : M → Set M} (h : ∀ i, A i ⊆ B i) :
    setsUnion s A ⊆ setsUnion s B :=
  Set.iUnion₂_mono fun i _ => h i
omit [MetricSpace M] in
theorem meetMono {A B : M → Set M} (h : ∀ i, A i ⊆ B i) {s : Finset M} {k : ℕ} (I : Faces s k) :
    meetAt A I ⊆ meetAt B I :=
  Set.iInter₂_mono fun i _ => h i

/-- The first page map in bidegree (k-1,d) for k positive. -/
def pageMap (s : Finset M) (k d : ℕ) {A B : M → Set M} (h : ∀ i, A i ⊆ B i) :
    (∀ I : Faces s k, Hdeg K d (meetAt A I)) →ₗ[K]
    (∀ I : Faces s k, Hdeg K d (meetAt B I)) :=
  { toFun := fun z I => incH K d (meetMono h I) (z I)
    map_add' := fun x y => by ext I; exact map_add (incH K d (meetMono h I)) _ _
    map_smul' := fun t x => by ext I; exact map_smul (incH K d (meetMono h I)) _ _ }

def intoUnion {s : Finset M} (A : M → Set M) {i : M} (hi : i ∈ s) :
    A i ⊆ setsUnion s A := fun _ h => Set.mem_iUnion₂.mpr ⟨i, hi, h⟩

/-- The filtration-zero term is the sum of the single-set images. -/
def edgeSpace (s : Finset M) (A : M → Set M) : Submodule K (Hdeg K 2 (setsUnion s A)) :=
  ⨆ i, ⨆ hi : i ∈ s, LinearMap.range (incH K 2 (intoUnion A hi))

/-- A finite open-cover filtration, natural for nested families. All the
maps appearing here are induced by inclusions of sets. -/
def OpenCoverMV (M : Type u) [MetricSpace M] : Prop :=
  ∀ s : Finset M,
  ∃ F : ∀ A : M → Set M, Submodule K (Hdeg K 2 (setsUnion s A)),
  ∀ A B : M → Set M, (∀ i, IsOpen (A i)) → (∀ i, IsOpen (B i)) →
  ∀ h : ∀ i, A i ⊆ B i,
    let f := incH K 2 (unionMono s h)
    InducedPage (pageMap K s 3 0 h) (F A) ((F B).mkQ.comp f) ∧
    InducedPage (pageMap K s 2 1 h) ((edgeSpace K s A).comap (F A).subtype)
      ((edgeSpace K s B).mkQ.comp (f.comp (F A).subtype))

theorem emptyHomology (d : ℕ) (U : Set M) (h : ¬U.Nonempty) :
    Subsingleton (Hdeg K d U) := by
  letI : IsEmpty U := ⟨fun x => h ⟨x, x.property⟩⟩
  apply ModuleCat.isZero_iff_subsingleton.mp
  by_cases hd : d = 0
  · subst d
    apply IsZero.of_iso _
      (singularHomologyFunctorZeroOfTotallyDisconnectedSpace
        (ModuleCat K) (ModuleCat.of K K) (TopCat.of U))
    let F := Discrete.functor (fun _ : U => ModuleCat.of K K)
    exact ((isColimitEquivIsInitialOfIsEmpty (ModuleCat K) (colimit.cocone F))
      (colimit.isColimit F)).isZero
  · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat K) d (ModuleCat.of K K) (TopCat.of U) hd

/-- A bound for each intersection induces the ordered-tuple page factor. -/
theorem pageBound (s : Finset M) {k d r : ℕ} {A B : M → Set M}
    (h : ∀ i, A i ⊆ B i)
    (hi : ∀ I : Faces s k,
      DimBound (LinearMap.range (incH K d (meetMono h I))) r) :
    DimBound (LinearMap.range (pageMap K s k d h)) (s.card ^ k * r) := by
  have hc : Fintype.card (Faces s k) = s.card ^ k := by
    simp [Faces]
  rw [← hc]
  apply DimBound.blocks (f := fun I : Faces s k => incH K d (meetMono h I))
  · exact hi
  · exact fun z I => ⟨z I, rfl⟩

def ballsAt (M : Type u) [MetricSpace M] (r : ℝ) : M → Set M := fun a => ball a r

def enlarge {r : ℝ} (hr : 0 < r) (a : M) :
    ballsAt M r a ⊆ ballsAt M (16 * r) a := ball_subset_ball (by linarith)

variable {K}

/-- The empty-intersection case and the two concentric-ball factorizations
are handled before taking the finite direct sum. -/
theorem interBound {d r : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hstep : ∀ a : M, DimBound (LinearMap.range (incH K d (ballStep a hρ))) r)
    {s : Finset M} {k : ℕ} (I : Faces s k) (hi : 0 < k) :
    DimBound (LinearMap.range (incH K d (meetMono (enlarge hρ) I))) r := by
  by_cases hn : (meetAt (ballsAt M ρ) I).Nonempty
  · let a := (I ⟨0,hi⟩).val
    have ha : a ∈ Set.range (fun j => (I j).val) := ⟨⟨0,hi⟩,rfl⟩
    obtain ⟨h₀, _, h₂⟩ := nestedIntersections _ (a := a) ha (r := ρ) hn
    have he : incH K d (meetMono (enlarge hρ) I) =
        (incH K d h₂).comp ((incH K d (ballStep a hρ)).comp (incH K d h₀)) := by
      rw [← incH_comp, ← incH_comp]
    rw [he]
    apply ((hstep a).map (incH K d h₂)).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨incH K d h₀ x, rfl⟩, rfl⟩
  · letI := emptyHomology K d _ hn
    apply (DimBound.range_of_domain _).weaken
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _

theorem pageZero (s : Finset M) (L : LowHomology K M)
    {ρ : ℝ} (hρ : 0 < ρ) (conn : ∀ a : M, IsPathConnected (ball a ρ)) :
    DimBound (LinearMap.range (pageMap K s 3 0 (enlarge hρ))) (s.card ^ 3) := by
  rw [← Nat.mul_one (s.card ^ 3)]
  refine pageBound K s _ fun I => interBound hρ ?_ I (by omega)
  intro a
  apply ((L.zero _ isOpen_ball (conn a)).map (incH K 0 (ballStep a hρ))).mono
  rintro _ ⟨x, rfl⟩
  exact ⟨x, Submodule.mem_top, rfl⟩

theorem pageOne {n : ℕ} (s : Finset M) (L : LowHomology K M) (G : LiftedBallGeometry M n)
    {ρ : ℝ} (hρ : 0 < ρ) (conn : ∀ a : M, IsPathConnected (ball a ρ)) :
    DimBound (LinearMap.range (pageMap K s 2 1 (enlarge hρ))) (s.card ^ 2 * 3 ^ n) := by
  refine pageBound K s _ fun I => interBound hρ ?_ I (by omega)
  exact fun a => ballH₁ L G a hρ (conn a)

end Betti
