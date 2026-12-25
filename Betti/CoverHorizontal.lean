import Betti.CoverRows

/-! # The unreduced Čech row of singular chains -/
noncomputable section
namespace Betti.Cech
open Prism
open scoped Classical
set_option maxHeartbeats 400000
universe u
variable (K : Type u) [Field K]
section
variable {I : Type u} [Fintype I] [DecidableEq I] {W W' : I → Type u}
   [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
   [∀ i, AddCommGroup (W' i)] [∀ i, Module K (W' i)]
   {V : Type u} [AddCommGroup V] [Module K V]

def sumBlocks (f : ∀ i, W i →ₗ[K] V) : (∀ i, W i) →ₗ[K] V :=
  ∑ i, (f i).comp (LinearMap.proj i)

theorem onBlock (f : ∀ i, W i →ₗ[K] V) (i : I) (x : W i) :
    sumBlocks K f (LinearMap.single K W i x) = f i x := by
  unfold sumBlocks
  rw [LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem block_sum (x : ∀ i, W i) :
    ∑ i, LinearMap.single K W i (x i) = x := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp

omit [Fintype I] in
theorem diag_single (f : ∀ i, W i →ₗ[K] W' i) (i : I) (x : W i) :
    (fun j => f j (LinearMap.single K W i x j)) = LinearMap.single K W' i (f i x) := by
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

end

variable {M : Type u} [MetricSpace M] (s : Finset M)
  (A : M → Set M) (d : ℕ)
abbrev entry (i : s) := LinearMap.single K (fun j : s => ↥(C K d (A j))) i

abbrev cell {k : ℕ} (I : Faces s k) :=
  LinearMap.single K (fun J : Faces s k => ↥(C K d (meetAt A J))) I

theorem aug_entry (i : s) (x : C K d (A i)) :
    aug K s A d (entry K s A d i x) = mapC K d (emb (intoUnion A i.property)) x :=
  onBlock K (fun j : s => mapC K d (emb (intoUnion A j.property))) i x

theorem v0_entry (i : s) (x : C K (d+1) (A i)) :
    v0 K s A d (entry K s A (d+1) i x) = entry K s A d i (δ K d x) :=
  diag_single K (fun j : s => δ K (X := A j) d) i x

theorem v_cell {k : ℕ} (I : Faces s k) (x : C K (d+1) (meetAt A I)) :
    v K s A k d (cell K s A (d+1) I x) = cell K s A d I (δ K d x) :=
  diag_single K (fun J : Faces s k => δ K (X := meetAt A J) d) I x

variable {A} {B : M → Set M}
theorem incl0_entry (h : ∀ i, A i ⊆ B i) (i : s) (x : C K d (A i)) :
    incl0 K s h d (entry K s A d i x) =
      entry K s B d i (mapC K d (emb (h i)) x) :=
  diag_single K (fun j : s => mapC K d (emb (h j))) i x

theorem incl_cell (h : ∀ i, A i ⊆ B i) {k : ℕ} (I : Faces s k) (x : C K d (meetAt A I)) :
    incl K s h k d (cell K s A d I x) =
      cell K s B d I (mapC K d (emb (meetMono h I)) x) :=
  diag_single K (fun J : Faces s k => mapC K d (emb (meetMono h J))) I x

variable (A)
omit [MetricSpace M] in
theorem meet_le {k : ℕ} (I : Faces s k) (i : Fin k) : meetAt A I ⊆ A (I i) :=
  Set.iInter₂_subset _ (Set.mem_range_self i)

omit [MetricSpace M] in
theorem into_meet {k : ℕ} (I : Faces s k) (x : M) (h : ∀ i, x ∈ A (I i)) :
    x ∈ meetAt A I := by
  apply Set.mem_iInter₂.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

abbrev pairAt (J : Faces s 3) (a b : Fin 3) : Faces s 2 := ![J a,J b]

omit [MetricSpace M] in
theorem meet_pair (J : Faces s 3) (a b : Fin 3) :
    meetAt A J ⊆ meetAt A (pairAt s J a b) := by
  intro x h
  apply into_meet
  intro i
  fin_cases i
  · exact meet_le s A J a h
  · exact meet_le s A J b h

def endpoint (I : Faces s 2) (i : Fin 2) :
    C K d (meetAt A I) →ₗ[K] L0 K s A d :=
  (entry K s A d (I i)).comp (mapC K d (emb (meet_le s A I i)))

def edge (J : Faces s 3) (a b : Fin 3) :
    C K d (meetAt A J) →ₗ[K] L K s A 2 d :=
  (cell K s A d (pairAt s J a b)).comp (mapC K d (emb (meet_pair s A J a b)))

def horiz1 : L K s A 2 d →ₗ[K] L0 K s A d :=
  sumBlocks K (fun I => endpoint K s A d I 1 - endpoint K s A d I 0)

def horiz2 : L K s A 3 d →ₗ[K] L K s A 2 d :=
  sumBlocks K (fun J => edge K s A d J 1 2 - edge K s A d J 0 2 + edge K s A d J 0 1)

theorem h1_cell (I : Faces s 2) (c : C K d (meetAt A I)) :
    horiz1 K s A d (cell K s A d I c) =
    entry K s A d (I 1) (mapC K d (emb (meet_le s A I 1)) c) -
    entry K s A d (I 0) (mapC K d (emb (meet_le s A I 0)) c) :=
  onBlock K (fun J => endpoint K s A d J 1 - endpoint K s A d J 0) I c

theorem h2_cell (J : Faces s 3) (c : C K d (meetAt A J)) :
    horiz2 K s A d (cell K s A d J c) =
    cell K s A d (pairAt s J 1 2) (mapC K d (emb (meet_pair s A J 1 2)) c) -
    cell K s A d (pairAt s J 0 2) (mapC K d (emb (meet_pair s A J 0 2)) c) +
    cell K s A d (pairAt s J 0 1) (mapC K d (emb (meet_pair s A J 0 1)) c) :=
  onBlock K (fun I => edge K s A d I 1 2 - edge K s A d I 0 2 + edge K s A d I 0 1) J c

theorem aug_h1 (x : L K s A 2 d) : aug K s A d (horiz1 K s A d x) = 0 := by
  rw [← block_sum K x,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change aug K s A d (horiz1 K s A d (cell K s A d i _)) = 0
  rw [h1_cell,map_sub,aug_entry,aug_entry,mapC_comp,mapC_comp,sub_self]

theorem h1_edge (J : Faces s 3) (a b : Fin 3) (c : C K d (meetAt A J)) :
    horiz1 K s A d (cell K s A d (pairAt s J a b) (mapC K d (emb (meet_pair s A J a b)) c)) =
    entry K s A d (J b) (mapC K d (emb (meet_le s A J b)) c) -
    entry K s A d (J a) (mapC K d (emb (meet_le s A J a)) c) := by
  rw [h1_cell,mapC_comp,mapC_comp]
  rfl

theorem h1_h2 (x : L K s A 3 d) : horiz1 K s A d (horiz2 K s A d x) = 0 := by
  rw [← block_sum K x,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change horiz1 K s A d (horiz2 K s A d (cell K s A d i _)) = 0
  rw [h2_cell,map_add,map_sub,h1_edge,h1_edge,h1_edge]
  abel

theorem comm1 (x : L K s A 2 (d+1)) :
    v0 K s A d (horiz1 K s A (d+1) x) = horiz1 K s A d (v K s A 2 d x) := by
  rw [← block_sum K x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h1_cell, map_sub, v0_entry, v0_entry, naturalδ, naturalδ, v_cell, h1_cell]

theorem comm2 (x : L K s A 3 (d+1)) :
    v K s A 2 d (horiz2 K s A (d+1) x) = horiz2 K s A d (v K s A 3 d x) := by
  rw [← block_sum K x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h2_cell, map_add, map_sub, v_cell, v_cell, v_cell, naturalδ, naturalδ, naturalδ, v_cell,
    h2_cell]

variable {A} (h : ∀ i, A i ⊆ B i)
theorem natural1 (x : L K s A 2 d) :
    incl0 K s h d (horiz1 K s A d x) = horiz1 K s B d (incl K s h 2 d x) := by
  rw [← block_sum K x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h1_cell,map_sub,incl0_entry,incl0_entry,incl_cell,h1_cell,mapC_comp,mapC_comp,
    mapC_comp,mapC_comp]

theorem natural2 (x : L K s A 3 d) :
    incl K s h 2 d (horiz2 K s A d x) = horiz2 K s B d (incl K s h 3 d x) := by
  rw [← block_sum K x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h2_cell,map_add,map_sub,incl_cell,incl_cell,incl_cell,incl_cell,h2_cell,
    mapC_comp,mapC_comp,mapC_comp,mapC_comp,mapC_comp,mapC_comp]

end Betti.Cech
