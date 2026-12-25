import Betti.CoverTrial

/-! # Constructing the one-level refinement of a terminal cell -/
noncomputable section
namespace Betti.Tree
open Real Finset Metric Mixed
open scoped Classical
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K]
variable (T : Tree n M) (a : Label n) (P : Label n → M × ℝ)

namespace Split

theorem term {i : Label n} (hi : i ∈ T.Z T.N a) :
    T.stop i = T.stop a ∧ T.X i = T.X a ∧ T.r i = T.r a := by
  rw [T.repeated a T.N (T.horizon a).le] at hi
  obtain ⟨h₁, h₂, h₃⟩ := T.leaf a i hi
  exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

theorem after {i : Label n} (hi : i ∈ T.Z T.N a) {j : ℕ} (hj : T.stop a ≤ j) :
    T.Z j i = T.Z T.N a := by
  rw [T.repeated i j (by rw [(term T a hi).1]; exact hj),
    ← T.repeated i T.N (T.horizon i).le, T.same T.N a i hi]

theorem outside {i k : Label n} (hi : i ∉ T.Z T.N a)
    {j : ℕ} (hj : T.stop a ≤ j) (hk : k ∈ T.Z j i) :
    k ∉ T.Z T.N a := by
  intro ha
  apply hi
  rw [← after T a ha hj, T.same j i k hk]
  exact T.mem _ _

def zcell (j : ℕ) (i : Label n) :=
  if T.stop a < j ∧ i ∈ T.Z T.N a then (T.Z T.N a).filter (fun k => P k = P i) else T.Z j i

def center (j : ℕ) (i : Label n) :=
  if T.stop a < j ∧ i ∈ T.Z T.N a then (P i).1 else T.z j i

def stop (i : Label n) := if i ∈ T.Z T.N a then T.stop a + 1 else T.stop i

theorem sub (j : ℕ) (i : Label n) : zcell T a P j i ⊆ T.Z j i := by
  unfold zcell
  split
  next h =>
    rw [after T a h.2 h.1.le]
    exact filter_subset _ _
  exact Subset.rfl

theorem same (j : ℕ) (i k : Label n) (h : k ∈ zcell T a P j i) :
    zcell T a P j k = zcell T a P j i ∧ center T a P j i = center T a P j k := by
  unfold zcell center at *
  by_cases hi : T.stop a < j ∧ i ∈ T.Z T.N a
  · rw [if_pos hi] at h
    obtain ⟨hk, he⟩ := mem_filter.mp h
    have hk' := And.intro hi.1 hk
    simp only [if_pos hi, if_pos hk', he, and_self]
  · rw [if_neg hi] at h
    have hk : ¬ (T.stop a < j ∧ k ∈ T.Z T.N a) := by
      rintro ⟨hl, hp⟩
      exact outside T a (fun hm => hi ⟨hl, hm⟩) hl.le h hp
    simp only [if_neg hi, if_neg hk]
    exact ⟨T.same _ _ _ h, T.onCell _ _ _ h⟩

def cells : Cells (Label n) where
  Z := zcell T a P
  mem := by
    intro j i
    unfold zcell
    split
    next h => exact mem_filter.mpr ⟨h.2, rfl⟩
    exact T.mem _ _
  same := fun j i k hk => (same T a P j i k hk).1
  nested := by
    intro j l h i
    by_cases hi : T.stop a < j ∧ i ∈ T.Z T.N a
    · have hl := And.intro (hi.1.trans_le h) hi.2
      simp only [zcell, if_pos hi, if_pos hl, Subset.rfl]
    · exact (sub T a P l i).trans (by rw [zcell, if_neg hi]; exact T.nested _ _ h i)

def trial (hP : ∀ i, 0 ≤ (P i).2 ∧ (P i).2 ≤ T.D)
    (hout : ∀ i ∉ T.Z T.N a, P i = (T.X i, T.r i)) : Trial n M where
  toCells := cells T a P
  N := T.N + 1
  stop := stop T a
  horizon := by
    intro i
    unfold stop
    split
    · exact Nat.succ_lt_succ (T.horizon a)
    · exact (T.horizon i).trans (Nat.lt_succ_self _)
  root := fun i => by change zcell T a P 0 i = _; simp [zcell, T.root]
  repeated := by
    intro i j hj
    change zcell T a P j i = zcell T a P (stop T a i) i
    by_cases hi : i ∈ T.Z T.N a
    · simp only [stop, if_pos hi] at hj
      simp [stop, hi, zcell, show T.stop a < j from hj]
    · simp only [stop, if_neg hi] at hj
      simp [stop, hi, zcell, T.repeated i j hj]
  X := fun i => (P i).1
  r := fun i => (P i).2
  rnn := fun i => (hP i).1
  leaf := by
    intro i k hk
    change k ∈ zcell T a P (stop T a i) i at hk
    by_cases hi : i ∈ T.Z T.N a
    · simp [zcell, stop, hi] at hk
      simp [stop, hi, hk.1, hk.2]
    · simp [zcell, stop, hi] at hk
      have hn : k ∉ T.Z T.N a := outside T a hi (T.horizon a).le
        (by rw [T.repeated i T.N (T.horizon i).le]; exact hk)
      simp only [stop, if_neg hi, if_neg hn, hout i hi, hout k hn]
      exact T.leaf i k hk
  z := center T a P
  onCell := fun j i k hk => (same T a P j i k hk).2

end Split
end Betti.Tree
