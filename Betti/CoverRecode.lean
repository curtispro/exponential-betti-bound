import Betti.CoverEntropy

/-! # Replacing a single generation and refining later partitions -/
noncomputable section
namespace Betti.Tree.Recode
open Real Finset Mixed
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M] {T : Tree n M} {h : ℕ} {a : Label n}

def stopping (T : Tree n M) (h : ℕ) (a : Label n) :=
  (T.Z h a).filter fun i => T.stop i = h+1

structure Data (T : Tree n M) (h : ℕ) (a : Label n) where
  live : h < T.stop a
  Q : Label n → Label n
  B : Label n → Label n
  constQ : ∀ i j, j ∈ T.Z T.N i → Q i = Q j
  constB : ∀ i j, j ∈ T.Z T.N i → B i = B j
  t : ℝ
  t0 : 0 ≤ t
  close : ∀ i ∈ stopping T h a, ∀ j ∈ stopping T h a, Q i = Q j → B i = B j →
    dist (T.X i) (T.X j) ≤ t ∧ |T.r i - T.r j| ≤ t

namespace Data
variable (R : Data T h a)

def groupOf (i : Label n) :=
  if i ∈ stopping T h a then fiber (stopping T h a) R.B i else T.Z h a \ stopping T h a

def merged (i : Label n) := fiber (R.groupOf i) R.Q i

def part (j : ℕ) (i : Label n) :=
  if h < j ∧ i ∈ T.Z h a then
    if j = h+1 ∨ i ∈ stopping T h a then R.merged i else fiber (T.Z j i) R.Q i
  else T.Z j i

theorem group_mem {i : Label n} (hi : i ∈ T.Z h a) : i ∈ R.groupOf i := by
  by_cases hs : i ∈ stopping T h a <;> simp [groupOf, hs, fiber, hi]

theorem group_in {i k : Label n} (hk : k ∈ R.groupOf i) :
    k ∈ T.Z h a ∧ (k ∈ stopping T h a ↔ i ∈ stopping T h a) ∧ R.groupOf k = R.groupOf i := by
  by_cases hs : i ∈ stopping T h a
  · rw [groupOf, if_pos hs] at hk
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hk
    refine ⟨(mem_filter.mp h₁).1, iff_of_true h₁ hs, ?_⟩
    simp [groupOf, h₁, hs, fiber, h₂]
  · rw [groupOf, if_neg hs] at hk
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hk
    exact ⟨h₁, iff_of_false h₂ hs, by simp [groupOf, hs, h₂]⟩

theorem group_fiber (i : Label n) (_hi : i ∈ T.Z h a) :
    (T.Z h a).filter (fun k => R.groupOf k = R.groupOf i) = R.groupOf i := by
  ext k
  rw [mem_filter]
  exact ⟨fun h => h.2 ▸ R.group_mem h.1, fun h => ⟨(R.group_in h).1, (R.group_in h).2.2⟩⟩

include R in
theorem depth {i : Label n} (hi : i ∈ T.Z h a) : h < T.stop i := by
  by_contra! hle
  have hmem : a ∈ T.Z (T.stop i) i := by
    rw [← T.repeated i h hle, T.same h a i hi]
    exact T.mem _ _
  exact R.live.not_ge ((T.leaf i a hmem).1 ▸ hle)

theorem old_terminal {i k : Label n} {j : ℕ} (hj : h < j)
    (hi : i ∈ stopping T h a) (hk : k ∈ T.Z j i) : k ∈ T.Z T.N i := by
  have he := (mem_filter.mp hi).2
  rw [T.repeated i T.N (T.horizon i).le, ← T.repeated i j (by omega)]
  exact hk

theorem old_group {i k : Label n} {j : ℕ} (hj : h < j)
    (hi : i ∈ T.Z h a) (hk : k ∈ T.Z j i) : k ∈ R.groupOf i := by
  have hka : k ∈ T.Z h a := by rw [← T.same h a i hi]; exact T.nested h j hj.le i hk
  by_cases hs : i ∈ stopping T h a
  · have ht := old_terminal hj hs hk
    have he := (Split.term T i ht).1.trans (mem_filter.mp hs).2
    rw [groupOf, if_pos hs]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hka, he⟩, (R.constB i k ht).symm⟩
  · rw [groupOf, if_neg hs]
    refine mem_sdiff.mpr ⟨hka, fun hks => hs ?_⟩
    have hki : i ∈ T.Z j k := by rw [T.same j i k hk]; exact T.mem _ _
    have he := (Split.term T k (old_terminal hj hks hki)).1.trans (mem_filter.mp hks).2
    exact mem_filter.mpr ⟨hi, he⟩

theorem new_in {i k : Label n} {j : ℕ} (hj : h < j) (hi : i ∈ T.Z h a)
    (hk : k ∈ R.part j i) : k ∈ R.merged i := by
  rw [part, if_pos ⟨hj,hi⟩] at hk
  split at hk
  · exact hk
  · obtain ⟨h₁, h₂⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨R.old_group hj hi h₁, h₂⟩

theorem new_lower {i : Label n} {j : ℕ} (hj : h < j) (hi : i ∈ T.Z h a) :
    fiber (T.Z j i) R.Q i ⊆ R.part j i := by
  rw [part, if_pos ⟨hj,hi⟩]
  split
  · intro k hk
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨R.old_group hj hi h₁, h₂⟩
  exact Subset.rfl

theorem prior {i : Label n} {j : ℕ} (hj : j ≤ h) : R.part j i = T.Z j i := by
  simp [part, not_lt.mpr hj]

theorem exterior {i : Label n} {j : ℕ} (hi : i ∉ T.Z h a) : R.part j i = T.Z j i := by
  simp [part, hi]

theorem stopping_cell {i : Label n} {j : ℕ} (hj : h < j) (hi : i ∈ stopping T h a) :
    R.part j i = R.merged i := by simp [part, hj, (mem_filter.mp hi).1, hi]

theorem continuing_cell {i : Label n} {j : ℕ} (hj : h + 1 < j) (hi : i ∉ stopping T h a)
    (ha : i ∈ T.Z h a) : R.part j i = fiber (T.Z j i) R.Q i := by
  simp [part, hi, ha, hj.ne', show h < j by omega]

theorem old_out {i k : Label n} {j : ℕ} (hj : h ≤ j)
    (hi : i ∉ T.Z h a) (hk : k ∈ T.Z j i) : k ∉ T.Z h a := by
  intro hka
  apply hi
  rw [← T.same h a k hka, T.same h i k (T.nested h j hj i hk)]
  exact T.mem _ _

def cells : Cells (Label n) where
  Z := R.part
  mem := by
    intro j i
    by_cases hj : h < j ∧ i ∈ T.Z h a
    · exact R.new_lower hj.1 hj.2 (mem_filter.mpr ⟨T.mem j i, rfl⟩)
    · rw [part, if_neg hj]; exact T.mem _ _
  same := by
    intro j i k hk
    by_cases hj : h < j
    case neg =>
      rw [R.prior (le_of_not_gt hj)] at hk
      rw [R.prior (le_of_not_gt hj), R.prior (le_of_not_gt hj), T.same j i k hk]
    by_cases hi : i ∈ T.Z h a
    case neg =>
      rw [R.exterior hi] at hk
      rw [R.exterior hi, R.exterior (old_out hj.le hi hk), T.same j i k hk]
    obtain ⟨hg, he⟩ := mem_filter.mp (R.new_in hj hi hk)
    obtain ⟨hka, hs, heq⟩ := R.group_in hg
    have hm : R.merged k = R.merged i := by simp [merged, heq, fiber, he]
    rw [part, if_pos ⟨hj,hka⟩, part, if_pos (And.intro hj hi)]
    simp only [hs, hm]
    split
    · rfl
    next h =>
      rw [part, if_pos ⟨hj,hi⟩, if_neg h] at hk
      simp only [fiber, T.same j i k (mem_filter.mp hk).1, he]
  nested := by
    intro j l hjl i k hk
    by_cases hi : i ∈ T.Z h a
    case neg => rw [R.exterior hi] at hk; rw [R.exterior hi]; exact T.nested j l hjl i hk
    by_cases hl : h < l
    case neg =>
      rw [R.prior (le_of_not_gt hl)] at hk
      rw [R.prior (by omega)]
      exact T.nested j l hjl i hk
    have hm := R.new_in hl hi hk
    by_cases hj : h < j
    case neg =>
      have ha := (R.group_in (mem_filter.mp hm).1).1
      rw [R.prior (by omega)]
      exact T.nested j h (by omega) i ((T.same h a i hi).symm ▸ ha)
    rw [part, if_pos ⟨hj,hi⟩]
    split
    · exact hm
    next h0 =>
      rw [R.continuing_cell (by omega) (fun hs => h0 (Or.inr hs)) hi] at hk
      obtain ⟨ho, he⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨T.nested j l hjl i ho, he⟩

end Data
end Betti.Tree.Recode
