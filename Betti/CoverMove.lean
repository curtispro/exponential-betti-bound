import Betti.CoverRecode

/-! # A deterministic representative minimizing the weighted ancestor cost -/
noncomputable section
namespace Betti.Tree.Recode.Data
open Real Finset Mixed
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K]
  {T : Tree n M} {h : ℕ} {a : Label n} (R : Data T h a)

def ancestors (T : Tree n M) (h : ℕ) (i : Label n) :=
  ∑ j ∈ range (h+1), q^j * (T.dev j i)^2

def pick (a : Label n) (A : Finset (Label n)) (f : Label n → ℝ) :=
  if ha : A.Nonempty then Classical.choose (A.exists_min_image f ha) else a

theorem pick_spec (A : Finset (Label n)) (f : Label n → ℝ) (hA : A.Nonempty) :
    pick a A f ∈ A ∧ ∀ i ∈ A, f (pick a A f) ≤ f i := by
  rw [pick, dif_pos hA]
  exact Classical.choose_spec (A.exists_min_image f hA)

def rep (i : Label n) := pick a (R.merged i) (ancestors T h)
def high (i : Label n) := pick a (R.merged i) (fun j => -T.r j)

def X (i : Label n) := if i ∈ stopping T h a then T.X (R.rep i) else T.X i
def rad (i : Label n) := if i ∈ stopping T h a then T.r (R.high i) + R.t else T.r i
def center (j : ℕ) (i : Label n) :=
  if h < j ∧ i ∈ T.Z h a then
    if i ∈ stopping T h a then R.X i
    else if j = h + 1 then T.X (R.Q i) else T.z j i
  else T.z j i

theorem mself {i : Label n} (hi : i ∈ T.Z h a) : i ∈ R.merged i :=
  mem_filter.mpr ⟨R.group_mem hi, rfl⟩

theorem meq {i k : Label n} (hk : k ∈ R.merged i) :
    R.merged k = R.merged i := by
  obtain ⟨hg, he⟩ := mem_filter.mp hk
  simp [merged, (R.group_in hg).2.2, fiber, he]

theorem stop_eq {i k : Label n} (hi : i ∈ stopping T h a) (hk : k ∈ R.merged i) :
    k ∈ stopping T h a ∧ R.X i = R.X k ∧ R.rad i = R.rad k := by
  have hs := (R.group_in (mem_filter.mp hk).1).2.1.mpr hi
  exact ⟨hs, by simp [X, hi, hs, rep, R.meq hk], by simp [rad, hi, hs, high, R.meq hk]⟩

theorem rep_mem {i : Label n} (hi : i ∈ stopping T h a) :
    R.rep i ∈ R.merged i ∧ ancestors T h (R.rep i) ≤ ancestors T h i := by
  have hm := R.mself (mem_filter.mp hi).1
  have hh := pick_spec (a := a) _ (ancestors T h) ⟨i,hm⟩
  exact ⟨hh.1, hh.2 i hm⟩

theorem moved {i : Label n} (hi : i ∈ stopping T h a) :
    T.r i + dist (T.X i) (R.X i) ≤ R.rad i ∧ R.rad i ≤ T.r i + 2 * R.t := by
  have hm := R.mself (mem_filter.mp hi).1
  have hh : R.high i ∈ R.merged i ∧ T.r i ≤ T.r (R.high i) := by
    have hh := pick_spec (a := a) _ (fun j => -T.r j) ⟨i,hm⟩
    exact ⟨hh.1, neg_le_neg_iff.mp (hh.2 _ hm)⟩
  have he : ∀ k ∈ R.merged i, dist (T.X i) (T.X k) ≤ R.t ∧ |T.r i - T.r k| ≤ R.t := by
    intro k hk
    obtain ⟨hg, hq⟩ := mem_filter.mp hk
    rw [groupOf, if_pos hi] at hg
    exact R.close i hi k (mem_filter.mp hg).1 hq.symm (mem_filter.mp hg).2.symm
  rw [X, if_pos hi, rad, if_pos hi]
  exact ⟨add_le_add hh.2 (he _ (R.rep_mem hi).1).1,
    by linarith only [(abs_le.mp (he _ hh.1).2).1]⟩

theorem center_const (j : ℕ) (i k : Label n) (hk : k ∈ R.part j i) :
    R.center j i = R.center j k := by
  by_cases hj : h < j
  case neg =>
    rw [R.prior (le_of_not_gt hj)] at hk
    simp [center, hj, T.onCell j i k hk]
  by_cases hi : i ∈ T.Z h a
  case neg =>
    rw [R.exterior hi] at hk
    simp [center, hi, old_out hj.le hi hk, T.onCell j i k hk]
  have hm := R.new_in hj hi hk
  obtain ⟨hka, hs, _⟩ := R.group_in (mem_filter.mp hm).1
  by_cases h1 : i ∈ stopping T h a
  · simp [center, hj, hi, hka, hs, h1, (R.stop_eq h1 hm).2.1]
  by_cases he : j = h+1
  · simp [center, hi, hka, hs, h1, he, (mem_filter.mp hm).2]
  rw [R.continuing_cell (by omega) h1 hi] at hk
  simp [center, hj, hi, hka, hs, h1, he, T.onCell j i k (mem_filter.mp hk).1]

theorem r_nn (i : Label n) : 0 ≤ R.rad i := by
  rw [rad]
  split
  · exact add_nonneg (T.rnn _) R.t0
  exact T.rnn _

def trial : Trial n M where
  toCells := R.cells
  N := T.N
  stop := T.stop
  horizon := T.horizon
  root := fun i => (R.prior (Nat.zero_le h)).trans (T.root i)
  repeated := by
    intro i j hj
    change R.part j i = R.part (T.stop i) i
    by_cases hi : i ∈ T.Z h a
    case neg => rw [R.exterior hi, R.exterior hi, T.repeated i j hj]
    have hd := R.depth hi
    by_cases hs : i ∈ stopping T h a
    · rw [R.stopping_cell (hd.trans_le hj) hs, R.stopping_cell hd hs]
    have hlt : h+1 < T.stop i := lt_of_le_of_ne hd (fun he => hs (mem_filter.mpr ⟨hi,he.symm⟩))
    rw [R.continuing_cell (hlt.trans_le hj) hs hi, R.continuing_cell hlt hs hi,
      T.repeated i j hj]
  X := R.X
  r := R.rad
  rnn := R.r_nn
  leaf := by
    intro i k hk
    change k ∈ R.part (T.stop i) i at hk
    by_cases hs : i ∈ stopping T h a
    · have hdi := (mem_filter.mp hs).2
      rw [R.stopping_cell (by omega) hs] at hk
      obtain ⟨hks, he⟩ := R.stop_eq hs hk
      exact ⟨hdi.trans (mem_filter.mp hks).2.symm, he⟩
    have hki : k ∈ T.Z (T.stop i) i := by
      by_cases hi : i ∈ T.Z h a
      · have hd := R.depth hi
        have hlt : h+1 < T.stop i := lt_of_le_of_ne hd (fun he => hs (mem_filter.mpr ⟨hi,he.symm⟩))
        rw [R.continuing_cell hlt hs hi] at hk
        exact (mem_filter.mp hk).1
      rw [R.exterior hi] at hk
      exact hk
    obtain ⟨hd,hx,hr⟩ := T.leaf i k hki
    have hks : k ∉ stopping T h a := by
      intro hh
      obtain ⟨hka,hd'⟩ := mem_filter.mp hh
      have he := hd.trans hd'
      have hii := T.nested h (T.stop i) (by omega) i hki
      have hia : i ∈ T.Z h a := by
        rw [← T.same h a k hka, T.same h i k hii]
        exact T.mem _ _
      exact hs (mem_filter.mpr ⟨hia,he⟩)
    simp [X,rad,hs,hks,hd,hx,hr]
  z := R.center
  onCell := R.center_const

theorem supported (proj : H₂ K M →ₗ[K] Space n K)
    (b : Module.Basis (Label n) K (Space n K))
    (hb : ∀ i, b i ∈ Wplus proj (T.X i) (T.r i)) (i : Label n) :
    b i ∈ Wplus proj (R.trial.X i) (R.trial.r i) := by
  change b i ∈ Wplus proj (R.X i) (R.rad i)
  by_cases hi : i ∈ stopping T h a
  · exact Wplus_mono proj (R.moved hi).1 (hb i)
  simp [X, rad, hi, hb i]

end Betti.Tree.Recode.Data
