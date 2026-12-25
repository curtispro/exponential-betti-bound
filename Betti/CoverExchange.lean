import Betti.CoverMV

/-!
# Exchange theorem for projected singular homology

This file combines the net construction, intersection estimates, two
filtration drops and exchange of supported basis vectors. The two
topological inputs and the two comparison inputs are explicit arguments,
so the exact boundary of this result is visible in its type.
-/

noncomputable section
namespace Betti
open Metric Module Submodule

universe u
variable {K : Type u} [Field K] {M : Type u} [MetricSpace M]
  {V : Type*} [AddCommGroup V] [Module K V]
  (π : H₂ K M →ₗ[K] V)

def ambient (U : Set M) := π.comp (induced K (incl U))

theorem ambient_comp {U T : Set M} (e : U ⊆ T) :
    (ambient π T).comp (incH K 2 e) = ambient π U := by
  ext x
  change π (induced K (incl T) (induced K (emb e) x)) = π (induced K (incl U) x)
  rw [← induced_comp]
  rfl

def childUnion (s : Finset M) (r : ℝ) : Set V :=
  ⋃ i ∈ s, (W π i r : Set V)

def coverN (n : ℕ) : ℕ := 102401 ^ n
def coverError (n : ℕ) : ℕ := (coverN n) ^ 3 + (coverN n) ^ 2 * 3 ^ n

theorem edgeSpace_image (s : Finset M) (r : ℝ) :
    (edgeSpace K s (ballsAt M r)).map (ambient π (setsUnion s (ballsAt M r))) ≤
      span K (childUnion π s r) := by
  apply Submodule.map_le_iff_le_comap.mpr
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [← Submodule.map_le_iff_le_comap, ← LinearMap.range_comp, ambient_comp]
  intro z hz
  exact subset_span (Set.mem_iUnion₂.mpr ⟨i, hi, hz⟩)

theorem coverError_le (n : ℕ) : coverError n ≤ 2 * (coverN n) ^ 3 := by
  have h : 3 ^ n ≤ coverN n := by
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 102401) _
  have h₂ : (coverN n) ^ 2 * 3 ^ n ≤ (coverN n) ^ 3 := by
    rw [pow_succ (coverN n) 2]
    exact Nat.mul_le_mul le_rfl h
  rw [two_mul]
  exact Nat.add_le_add le_rfl h₂

theorem rankThroughNet {n : ℕ} (L : LowHomology K M) (G : LiftedBallGeometry M n)
    (mv : OpenCoverMV K M) (conn : ∀ (a : M) (t : ℝ), 0 < t → IsPathConnected (ball a t))
    (x : M) {r : ℝ} (hr : 0 < r) (s : Finset M) (hs : s.card ≤ coverN n)
    (hc : ball x (2 * r) ⊆ ⋃ y ∈ s, ball y (r / 25600)) :
    DimBound ((Wplus π x r).map (span K (childUnion π s (r / 100))).mkQ)
      (coverError n) := by
  let ρ := r / 25600
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hσ : 0 < 16 * ρ := by positivity
  have hrad : r / 100 = 16 * (16 * ρ) := by unfold ρ; ring
  rw [hrad]
  let A := ballsAt M ρ
  let B := ballsAt M (16 * ρ)
  let C := ballsAt M (16 * (16 * ρ))
  let e : setsUnion s A ⊆ setsUnion s B := unionMono s (enlarge hρ)
  let f : setsUnion s B ⊆ setsUnion s C := unionMono s (enlarge hσ)
  let p := incH K 2 e
  let q := incH K 2 f
  let t := ambient π (setsUnion s C)
  have him : Wplus π x r ≤ LinearMap.range (t.comp (q.comp p)) := by
    have heq : t.comp (q.comp p) = ambient π (setsUnion s A) := by
      unfold t q p
      rw [← incH_comp, ambient_comp]
    rw [heq]
    exact (Wplus_le_W π (x := x) (y := x) (r := r) (s := 2 * r)
      (by rw [dist_self]; linarith)).trans (imageIn_mono π hc)
  obtain ⟨F, hf⟩ := mv s
  have h20 := (hf A B (fun _ => isOpen_ball) (fun _ => isOpen_ball) (enlarge hρ)).1
  have h11 := (hf B C (fun _ => isOpen_ball) (fun _ => isOpen_ball) (enlarge hσ)).2
  have ha := h20.bound (pageZero s L hρ (fun a => conn a _ hρ))
  have hb := h11.bound (pageOne s L G hσ (fun a => conn a _ hσ))
  have h := twoStageCover p q t (F B) (edgeSpace K s C) (Wplus π x r)
    (span K (childUnion π s (16 * (16 * ρ)))) him (edgeSpace_image π s _) ha hb
  exact h.weaken (Nat.add_le_add (Nat.pow_le_pow_left hs 3)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2)))

/-- The local quotient rank estimate of Section 1 for any linear projection.
The pointwise comparison gives a net of controlled size. -/
theorem localCoverRank {n : ℕ} (L : LowHomology K M) (G : LiftedBallGeometry M n)
    (mv : OpenCoverMV K M) (conn : ∀ (a : M) (t : ℝ), 0 < t → IsPathConnected (ball a t))
    (x : M) {r : ℝ} (hr : 0 < r) (c : ComparisonAt x n) :
    ∃ s : Finset M, (s : Set M) ⊆ ball x (2 * r) ∧ s.card ≤ coverN n ∧
      DimBound ((Wplus π x r).map (span K (childUnion π s (r / 100))).mkQ)
        (coverError n) := by
  obtain ⟨s, hs, hcard, _, hcov⟩ := localNet x hr c.vec
    (fun y hy => (c.radial y).le.trans (mem_ball.mp hy).le)
    (fun y _ z _ => by rw [dist_eq_norm]; exact c.hinge y z)
  have hN : s.card ≤ coverN n := by simpa [coverN, Tangent] using hcard
  exact ⟨s, hs, hN, rankThroughNet π L G mv conn x hr s hN hcov⟩

/-- Residual label bound. The new basis agrees with the old one on all
labels outside A. At most `coverError n` labels still need the parent ball.
All other labels in A have support in one of the radius-r/100 balls. -/
theorem coverExchange {ι : Type*} [Fintype ι] {n : ℕ}
    (L : LowHomology K M) (G : LiftedBallGeometry M n)
    (mv : OpenCoverMV K M) (conn : ∀ (a : M) (t : ℝ), 0 < t → IsPathConnected (ball a t))
    (x : M) {r : ℝ} (hr : 0 < r) (c : ComparisonAt x n)
    (b : Basis ι K V) (A : Set ι) (hA : ∀ i ∈ A, b i ∈ Wplus π x r) :
    ∃ (s : Finset M) (b' : Basis ι K V) (R : Set ι),
      (s : Set M) ⊆ ball x (2 * r) ∧ s.card ≤ coverN n ∧
      R ⊆ A ∧ R.ncard ≤ coverError n ∧
      (∀ i ∉ A, b' i = b i) ∧ (∀ i ∈ R, b' i ∈ Wplus π x r) ∧
      (∀ i ∈ A \ R, ∃ y ∈ s, b' i ∈ Wplus π y (r / 100)) := by
  obtain ⟨s, hs, hN, hq⟩ := localCoverRank π L G mv conn x hr c
  obtain ⟨b', R, hR, hE, he, hS, hold⟩ :=
    exchangeSupported b A _ _ hA hq
  refine ⟨s, b', R, hs, hN, hR, hE, he, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, heq⟩ := hold i hi
    rw [← heq]
    exact hA j hj
  · intro i hi
    obtain ⟨y, hy, hh⟩ := Set.mem_iUnion₂.mp (hS i hi)
    exact ⟨y, hy, W_le_plus π y _ hh⟩

end Betti
