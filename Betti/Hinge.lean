import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A logarithm chooses one shortest vector for each endpoint. It is not
required to be continuous. Only approximate directions near 0, the radial equality and
the Toponogov inequality are used. -/
noncomputable section
namespace Betti
open Finset Metric Filter
open scoped Topology RealInnerProductSpace
abbrev Tangent (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {M : Type*} [MetricSpace M] {n : ℕ}

structure ComparisonAt (p : M) (n : ℕ) where
  vec : M → Tangent n
  radial : ∀ x, ‖vec x‖ = dist x p
  hinge : ∀ x y, dist x y ≤ ‖vec x - vec y‖
  localBall : ∀ v : Tangent n, ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∃ u : M, ‖vec u - t • v‖ ≤ t*δ ∧ ‖vec u‖ ≤ t * ‖v‖

def HingeComparison (n : ℕ) (M : Type*) [MetricSpace M] : Prop :=
  ∀ p : M, Nonempty (ComparisonAt p n)

variable {p : M} (c : ComparisonAt p n)
namespace ComparisonAt

theorem squared (x y : M) :
    dist x y ^ 2 ≤ dist x p ^ 2 - 2 * ⟪c.vec x, c.vec y⟫ + dist y p ^ 2 := by
  have h := pow_le_pow_left₀ dist_nonneg (c.hinge x y) 2
  rwa [norm_sub_sq_real, c.radial, c.radial] at h

theorem commonHinge (x y : M) :
    2 * ⟪c.vec x, c.vec y⟫ ≤ dist x p ^ 2 + dist y p ^ 2 - dist x y ^ 2 := by
  linarith [c.squared x y]

/-- Testing against approximate small multiples of the sum forces it to vanish. -/
theorem mean_zero {ι : Type*} (A : Finset ι) (X : ι → M)
    (best : ∀ z, ∑ i ∈ A, dist (X i) p ^ 2 ≤ ∑ i ∈ A, dist (X i) z ^ 2) :
    ∑ i ∈ A, c.vec (X i) = 0 := by
  let v := ∑ i ∈ A, c.vec (X i)
  change v = 0
  by_contra hv
  have hv' := norm_pos_iff.mpr hv
  have hs : (0:ℝ) < 1 / ((A.card : ℝ) + 1) := by positivity
  obtain ⟨t,⟨ht, ht'⟩, z,hz,hn⟩ :=
    ((eventually_mem_nhdsWithin.and ((eventually_lt_nhds hs).filter_mono
      nhdsWithin_le_nhds)).and (c.localBall v (‖v‖ / 4) (by positivity))).exists
  have ht₀ : 0 < t := ht
  have hsize := (lt_div_iff₀ (by positivity : 0 < (A.card : ℝ) + 1)).mp ht'
  have h := (best z).trans (sum_le_sum (s := A) (fun i _ => c.squared (X i) z))
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, ← c.radial z,
    sum_const, nsmul_eq_mul] at h
  change _ ≤ _ - 2 * ⟪v, c.vec z⟫ + _ at h
  have hclose := (real_inner_le_norm v (t • v - c.vec z))
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_sub_rev] at hclose
  have hi := hclose.trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))
  have hnorm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    (Nat.cast_nonneg (α := ℝ) A.card)
  have hcard : t * (A.card : ℝ) < 1 := by linarith only [hsize,ht₀]
  have hstrict := mul_lt_mul_of_pos_right hcard (show 0 < t * ‖v‖ ^ 2 by positivity)
  linarith only [h,hi,hnorm,hstrict,mul_pos ht₀ (sq_pos_of_pos hv')]

include c in
/-- Equation (11), with the uniform denominator cleared. -/
theorem frechet {ι : Type*} (A : Finset ι) (X : ι → M)
    (best : ∀ z, ∑ i ∈ A, dist (X i) p ^ 2 ≤ ∑ i ∈ A, dist (X i) z ^ 2)
    (y : M) :
    ∑ i ∈ A, dist (X i) y ^ 2 ≤ (∑ i ∈ A, dist (X i) p ^ 2) +
      (A.card : ℝ) * dist y p ^ 2 := by
  have h := sum_le_sum (s := A) (fun i _ => c.squared (X i) y)
  rwa [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, c.mean_zero A X best,
    inner_zero_left, mul_zero, sub_zero, sum_const, nsmul_eq_mul] at h

end ComparisonAt

theorem exists_best {ι : Type*} [CompactSpace M] [Nonempty M]
    (A : Finset ι) (X : ι → M) :
    ∃ p : M, ∀ z, ∑ i ∈ A, dist (X i) p ^ 2 ≤ ∑ i ∈ A, dist (X i) z ^ 2 := by
  let f := fun p : M => ∑ i ∈ A, dist (X i) p ^ 2
  have hc : Continuous f := continuous_finset_sum _ fun i _ =>
    (continuous_const.dist continuous_id).pow _
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  exact ⟨z, fun p => hz (Set.mem_univ p)⟩

end Betti
