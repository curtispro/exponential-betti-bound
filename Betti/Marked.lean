import Betti.Critical
import Betti.Threshold
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The marked stopping cost

Section 8, using the fixed quotient size of `Betti.Threshold`. The label set
is arbitrary and uniform. The only tree property used here is that a label
belongs to at most one cell at any given depth.
-/

noncomputable section
namespace Betti
namespace Marked

open Finset Real
open scoped Classical

/-- Tangent estimate at the probability `1 / A`. -/
theorem negMulLog_tangent {t A : ℝ} (ht : 0 ≤ t) (hA : 0 < A) :
    negMulLog t ≤ t * log A + 1 / A - t := by
  rcases ht.eq_or_lt with he|ht
  · subst t
    simpa using (show (0 : ℝ) ≤ 1 / A by positivity)
  have h := Real.log_le_sub_one_of_pos (show 0 < (t*A)⁻¹ by positivity)
  rw [Real.log_inv, Real.log_mul ht.ne' hA.ne'] at h
  have aux : t * (t*A)⁻¹ = 1 / A := by field_simp
  rw [Real.negMulLog_def]
  nlinarith only [mul_le_mul_of_nonneg_left h ht.le, aux]

/-- Use the tangents at `1 / A` for `t` and at `1` for `1 - t`. -/
theorem entropy_tangent {t A : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hA : 0 < A) :
    binEntropy t ≤ t * log A + 1 / A := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h := negMulLog_tangent (sub_nonneg.mpr ht') (show (0:ℝ) < 1 by norm_num)
  rw [Real.log_one, div_one] at h
  linarith only [h, negMulLog_tangent ht hA]

variable {κ ι : Type*}

theorem entropy_budget (T : Finset κ) (w q : κ → ℝ) {A : ℝ}
    (hA : 1 ≤ A) (hw : ∀ t ∈ T, 0 ≤ w t)
    (hq : ∀ t ∈ T, q t ∈ Set.Icc (0:ℝ) 1)
    (hstop : ∑ t ∈ T, w t * q t ≤ 1)
    (hmass : ∑ t ∈ T, w t ≤ A) :
    ∑ t ∈ T, w t * binEntropy (q t) ≤ log A + 1 := by
  have hA' := zero_lt_one.trans_le hA
  calc
    _ ≤ ∑ t ∈ T, w t * (q t * log A + 1/A) :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
        (entropy_tangent (hq t ht).1 (hq t ht).2 hA') (hw t ht)
    _ = (∑ t ∈ T, w t * q t) * log A + (∑ t ∈ T, w t) / A := by
      simp_rw [mul_add, ← mul_assoc, mul_one_div, sum_add_distrib, ← sum_mul, ← sum_div]
    _ ≤ 1 * log A + 1 := add_le_add
      (mul_le_mul_of_nonneg_right hstop (Real.log_nonneg hA)) ((div_le_one hA').mpr hmass)
    _ = _ := by rw [one_mul]

def freq (C : Finset ι) (E : ι → Prop) : ℝ := (C.filter E).card / (C.card : ℝ)

theorem freq_mem (C : Finset ι) (E : ι → Prop) : freq C E ∈ Set.Icc (0 : ℝ) 1 := by
  unfold freq
  by_cases h : C.card = 0
  · simp [h]
  have hc : (0:ℝ) < C.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  exact ⟨by positivity, (div_le_one hc).mpr (Nat.cast_le.mpr (card_filter_le C E))⟩

variable [Fintype ι]

def mass (C : Finset ι) : ℝ := C.card / (Fintype.card ι : ℝ)

theorem mass_mul_freq (C : Finset ι) (E : ι → Prop) : mass C * freq C E = mass (C.filter E) := by
  unfold mass freq
  by_cases h : C = ∅
  · simp [h]
  have hc : (0:ℝ) < C.card := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
  rw [div_mul_div_comm, mul_comm _ ((C.filter E).card : ℝ), mul_div_mul_right _ _ hc.ne']

theorem incidence (T : Finset κ) (C : κ → Finset ι) (E : κ → ι → Prop) :
    (∑ t ∈ T, ((C t).filter (E t)).card) =
      ∑ a : ι, (T.filter (fun t => a ∈ C t ∧ E t a)).card := by
  simp only [card_filter]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun t _ => ?_
  conv_lhs => rw [← sum_filter]
  conv_rhs => rw [← sum_filter]
  congr 1
  ext a
  simp

variable [Nonempty ι]

theorem counting_budget (T : Finset κ) (C : κ → Finset ι) (E : κ → ι → Prop) {A : ℝ}
    (h : ∀ a : ι, ((T.filter (fun t => a ∈ C t ∧ E t a)).card : ℝ) ≤ A) :
    ∑ t ∈ T, mass (C t) * freq (C t) (E t) ≤ A := by
  simp_rw [mass_mul_freq, mass, ← sum_div, ← Nat.cast_sum, incidence T C E, Nat.cast_sum]
  have hp : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hp, mul_comm]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (sum_le_sum (s := univ) (g := fun _ => A) (fun a _ => h a))

/-- No two distinct nodes of the same depth contain the same label. -/
def UniqueLevel (T : Finset κ) (C : κ → Finset ι) (h : κ → ℕ) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T, ∀ a ∈ C t, a ∈ C u → h t = h u → t = u

theorem stop_budget (T : Finset κ) (C : κ → Finset ι) (h : κ → ℕ)
    (unique : UniqueLevel T C h) (stop : ι → ℕ) :
    ∑ t ∈ T, mass (C t) * freq (C t) (fun a => stop a = h t + 1) ≤ 1 := by
  apply counting_budget T C (fun t a => stop a = h t + 1)
  intro a
  norm_cast
  apply card_le_one.mpr
  intro t ht u hu
  simp only [mem_filter] at ht hu
  obtain ⟨ht,hat,hst⟩ := ht
  obtain ⟨hu,hau,hsu⟩ := hu
  exact unique t ht u hu a hat hau (by omega)

variable {n : ℕ} {M : Type*} [MetricSpace M] {D R : ℝ}

theorem hit_budget (comp : HingeComparison n M) (hD : 0 < D) (hR : 1 ≤ R)
    (T : Finset κ) (C : κ → Finset ι) (h : κ → ℕ) (unique : UniqueLevel T C h)
    (X : ι → M) :
    ∑ t ∈ T, mass (C t) * freq (C t) (fun a => h t ∈ criticalWindows (X a) D R) ≤
      10*n*(3+2*Real.logb 2 R) := by
  apply counting_budget T C (fun t a => h t ∈ criticalWindows (X a) D R)
  intro a
  obtain ⟨c⟩ := comp (X a)
  obtain ⟨hf,hb⟩ := critical_window_count c hD hR
  rw [Set.ncard_eq_toFinset_card _ hf] at hb
  refine le_trans (Nat.cast_le.mpr ?_) hb
  apply card_le_card_of_injOn h
  · intro t ht
    exact hf.mem_toFinset.mpr (mem_filter.mp ht).2.2
  · intro t ht u hu hh
    obtain ⟨ht,hat,_⟩ := mem_filter.mp ht
    obtain ⟨hu,hau,_⟩ := mem_filter.mp hu
    exact unique t ht u hu a hat hau hh

/-- The expected number of marks, multiplied by the marking threshold. -/
theorem mark_budget (comp : HingeComparison n M) (hD : 0 < D) (hR : 1 ≤ R)
    (T : Finset κ) (C : κ → Finset ι) (h : κ → ℕ) (unique : UniqueLevel T C h)
    (X : ι → M) {ρ : ℝ}
    (hmark : ∀ t ∈ T, ρ ≤ freq (C t) (fun a => h t ∈ criticalWindows (X a) D R)) :
    (∑ t ∈ T, mass (C t)) * ρ ≤ 10*n*(3+2*Real.logb 2 R) := by
  rw [sum_mul]
  refine le_trans ?_ (hit_budget comp hD hR T C h unique X)
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hmark t ht) (by unfold mass; positivity)

/-- The radius multiplier from the explicit constants in the companion note. -/
def radius (n : ℕ) : ℝ := ((n : ℝ) + testRank n)^20

theorem radius_ge_one (n : ℕ) : 1 ≤ radius n := by
  have hb : (2 : ℝ) ≤ testRank n := by exact_mod_cast testRank_ge_two n
  exact one_le_pow₀ (show (1 : ℝ) ≤ n + (testRank n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem radius_log_bound (hn : 1 ≤ n) :
    Real.logb 2 (radius n) ≤ 40 * (10^14+2) * (n : ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (2:ℝ) ≤ testRank n := by exact_mod_cast testRank_ge_two n
  have hb' : (0:ℝ) < testRank n := by linarith
  have hl := (H_bounds n).2
  unfold H at hl
  have hsum : log ((n:ℝ) + testRank n) ≤ (10^14+2) * (n:ℝ) := by
    have hle : (n:ℝ) + testRank n ≤ (1 + n) * (testRank n : ℝ) := by
      nlinarith
    refine (Real.log_le_log (by positivity) hle).trans ?_
    rw [Real.log_mul (by positivity) hb'.ne']
    linarith [Real.log_le_sub_one_of_pos (show 0 < (1:ℝ) + n by positivity)]
  rw [radius, Real.logb, Real.log_pow, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith only [hsum, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)]

def budget (n : ℕ) : ℝ := 2^90 * (n:ℝ)^2

theorem budget_ge_one (hn : 1 ≤ n) : 1 ≤ budget n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn')

theorem budget_log_bound (hn : 1 ≤ n) : log (budget n) + 1 ≤ 100 * (n:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  rw [budget, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hp, hn']

theorem budget_dominates (hn : 1 ≤ n) :
    10*(n:ℝ)*(3+2*Real.logb 2 (radius n)) ≤ budget n * (1 / 2^24) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold budget
  nlinarith only [mul_le_mul_of_nonneg_left (radius_log_bound hn) (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg n), sq_nonneg (n : ℝ)]

/-- Total binary entropy paid at the marked nodes, with the fixed test
rank and explicit radius `(n + testRank n)^20`. -/
theorem marked_entropy (hn : 1 ≤ n) (comp : HingeComparison n M) (hD : 0 < D)
    (T : Finset κ) (C : κ → Finset ι) (h : κ → ℕ) (unique : UniqueLevel T C h)
    (X : ι → M) (stop : ι → ℕ)
    (hmark : ∀ t ∈ T, 1 / 2^24 ≤
      freq (C t) (fun a => h t ∈ criticalWindows (X a) D (radius n))) :
    ∑ t ∈ T, mass (C t) * binEntropy (freq (C t) (fun a => stop a = h t + 1)) ≤
      100 * (n:ℝ) := by
  have hm := mark_budget comp hD (radius_ge_one n) T C h unique X hmark
  have hm' := le_of_mul_le_mul_right (hm.trans (budget_dominates hn))
    (by positivity : (0:ℝ) < 1 / 2^24)
  exact (entropy_budget T (fun t => mass (C t))
    (fun t => freq (C t) (fun a => stop a = h t + 1)) (budget_ge_one hn)
    (fun _ _ => by unfold mass; positivity) (fun _ _ => freq_mem _ _)
    (stop_budget T C h unique stop) hm').trans (budget_log_bound hn)

end Marked
end Betti
