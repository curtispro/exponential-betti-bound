import Mathlib.Data.Int.Interval
import Betti.Hinge
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Choose
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Counting critical dyadic scales

A coordinate proof of the Gram bound in section 7. Summing the full geometric
progression directly, without passing to residue classes, gives a bound of
`10 * n`. Only the two hinge inequalities use the critical point geometry.
-/

open Finset
open scoped RealInnerProductSpace

noncomputable section
namespace Betti

variable {n : ℕ} {ι : Type*}

private lemma dot_real (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = ∑ a, x a * y a := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, mul_comm]

private lemma sum_four_swap {κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → ι → κ → κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ a ∈ t, ∑ b ∈ t, f i j a b) =
    ∑ a ∈ t, ∑ b ∈ t, ∑ i ∈ s, ∑ j ∈ s, f i j a b := by
  calc
    _ = ∑ i ∈ s, ∑ a ∈ t, ∑ j ∈ s, ∑ b ∈ t, f i j a b := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a ∈ t, ∑ i ∈ s, ∑ j ∈ s, ∑ b ∈ t, f i j a b := sum_comm
    _ = ∑ a ∈ t, ∑ i ∈ s, ∑ b ∈ t, ∑ j ∈ s, f i j a b := by
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- The squared Frobenius norm of the Gram matrix equals that of the
coordinate covariance matrix, with no normalization. -/
theorem gram_covariance_eq (S : Finset ι) (v : ι → EuclideanSpace ℝ (Fin n)) :
    (∑ i ∈ S, ∑ j ∈ S, ⟪v i, v j⟫ ^ 2) =
    ∑ a, ∑ b, (∑ i ∈ S, v i a * v i b) ^ 2 := by
  simp_rw [dot_real, sq, sum_mul_sum]
  rw [sum_four_swap S univ (fun i j a b => v i a * v j a * (v i b * v j b))]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Finite-dimensional Welch bound for a family of unit vectors. -/
theorem gram_trace_bound (S : Finset ι) (v : ι → EuclideanSpace ℝ (Fin n))
    (hu : ∀ i ∈ S, ‖v i‖ = 1) :
    (S.card : ℝ)^2 ≤ n * ∑ i ∈ S, ∑ j ∈ S, ⟪v i, v j⟫ ^ 2 := by
  let c (a b : Fin n) := ∑ i ∈ S, v i a * v i b
  have tr : (∑ a, c a a) = (S.card : ℝ) := by
    unfold c
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ S, (1 : ℝ) := by
        refine sum_congr rfl ?_
        intro i hi
        rw [← dot_real, real_inner_self_eq_norm_sq, hu i hi, one_pow]
      _ = _ := by simp
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1 : ℝ))
    (fun a => c a a)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, tr] at cs
  rw [gram_covariance_eq]
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact sum_le_sum fun a _ => single_le_sum (f := fun b => c a b ^ 2)
    (fun b _ => sq_nonneg _) (mem_univ a)

private def dyad (i j : ℤ) : ℝ :=
  if i < j then (1 / 2 : ℝ) ^ (j - i - 1).toNat else 0

private theorem dyad_sum (S : Finset ℤ) (i : ℤ) : ∑ j ∈ S, dyad i j ≤ 2 := by
  let F := S.filter (fun j => i < j)
  let d := fun j : ℤ => (j - i - 1).toNat
  have inj : Set.InjOn d ↑F := by
    intro j hj k hk h
    have hj' := (mem_filter.mp hj).2
    have hk' := (mem_filter.mp hk).2
    dsimp [d] at h
    omega
  calc
    _ = ∑ j ∈ F, (1/2 : ℝ) ^ d j := by simp [F, d, dyad, sum_filter]
    _ = ∑ m ∈ F.image d, (1/2 : ℝ) ^ m := (sum_image inj).symm
    _ ≤ ∑' m : ℕ, (1/2 : ℝ) ^ m :=
      summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)
    _ = 2 := tsum_geometric_two

private theorem dyad_total (S : Finset ℤ) :
    ∑ i ∈ S, ∑ j ∈ S, dyad i j ≤ S.card * (2 : ℝ) := by
  simpa only [nsmul_eq_mul] using
    S.sum_le_card_nsmul (fun i => ∑ j ∈ S, dyad i j) 2 (fun i _ => dyad_sum S i)

private theorem gram_sum_nonneg (S : Finset ι) (v : ι → EuclideanSpace ℝ (Fin n)) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, ⟪v i, v j⟫ := by
  have h := sq_nonneg ‖∑ i ∈ S, v i‖
  rw [← real_inner_self_eq_norm_sq, sum_inner] at h
  simpa only [inner_sum] using h

private theorem gram_entry_bound {s z : ℝ} (hs : |s| ≤ 1)
    (hz : 0 ≤ z) (hu : s ≤ z) : s ^ 2 + s ≤ 2 * z := by
  obtain ⟨hl, hr⟩ := abs_le.mp hs
  rcases le_total s 0 with neg|pos
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + s by linarith) neg]
  · nlinarith [mul_le_mul_of_nonneg_left hr pos]

/-- A direct upper bound on the squared entries of a dyadically separated
family. The sum of all inner products is the squared norm of the vector sum,
so negative entries can be absorbed by estimating `s² + s` entrywise. -/
theorem gram_decay_bound (S : Finset ℤ) (v : ℤ → EuclideanSpace ℝ (Fin n))
    (hu : ∀ i ∈ S, ‖v i‖ = 1)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i < j →
      ⟪v i, v j⟫ ≤ (1/2 : ℝ) ^ (j - i - 1).toNat) :
    (∑ i ∈ S, ∑ j ∈ S, ⟪v i, v j⟫ ^ 2) ≤ 10 * (S.card : ℝ) := by
  have entry (i : ℤ) (hi : i ∈ S) (j : ℤ) (hj : j ∈ S) :
      ⟪v i, v j⟫ ^ 2 + ⟪v i, v j⟫ ≤
        (if i = j then (2 : ℝ) else 0) + 2 * dyad i j + 2 * dyad j i := by
    have hab := abs_real_inner_le_norm (v i) (v j)
    rw [hu i hi, hu j hj, one_mul] at hab
    rcases lt_trichotomy i j with h|rfl|h
    · simp only [dyad, if_neg h.ne, if_pos h, if_neg (not_lt_of_ge h.le), mul_zero,
        add_zero, zero_add]
      exact gram_entry_bound hab (by positivity) (hp i hi j hj h)
    · simp [dyad, real_inner_self_eq_norm_sq, hu i hi]
      norm_num
    · rw [real_inner_comm] at hab ⊢
      simp only [dyad, if_neg h.ne', if_pos h, if_neg (not_lt_of_ge h.le), mul_zero,
        zero_add]
      exact gram_entry_bound hab (by positivity) (hp j hj i hi h)
  have hh := sum_le_sum (s := S) (fun i hi => sum_le_sum (s := S) (entry i hi))
  have diag : (∑ i ∈ S, ∑ j ∈ S, if i = j then (2 : ℝ) else 0) = S.card * (2 : ℝ) := by
    calc
      _ = ∑ _i ∈ S, (2 : ℝ) := by
        exact sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
  simp only [sum_add_distrib, ← mul_sum, diag] at hh
  have sym : (∑ i ∈ S, ∑ j ∈ S, dyad j i) = ∑ i ∈ S, ∑ j ∈ S, dyad i j := sum_comm
  rw [sym] at hh
  linarith only [hh, gram_sum_nonneg S v, dyad_total S]

/-- A family with one direction per occupied dyadic interval has size at most
ten times the dimension under the angular bound `2^(i+1-j)` for `i < j`. -/
theorem gram_decay_count (S : Finset ℤ) (v : ℤ → EuclideanSpace ℝ (Fin n))
    (hu : ∀ i ∈ S, ‖v i‖ = 1)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i < j →
      ⟪v i, v j⟫ ≤ (1/2 : ℝ) ^ (j - i - 1).toNat) :
    S.card ≤ 10 * n := by
  have h := (gram_trace_bound S v hu).trans
    (mul_le_mul_of_nonneg_left (gram_decay_bound S v hu hp) (Nat.cast_nonneg _))
  by_cases h0 : S.card = 0
  · simp [h0]
  have hk : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hb : (S.card : ℝ) ≤ 10 * n := by
    exact le_of_mul_le_mul_right (by nlinarith only [h]) hk
  exact_mod_cast hb

section Geometry
variable {M : Type*} [MetricSpace M] {p : M}

/-- The obtuse-angle test as a metric inequality. A classical critical
point satisfies this test by hinge comparison at the point. -/
def IsDistanceCritical (p x : M) : Prop :=
  0 < dist x p ∧ ∀ y, dist p y ^ 2 ≤ dist p x ^ 2 + dist x y ^ 2

/-- A direction to the pole making a nonobtuse angle with a direction to
each target suffices, with the hinge allowed to depend on the target. -/
theorem critical_of_nonobtuse {x : M} (h : 0 < dist x p)
    (ht : ∀ y, ∃ c : ComparisonAt x n, 0 ≤ ⟪c.vec p, c.vec y⟫) :
    IsDistanceCritical p x := by
  refine ⟨h, fun y => ?_⟩
  obtain ⟨c, hc⟩ := ht y
  have g := c.squared p y
  rw [dist_comm y x] at g
  linarith

/-- Occupied dyadic intervals, indexed by their left endpoint exponents. -/
def criticalScales (p : M) : Set ℤ :=
  {i | ∃ x, IsDistanceCritical p x ∧ (2 : ℝ)^i ≤ dist x p ∧ dist x p < (2 : ℝ)^(i+1)}

namespace ComparisonAt

def direction (c : ComparisonAt p n) (x : M) : Tangent n :=
  (dist x p)⁻¹ • c.vec x

theorem direction_norm (c : ComparisonAt p n) {x : M} (h : 0 < dist x p) :
    ‖c.direction x‖ = 1 := by
  rw [direction, norm_smul, c.radial, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']

theorem inner_direction_le (c : ComparisonAt p n) {x y : M}
    (hx : IsDistanceCritical p x) (hy : 0 < dist y p) :
    ⟪c.direction x, c.direction y⟫ ≤ dist x p / dist y p := by
  have h := hx.2 y
  rw [dist_comm p x, dist_comm p y] at h
  have hin : ⟪c.vec x, c.vec y⟫ ≤ dist x p ^ 2 := by linarith [c.squared x y]
  have hp := hx.1
  rw [direction, direction, real_inner_smul_left, real_inner_smul_right]
  field_simp
  nlinarith

end ComparisonAt

private lemma ratio_dyadic {i j : ℤ} (hij : i < j) :
    (2 : ℝ) ^ (i+1) / 2^j = (1/2 : ℝ) ^ (j-i-1).toNat := by
  rw [← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), one_div_pow, one_div,
    ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg]
  congr 1
  omega

theorem critical_dyadic_count (c : ComparisonAt p n) (S : Finset ℤ)
    (hS : ↑S ⊆ criticalScales p) : S.card ≤ 10 * n := by
  haveI : Nonempty M := ⟨p⟩
  have hx : ∀ i ∈ S, ∃ x, IsDistanceCritical p x ∧
      (2 : ℝ)^i ≤ dist x p ∧ dist x p < (2 : ℝ)^(i+1) :=
    fun _ hi => hS hi
  choose! x hcrit hlo hhi using hx
  refine gram_decay_count S (fun i => c.direction (x i))
    (fun i hi => c.direction_norm (hcrit i hi).1) ?_
  intro i hi j hj hij
  exact (c.inner_direction_le (hcrit i hi) (hcrit j hj).1).trans
    ((div_le_div₀ (by positivity) (hhi i hi).le (by positivity) (hlo j hj)).trans_eq
      (ratio_dyadic hij))

/-- A uniform estimate for finite subsets first proves finiteness, so
`Set.ncard` cannot mask an infinite set in the resulting inequality. -/
private theorem finite_count {s : Set ι} {k : ℕ}
    (h : ∀ S : Finset ι, ↑S ⊆ s → S.card ≤ k) :
    s.Finite ∧ s.ncard ≤ k := by
  rcases s.finite_or_infinite with hf|hi
  · refine ⟨hf, ?_⟩
    rw [Set.ncard_eq_toFinset_card s hf]
    exact h _ hf.coe_toFinset.subset
  · obtain ⟨t, ht, htk⟩ := hi.exists_subset_card_eq (k+1)
    have := h t ht
    omega

theorem critical_scales_bound (c : ComparisonAt p n) :
    (criticalScales p).Finite ∧ (criticalScales p).ncard ≤ 10 * n :=
  finite_count (critical_dyadic_count c)

/-- Here `D` denotes the initial scale, e.g. `√L * diameter`. -/
def criticalWindows (p : M) (D R : ℝ) : Set ℕ :=
  {h | ∃ x, IsDistanceCritical p x ∧
    (D / 2^h) / R ≤ dist x p ∧ dist x p ≤ R * (D / 2^h)}

private lemma scale_of_critical {x : M} (hx : IsDistanceCritical p x) :
    ⌊Real.logb 2 (dist x p)⌋ ∈ criticalScales p := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  refine ⟨x, hx, ?_, ?_⟩
  · rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le htwo hx.1]
    exact Int.floor_le _
  · rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow htwo hx.1]
    push_cast
    exact Int.lt_floor_add_one _

private theorem scales_in_window {D R d : ℝ} {h m : ℕ} (hD : 0 < D) (hR : 0 < R)
    (hm : Real.logb 2 R ≤ m) (lo : (D / 2^h) / R ≤ d) (hi : d ≤ R * (D / 2^h)) :
    ⌊Real.logb 2 d⌋ + (h : ℤ) - ⌊Real.logb 2 D⌋ ∈ Icc (-(m : ℤ)) (m : ℤ) := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have a := Real.logb_le_logb_of_le htwo (by positivity) lo
  have b := Real.logb_le_logb_of_le htwo (lt_of_lt_of_le (by positivity) lo) hi
  rw [Real.logb_div (by positivity) hR.ne', Real.logb_div hD.ne' (by positivity),
    Real.logb_pow, Real.logb_self_eq_one htwo] at a
  rw [Real.logb_mul hR.ne' (by positivity), Real.logb_div hD.ne' (by positivity),
    Real.logb_pow, Real.logb_self_eq_one htwo] at b
  have lower : Real.logb 2 D - (((h : ℤ) + m : ℤ) : ℝ) ≤ Real.logb 2 d := by
    push_cast
    linarith
  have upper : Real.logb 2 d ≤ Real.logb 2 D + (((m : ℤ) - h : ℤ) : ℝ) := by
    push_cast
    linarith
  have hl := Int.floor_mono lower
  have hu := Int.floor_mono upper
  rw [Int.floor_sub_intCast] at hl
  rw [Int.floor_add_intCast] at hu
  rw [mem_Icc]
  omega

/-- Encode a hit by its critical dyadic scale and an integer offset in
`[-m,m]`. The offset determines the level once the scale is known. -/
theorem critical_windows_nat (c : ComparisonAt p n) {D R : ℝ} {m : ℕ}
    (hD : 0 < D) (hR : 0 < R) (hm : Real.logb 2 R ≤ m) :
    (criticalWindows p D R).Finite ∧ (criticalWindows p D R).ncard ≤ 10*n*(2*m+1) := by
  haveI : Nonempty M := ⟨p⟩
  obtain ⟨hfin, hcard⟩ := critical_scales_bound c
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  apply finite_count
  intro S hS
  have hs : ∀ h ∈ S, ∃ x, IsDistanceCritical p x ∧
      (D / 2^h) / R ≤ dist x p ∧ dist x p ≤ R * (D / 2^h) := fun _ hh => hS hh
  choose! x hx hlo hhi using hs
  let j := fun h => ⌊Real.logb 2 (dist (x h) p)⌋
  let f := fun h : ℕ => (j h, j h + (h : ℤ) - ⌊Real.logb 2 D⌋)
  have hb : S.card ≤ (hfin.toFinset ×ˢ Icc (-(m : ℤ)) (m : ℤ)).card := by
    apply card_le_card_of_injOn f
    · intro h hh
      exact mem_product.mpr ⟨hfin.mem_toFinset.mpr (scale_of_critical (hx h hh)),
        scales_in_window hD hR hm (hlo h hh) (hhi h hh)⟩
    · intro a _ b _ hab
      have h1 : j a = j b := congrArg Prod.fst hab
      have h2 : j a + (a : ℤ) - ⌊Real.logb 2 D⌋ =
          j b + (b : ℤ) - ⌊Real.logb 2 D⌋ := congrArg Prod.snd hab
      omega
  rw [card_product, Int.card_Icc] at hb
  exact hb.trans (Nat.mul_le_mul hcard (by omega))

/-- The count of marked candidate levels for a fixed center. This form is
valid before one has any upper bound on the number of tree levels. -/
theorem critical_window_count (c : ComparisonAt p n) {D R : ℝ}
    (hD : 0 < D) (hR : 1 ≤ R) :
    (criticalWindows p D R).Finite ∧
      ((criticalWindows p D R).ncard : ℝ) ≤ 10 * n * (3 + 2 * Real.logb 2 R) := by
  have hlog := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hR
  have hm := Nat.ceil_lt_add_one hlog
  obtain ⟨hf,hb⟩ := critical_windows_nat c hD (zero_lt_one.trans_le hR)
    (Nat.le_ceil (Real.logb 2 R))
  refine ⟨hf, ?_⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr hb
  push_cast at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Geometry
end Betti
