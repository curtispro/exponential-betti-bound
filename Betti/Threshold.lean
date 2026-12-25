import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Reduction to testing a single finite quotient. The size of the quotient
is fixed by the dimension of the manifold. This avoids assuming a finiteness
theorem for homology or using finrank's default value in infinite dimension. -/
noncomputable section
namespace Betti
open Real

def base : ℝ := exp (10 ^ 14)
def cut (n : ℕ) : ℕ := ⌊base ^ n⌋₊
def testRank (n : ℕ) : ℕ := cut n + 1
def H (n : ℕ) : ℝ := log (testRank n)
def L : ℝ := 2 ^ 120

theorem one_lt_base : 1 < base := Real.one_lt_exp_iff.mpr (by norm_num)

theorem cut_le (n : ℕ) : (cut n : ℝ) ≤ base ^ n :=
  Nat.floor_le (pow_nonneg (le_trans zero_le_one one_lt_base.le) _)

theorem threshold_lt (n : ℕ) : base ^ n < (testRank n : ℝ) := by
  simpa [testRank, cut] using Nat.lt_floor_add_one (base ^ n)

theorem testRank_ge_two (n : ℕ) : 2 ≤ testRank n := by
  have h : 1 < (testRank n : ℝ) :=
    lt_of_le_of_lt (one_le_pow₀ one_lt_base.le) (threshold_lt n)
  have : 1 < testRank n := by exact_mod_cast h
  exact this

theorem H_bounds (n : ℕ) : (10:ℝ)^14 * n < H n ∧ H n ≤ 10^14 * (n:ℝ) + 1 := by
  have p : 0 < base ^ n := pow_pos (lt_trans zero_lt_one one_lt_base) _
  have z : 0 < (testRank n : ℝ) := p.trans (threshold_lt _)
  have e : log (base ^ n) = 10^14 * (n:ℝ) := by
    rw [Real.log_pow, base, log_exp, mul_comm]
  constructor
  · rw [← e]
    exact log_lt_log p (threshold_lt _)
  · have h : (testRank n : ℝ) ≤ base ^ n * 2 := by
      unfold testRank
      push_cast
      have g : 1 ≤ base ^ n := one_le_pow₀ one_lt_base.le
      linarith [cut_le n]
    refine (log_le_log z h).trans ?_
    rw [log_mul p.ne' (by norm_num), e]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem L_log : log (3 * L) ≤ 122 := by
  rw [L, log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem basis_projection {ι : Type*} {b : ℕ} (B : Module.Basis ι K V)
    (e : Fin b ↪ ι) :
    ∃ f : V →ₗ[K] (Fin b → K), Function.Surjective f := by
  classical
  refine ⟨LinearMap.pi (fun i => B.coord (e i)), ?_⟩
  intro y
  refine ⟨∑ i, y i • B (e i), ?_⟩
  ext j
  change B.coord (e j) _ = _
  rw [map_sum]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

/-- A vector space is finite of dimension ≤ d whenever it admits no surjection
onto the space of d+1 coordinates. Applies also to infinite dimensional inputs. -/
theorem bound_of_no_quotient {d : ℕ}
    (h : ∀ f : V →ₗ[K] (Fin (d+1) → K), Function.Surjective f → False) :
    FiniteDimensional K V ∧ Module.finrank K V ≤ d := by
  classical
  let ι := Module.Free.ChooseBasisIndex K V
  let B : Module.Basis ι K V := Module.Free.chooseBasis K V
  have noEmb : ∀ e : Fin (d+1) ↪ ι, False := by
    intro e
    obtain ⟨f,hf⟩ := basis_projection B e
    exact h f hf
  cases finite_or_infinite ι with
  | inl hf =>
    letI := Fintype.ofFinite ι
    refine ⟨FiniteDimensional.of_fintype_basis B, ?_⟩
    rw [Module.finrank_eq_card_basis B]
    by_contra! g
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (d+1)) ≤ Fintype.card ι by simpa using Nat.succ_le_of_lt g)
    exact noEmb e
  | inr hi => exact (noEmb (Fin.valEmbedding.trans (Infinite.natEmbedding ι))).elim

theorem exponential_of_no_test {n : ℕ}
    (h : ∀ f : V →ₗ[K] (Fin (testRank n) → K), Function.Surjective f → False) :
    FiniteDimensional K V ∧ (Module.finrank K V : ℝ) ≤ base ^ n := by
  obtain ⟨hf, hb⟩ := bound_of_no_quotient (d := cut n) h
  exact ⟨hf, le_trans (Nat.cast_le.mpr hb) (cut_le n)⟩

end
end Betti
