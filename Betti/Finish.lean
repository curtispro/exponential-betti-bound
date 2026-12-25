import Betti.Branch
import Betti.MixedGeometry

/-! The common source of randomness can be finite. In the Gaussian argument
one should condition the Gaussian on the finite tuple of winning labels,
including the base label. Only a second moment bound is required here.
The existence of this coupling with the node tests is a separate problem. -/
noncomputable section
namespace Betti
open Finset Real Mixed
open scoped RealInnerProductSpace

theorem young_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g v : E) :
    600000000 * ⟪g,v⟫ ≤ 90000000000000000 * ‖g‖ ^ 2 + ‖v‖ ^ 2 := by
  have h := sq_nonneg ‖(300000000 : ℝ) • g - v‖
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 300000000)] at h
  linarith only [h]

theorem incompatible {n : ℕ} {D S B G E : ℝ}
    (hn : 1 ≤ (n:ℝ))
    (hd : D ≤ 1 + 4/3 * H n) (hs : S ≤ 4 + 128 * n + 3 * H n)
    (hs0 : 0 ≤ S)
    (hl : H n - 40 * n - (D + S) / 50 ≤ E)
    (hb : B ≤ 101 * n + D / 32)
    (hu : E ≤ 88000 * G + B + 256 * n + 3 * (L⁻¹ * S))
    (hg : 600000000 * G ≤ 90000000000000000 * n + (308 * D + 50 * S)) : False := by
  have hL : L⁻¹ ≤ (1/100:ℝ) := by unfold L; norm_num
  obtain ⟨lo, hi⟩ := H_bounds n
  linarith only [lo, hi, hn, hd, hs, hl, hb, hu, hg, mul_le_mul_of_nonneg_right hL hs0]

namespace Tree
variable {M : Type*} [MetricSpace M] {n : ℕ} (T : Tree n M)

structure Coding (C : ∀ x : M, ComparisonAt x n) (Ω : Type) [Fintype Ω] where
  c : Coupling Ω (Label n)
  cells : c.cells = T.toCells
  g : Ω → Tangent n
  moment : avg c.μ (fun ω => ‖g ω‖ ^ 2) ≤ (n:ℝ)
  G : ℕ → Label n → ℝ
  tests : ∀ j < T.N, ∀ a, NodeTest n (T.nodeGain j a)
    (T.stopFreq j a) (T.stopRad j a) (G j a)
  correlation : ∀ j < T.N, avg uniform (G j) ≤
    avg c.μ (fun ω => ⟪g ω, T.vec C c j ω⟫)

variable {C : ∀ x : M, ComparisonAt x n} {Ω : Type} [Fintype Ω]

theorem common_bound (A : T.Coding C Ω) (hv : T.Variation) :
    600000000 * (∑ j ∈ range T.N, avg uniform (A.G j)) ≤
      90000000000000000 * n + (308 * T.spread + 50 * T.terminal) := by
  have h₁ := sum_le_sum (s := range T.N)
    (fun i hi => A.correlation i (mem_range.mp hi))
  rw [← avg_sum A.c.μ (range T.N) (fun i ω => ⟪A.g ω, T.vec C A.c i ω⟫)] at h₁
  simp_rw [← inner_sum] at h₁
  have h₂ := avg_le A.c.μ A.c.nn (fun ω =>
    young_vector (A.g ω) (∑ i ∈ range T.N, T.vec C A.c i ω))
  rw [avg_mul, avg_add, avg_mul] at h₂
  linarith only [h₁, h₂, A.moment, (T.mixedData C A.c A.cells hv).bound]

/-- Nothing about homology is required in this implication. It rules out
any labeled metric tree satisfying these specific local tests and coupling. -/
theorem noTree (hn : 1 ≤ n) (ch : T.Changes) (hv : T.Variation)
    (hstop : T.bitSum ≤ 101 * n + T.spread / 32) (A : T.Coding C Ω) : False := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnn : 0 ≤ T.terminal := sum_nonneg fun j _ => T.t_nn j
  exact incompatible hn' (T.budgets ch).1 (T.budgets ch).2 hnn
    (T.leaf_lower hn' ch) hstop (T.branching hn' A.G A.tests) (T.common_bound A hv)
end Tree
end Betti
