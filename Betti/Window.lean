import Betti.Chain
import Betti.Optimize

/-! # Support of a contracted node -/
noncomputable section
namespace Betti
open Finset Real Mixed Marked
universe u
variable {n : ℕ} {M K : Type u} [MetricSpace M] [Field K]

/-- The support consequence of the critical point isotopy lemma. -/
def AnnulusRestriction (proj : H₂ K M →ₗ[K] Space n K) : Prop :=
  ∀ p : M, ∀ r s : ℝ, 0 < r → r ≤ s →
    (∀ x, IsDistanceCritical p x → r ≤ dist x p → dist x p ≤ s → False) →
    W proj p s ≤ Wplus proj p r

namespace Tree
variable (T : Tree n M)

theorem single_budget (a : Label n) (f : Label n → ℝ) (hf : ∀ b, 0 ≤ f b) :
    f a ≤ testRank n * avg uniform f := by
  have h := single_le_sum (s := univ) (f := fun b => uniform b * f b)
    (fun b _ => mul_nonneg (uniform_nn b) (hf b)) (mem_univ a)
  change uniform a * f a ≤ avg uniform f at h
  rw [uniform,Fintype.card_fin,one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr (label_pos n))] at h
  exact h

theorem distance_window (ch : T.Changes) (a : Label n) (h : ℕ) (hh : h < T.N) :
    dist (T.X a) (T.z h a) ≤ 2 * (testRank n : ℝ) * T.s h := by
  have hc := single_budget a (fun b => T.dev h b ^ 2) (fun _ => sq_nonneg _)
  have hd : T.d h ≤ T.spread := single_le_sum (s := range T.N)
    (fun j _ => T.d_nn j) (mem_range.mpr hh)
  have hb := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (label_pos n) : (0:ℝ) < testRank n)
  have hbound : T.d h ≤ 4 * (testRank n : ℝ) := by
    have ht := (T.budgets ch).1
    unfold H at ht
    linarith only [ht,hb,hd,Nat.cast_nonneg (α := ℝ) (testRank n)]
  have hs : T.dev h a^2 ≤ (2 * (testRank n:ℝ))^2 := by
    change T.dev h a^2 ≤ testRank n * T.d h at hc
    linarith only [hc,mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (testRank n))]
  apply (div_le_iff₀ (T.s_pos h)).mp
  exact le_of_sq_le_sq hs (by positivity)

theorem radius_window (ch : T.Changes) (a : Label n) {h : ℕ} (hh : h ≤ T.stop a) :
    T.r a ≤ 16 * ((n:ℝ) + testRank n) * T.s h := by
  have hd : T.s (T.stop a) ≤ T.s h := by
    unfold s
    have := T.Dpos
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hh)
  have hc := single_budget a (fun b => L * T.R b ^ 2)
    (fun _ => mul_nonneg (by unfold L; norm_num) (sq_nonneg _))
  rw [← T.terminal_eq] at hc
  have hb := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (label_pos n) : (0:ℝ) < testRank n)
  have ht := (T.budgets ch).2
  unfold H at ht
  have ht' : T.terminal ≤ 256 * ((n:ℝ) + testRank n) := by
    have h2 : (2:ℝ) ≤ testRank n := by exact_mod_cast testRank_ge_two n
    linarith only [h2,hb,ht,Nat.cast_nonneg (α := ℝ) n]
  have hn : T.R a ^ 2 ≤ (16 * ((n:ℝ) + testRank n))^2 := by
    have hu := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (testRank n))
    unfold L at hc
    linarith only [hc,hu,sq_nonneg (T.R a),sq_nonneg (n:ℝ),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (testRank n))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 16*(n+testRank n:ℝ)))
  exact (div_le_iff₀ (T.s_pos _)).mp (le_of_sq_le_sq hn (by positivity))

def smallRadius (h : ℕ) : ℝ := T.s h / radius n

theorem smallRadius_pos (h : ℕ) : 0 < T.smallRadius h :=
  div_pos (T.s_pos _) (zero_lt_one.trans_le (radius_ge_one n))

theorem smallRadius_le (hn : 1 ≤ n) (h : ℕ) : T.smallRadius h ≤ T.D := by
  have hbig : (2:ℝ)^60 ≤ radius n := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16)
      (show (16:ℝ) ≤ n + (testRank n:ℝ) by linarith [rank_ge_sixteen hn, Nat.cast_nonneg (α:=ℝ) n]) 20)
    norm_num
  rw [smallRadius,div_le_iff₀ (zero_lt_one.trans_le (radius_ge_one n))]
  have := T.Dpos
  refine (div_le_self (by positivity : 0 ≤ (2:ℝ)^60 * T.D)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := h))).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hbig T.Dpos.le

theorem window_margin (hn : 1 ≤ n) (ch : T.Changes) {h : ℕ} (hh : h < T.N)
    {a b d : Label n} (hb : b ∈ T.Z h a) (hd : d ∈ T.Z h a) (hs : h ≤ T.stop d) :
    T.r d + dist (T.X d) (T.X b) < radius n * T.s h := by
  have h₁ := T.distance_window ch b h hh
  have h₂ := T.distance_window ch d h hh
  rw [← T.onCell _ _ _ hb] at h₁
  rw [← T.onCell _ _ _ hd] at h₂
  have h₃ : 20 * ((n:ℝ)+testRank n) < radius n := by
    have hm : (16:ℝ) ≤ n + (testRank n:ℝ) := by
      linarith [rank_ge_sixteen hn, Nat.cast_nonneg (α:=ℝ) n]
    have hq : 20 < ((n:ℝ)+testRank n)^19 :=
      lt_of_lt_of_le (by norm_num : (20:ℝ) < 16^19) (pow_le_pow_left₀ (by norm_num) hm 19)
    rw [radius,show 20 = 19+1 by rfl,pow_succ]
    exact mul_lt_mul_of_pos_right hq (by linarith)
  have tri := dist_triangle_right (T.X d) (T.X b) (T.z h a)
  linarith only [h₁,h₂,T.radius_window ch d hs,tri,mul_lt_mul_of_pos_right h₃ (T.s_pos h),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (T.s_pos h).le]

theorem support_chain (hn : 1 ≤ n) (ch : T.Changes) {proj : H₂ K M →ₗ[K] Space n K}
    (ha : AnnulusRestriction proj) {h : ℕ} (hh : h < T.N)
    {a b d : Label n} (hb : b ∈ T.Z h a) (hg : T.hit h b = 0)
    (hd : d ∈ T.Z h a) (hs : h ≤ T.stop d) :
    Wplus proj (T.X d) (T.r d) ≤ Wplus proj (T.X b) (T.smallRadius h) := by
  refine le_trans (Wplus_le_W proj (T.window_margin hn ch hh hb hd hs))
    (ha (T.X b) _ _ (T.smallRadius_pos _) ?_ ?_)
  · exact (div_le_self (T.s_pos h).le (radius_ge_one n)).trans
      (le_mul_of_one_le_left (T.s_pos h).le (radius_ge_one n))
  · intro x hx lo hi
    have hmem : h ∈ criticalWindows (T.X b) (2^60*T.D) (radius n) := ⟨x,hx,lo,hi⟩
    simp [hit,hmem] at hg

end Tree
end Betti
