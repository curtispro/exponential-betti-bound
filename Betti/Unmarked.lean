import Betti.Marked
import Betti.MixedLaw

/-!
# Removing a small bad set from a stopping comparison

For each ancestor level subtract the squared distance of the two old
centers before averaging the new cost. The elementary bounds below use
Young's inequality with a fixed parameter instead of square roots of
probabilities.
-/

noncomputable section
namespace Betti.Unmarked
open Finset Real Mixed

private lemma sq_gap {a c r u : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : a ≤ c + u*r)
    (ht' : c ≤ a + u*r) :
    a^2 - c^2 ≤ u * (c^2 + 2*r^2) ∧
    c^2 - a^2 ≤ u * (4096*c^2 + (1/4096)*r^2) ∧
    c^2 ≤ 2*(a^2 + r^2) := by
  constructor
  · have h1 := pow_le_pow_left₀ ha ht 2
    have h2 := mul_nonneg hu (sq_nonneg (c-r))
    have h3 := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu')) (sq_nonneg r)
    linarith only [h1,h2,h3]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left ht' hc
    have h2 := mul_nonneg hu (sq_nonneg (4096*c-r))
    linarith only [h1,h2,sq_nonneg (a-c)]
  · have h1 : c ≤ a+r := by nlinarith only [ht', mul_le_mul_of_nonneg_right hu' hr]
    nlinarith only [pow_le_pow_left₀ hc h1 2, sq_nonneg (a-r)]

private lemma small_perturbation {a c r u δ I : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ht : a ≤ c + u*r) (ht' : c ≤ a + u*r)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2^24) (hI : I = 0 ∨ I = 1) :
    (δ-I)*(a^2-c^2) ≤ u*((1/2^24 + 4096*I)*c^2 + (1/4000)*r^2) := by
  obtain ⟨hp,hn,_⟩ := sq_gap ha hc hr hu hu' ht ht'
  have h1 := mul_le_mul_of_nonneg_left hp hδ
  have h2 := mul_le_mul_of_nonneg_right hδ' (mul_nonneg hu
    (show 0 ≤ c^2 + 2*r^2 by positivity))
  rcases hI with rfl|rfl
  · linarith only [h1,h2,mul_nonneg hu (sq_nonneg r)]
  · linarith only [h1,h2,hn,mul_nonneg hu (sq_nonneg r)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Cells ι)
  (h : ℕ) (a : ι)

theorem remove_identity (I F : ι → ℝ) (c : ℝ) :
    avg (Z.T h a) (fun b => (1-I b)*(F b - avg (Z.T h a) F)) =
    avg (Z.T h a) (fun b => (avg (Z.T h a) I - I b)*(F b - c)) := by
  have aux (e d : ℝ) :
      avg (Z.T h a) (fun b => (e-I b)*(F b - d)) =
        e * avg (Z.T h a) F - avg (Z.T h a) (fun b => I b * F b) -
        (e*d - d * avg (Z.T h a) I) := by
    simp_rw [mul_sub, sub_mul, mul_comm (I _) d]
    rw [avg_sub, avg_sub, avg_sub, avg_mul, avg_mul (Z.T h a) d I, Z.T_const]
  rw [aux,aux]
  ring

theorem remove_estimate (I x y : ι → ℝ) {c u : ℝ}
    (hI : ∀ b, I b = 0 ∨ I b = 1)
    (hsmall : avg (Z.T h a) I ≤ 1/2^24)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hx : ∀ b ∈ Z.Z h a, 0 ≤ x b)
    (hy : ∀ b ∈ Z.Z h a, 0 ≤ y b)
    (ht : ∀ b ∈ Z.Z h a, x b ≤ c + u*y b)
    (ht' : ∀ b ∈ Z.Z h a, c ≤ x b + u*y b) :
    avg (Z.T h a) (fun b => (1-I b)*(x b ^ 2 - avg (Z.T h a) (fun d => x d ^ 2))) ≤
    u*((1/1024)*(avg (Z.T h a) (fun b => x b ^ 2) + avg (Z.T h a) (fun b => y b ^ 2))) := by
  have hn : 0 ≤ avg (Z.T h a) I := by
    rw [← Z.T_const h a 0]
    apply Z.T_le
    intro b _
    rcases hI b with he|he <;> simp [he]
  rw [remove_identity Z h a I (fun b => x b ^ 2) (c^2)]
  have hbound := Z.T_le h a fun b hb => small_perturbation (hx b hb) hc (hy b hb)
    hu hu' (ht b hb) (ht' b hb) hn hsmall (hI b)
  refine hbound.trans ?_
  rw [avg_mul]
  refine mul_le_mul_of_nonneg_left ?_ hu
  simp_rw [add_mul, mul_assoc, mul_comm (I _) (c^2)]
  rw [avg_add, avg_add, Z.T_const, avg_mul, avg_mul, avg_mul]
  have hgap := Z.T_le h a fun b hb =>
    (sq_gap (hx b hb) hc (hy b hb) hu hu' (ht b hb) (ht' b hb)).2.2
  rw [Z.T_const, avg_mul, avg_add] at hgap
  have hnn : 0 ≤ avg (Z.T h a) (fun b => y b ^ 2) :=
    sum_nonneg fun b _ => mul_nonneg (Z.T_nn h a b) (sq_nonneg _)
  have hnn' : 0 ≤ avg (Z.T h a) (fun b => x b ^ 2) :=
    sum_nonneg fun b _ => mul_nonneg (Z.T_nn h a b) (sq_nonneg _)
  linarith only [hgap,hnn,hnn',mul_le_mul_of_nonneg_right hsmall (sq_nonneg c)]

def charge (N h : ℕ) (d : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range N, K q 1 j h * (d j + d h)

theorem charge_nn (N h : ℕ) {d : ℕ → ℝ} (hnn : ∀ j, 0 ≤ d j) : 0 ≤ charge N h d :=
  sum_nonneg fun _ _ => mul_nonneg (K_nonneg q_nonneg _ _ _) (add_nonneg (hnn _) (hnn _))

theorem charge_sum (N : ℕ) (d : ℕ → ℝ) (hnn : ∀ j, 0 ≤ d j) :
    ∑ h ∈ range N, charge N h d ≤ 8 * ∑ j ∈ range N, d j := by
  have hk : q ^ 1 / (1 - q) ≤ 4 := by
    rw [div_le_iff₀ (sub_pos.mpr q_lt), pow_one]
    linarith only [q_bound]
  have hr := sum_by_row (N := N) (K q 1) d
    (fun i => (K_row q_nonneg q_lt 1 N i).trans hk) hnn
  have hc := sum_by_col (N := N) (K q 1) d
    (fun j => (K_col q_nonneg q_lt 1 N j).trans hk) hnn
  unfold charge
  rw [sum_comm]
  simp_rw [mul_add, sum_add_distrib]
  linarith only [hr,hc]

theorem q_lb : (2:ℝ) / 3 ≤ q := by nlinarith only [q_nonneg,q_sq]

/-- Average the contraction inequality over admissible replacement centers.
The squared scale ratio is encoded as `(q^(h-j))^2`. -/
theorem local_cost (N : ℕ) (hh : h < N) (I : ι → ℝ) (x : ℕ → ι → ℝ)
    (c : ℕ → ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hI : ∀ b, I b = 0 ∨ I b = 1) (hsmall : avg (Z.T h a) I ≤ 1/2^24)
    (hc : ∀ j, 0 ≤ c j) (hx : ∀ j b, 0 ≤ x j b)
    (ht : ∀ j < h, ∀ b ∈ Z.Z h a, x j b ≤ c j + (q^(h-j))^2 * x h b)
    (ht' : ∀ j < h, ∀ b ∈ Z.Z h a, c j ≤ x j b + (q^(h-j))^2 * x h b)
    (test : ∀ b ∈ Z.Z h a, I b = 0 →
      q * Q ≤ ∑ j ∈ range h, (q^(h-j))⁻¹ *
        (x j b^2 - avg (Z.T h a) (fun d => x j d ^ 2))) :
    Q ≤ (1/512) * charge N h (fun j => avg (Z.T h a) (fun b => x j b ^ 2)) := by
  let μ := Z.T h a
  let d := fun j => avg μ (fun b => x j b ^ 2)
  have hd : ∀ j, 0 ≤ d j :=
    fun j => sum_nonneg fun b _ => mul_nonneg (Z.T_nn _ _ _) (sq_nonneg _)
  let F := fun (j : ℕ) (b : ι) => (q^(h-j))⁻¹ * ((1-I b) * (x j b^2 - d j))
  have pp : ∀ b ∈ Z.Z h a, (q * Q) * (1 - I b) ≤ ∑ j ∈ range h, F j b := by
    intro b hb
    rcases hI b with hg|hg
    · simpa only [F,hg,sub_zero,mul_one,one_mul,d,μ] using test b hb hg
    · simp [F,hg]
  have hav := Z.T_le h a pp
  rw [avg_mul, avg_sub, Z.T_const, avg_sum _ _ F] at hav
  have lower : (1/2)*Q ≤ q*Q*(1-avg μ I) := by
    have hq : (1/2:ℝ) ≤ q*(1-avg μ I) := by
      change avg μ I ≤ 1/2^24 at hsmall
      nlinarith only [mul_le_mul_of_nonneg_left hsmall q_nonneg,q_lb]
    linarith only [mul_le_mul_of_nonneg_right hq hQ]
  have upper : ∀ j ∈ range h, avg μ (F j) ≤
      (1/1024) * (K q 1 j h * (d j + d h)) := by
    intro j hj
    have hj' := mem_range.mp hj
    let r := q^(h-j)
    have hr : 0 < r := pow_pos (by linarith [q_lb]) _
    have hr' : r^2 ≤ 1 := pow_le_one₀ hr.le (pow_le_one₀ q_nonneg q_lt.le)
    have rem := remove_estimate Z h a I (x j) (x h) hI hsmall (hc j) (sq_nonneg r) hr'
      (fun b _ => hx j b) (fun b _ => hx h b) (ht j hj') (ht' j hj')
    unfold F
    rw [avg_mul]
    refine (mul_le_mul_of_nonneg_left rem (inv_nonneg.mpr hr.le)).trans ?_
    rw [K, if_pos (show j+1 ≤ h from hj')]
    change r⁻¹ * (r^2 * ((1/1024) * (d j + d h))) ≤ 1/1024 * (r * (d j + d h))
    rw [← mul_assoc, sq, inv_mul_cancel_left₀ hr.ne']
    exact le_of_eq (by ring)
  have hs := (lower.trans hav).trans (sum_le_sum upper)
  rw [← mul_sum] at hs
  have hsub : (∑ j ∈ range h, K q 1 j h * (d j + d h)) ≤ charge N h d :=
    sum_le_sum_of_subset_of_nonneg (range_mono hh.le) fun j _ _ =>
      mul_nonneg (K_nonneg q_nonneg _ _ _) (add_nonneg (hd j) (hd h))
  change Q ≤ (1/512) * charge N h d
  linarith only [hs,hsub]

end Betti.Unmarked
