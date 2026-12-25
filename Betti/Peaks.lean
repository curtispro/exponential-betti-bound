import Betti.Projection
import Betti.Advance

/-! Integrate the finite separating inequality after taking all maxima. -/
noncomputable section
namespace Betti.Tree
open Finset Mixed MeasureTheory Probe
open scoped RealInnerProductSpace
attribute [local instance] Probe.prob
variable {M : Type*} [MetricSpace M] {n : ℕ} (T : Tree n M)
  (C : ∀ x : M, ComparisonAt x n) (P : Probe n)

theorem nh (h : ℕ) (a : Label n) : (T.Z h a).Nonempty := ⟨a,T.mem _ _⟩

def charge (b : Fin T.N → Label n → Label n → ℝ) (j : Fin T.N) (a : Label n) :=
  P.score (T.nh j a) (T.cloud C j a) (b j a) - avg (T.toCells.T j a) (b j a)

theorem point_peak (p : Fin T.N → Label n → Label n → ℝ) (u : ℝ)
    (hp : ∀ ω : T.Picker, (∑ j, p j ω.1 (ω.2 j)) + T.reward C ω ≤ u)
    (a : Label n) (g : Tangent n) :
    600000000 * (∑ j : Fin T.N, peak (T.nh j a) (T.cloud C j a)
      (fun i => p j a i / 600000000) g) ≤ 90000000000000000 * ‖g‖ ^ 2 + u := by
  choose i hi he using fun j : Fin T.N => exists_mem_eq_sup' (T.nh j a)
    (fun x => ⟪g,T.cloud C j a x⟫ + p j a x / 600000000)
  let ω : T.Picker := ⟨a, fun j => ⟨i j,hi j⟩⟩
  have h : (∑ j, p j a (i j)) + ‖∑ j : Fin T.N, T.cloud C j a (i j)‖ ^ 2 ≤ u := hp ω
  have hy := young_vector g (∑ j : Fin T.N, T.cloud C j a (i j))
  rw [inner_sum] at hy
  unfold peak
  rw [sum_congr rfl (fun j _ => he j),sum_add_distrib,← sum_div]
  linarith only [hy,h]

theorem integrated_peak (p : Fin T.N → Label n → Label n → ℝ) (u : ℝ)
    (hp : ∀ ω : T.Picker, (∑ j, p j ω.1 (ω.2 j)) + T.reward C ω ≤ u)
    (a : Label n) :
    600000000 * (∑ j : Fin T.N, P.score (T.nh j a) (T.cloud C j a)
      (fun i => p j a i / 600000000)) ≤ 90000000000000000 * n + u := by
  let f := fun j : Fin T.N => peak (T.nh j a) (T.cloud C j a) (fun i => p j a i / 600000000)
  have hi : ∀ j ∈ univ, Integrable (f j) P.μ := fun _ _ => P.peak_int _ _ _
  have h := integral_mono ((integrable_finset_sum univ hi).const_mul 600000000)
    ((P.second.const_mul 90000000000000000).add (integrable_const u))
    (show (fun g => 600000000 * ∑ j, f j g) ≤
      fun g => 90000000000000000 * ‖g‖ ^ 2 + u from T.point_peak C p u hp a)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_finset_sum univ hi, integral_add (P.second.const_mul _)
    (integrable_const _),integral_const_mul, integral_const,measureReal_univ_eq_one,one_smul] at h
  exact h.trans (by gcongr; exact P.budget)

theorem total_charge (hv : T.Variation) :
    ∃ b : Fin T.N → Label n → Label n → ℝ,
    600000000 * (∑ j : Fin T.N, avg uniform (T.charge C P b j)) ≤
      90000000000000000 * n + T.cap := by
  obtain ⟨p,u,hp,hu⟩ := T.potential C hv
  let b := fun j a i => p j a i / 600000000
  let m := fun (j : Fin T.N) (a : Label n) => P.score (T.nh j a) (T.cloud C j a) (b j a)
  refine ⟨b,?_⟩
  have h := avg_le uniform uniform_nn (T.integrated_peak C P p u hp)
  rw [avg_mul, uconst, avg_sum uniform univ m] at h
  have he : (∑ j, avg uniform (T.charge C P b j)) =
      (∑ j, avg uniform (m j)) -
      avg uniform (fun a => ∑ j : Fin T.N, avg (T.toCells.T j a) (p j a)) / 600000000 := by
    rw [avg_sum uniform univ (fun (j : Fin T.N) a => avg (T.toCells.T j a) (p j a)),sum_div,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold charge
    rw [avg_sub]
    simp only [m,b,avg,← mul_div_assoc,← sum_div]
  rw [he]
  linarith only [h, hu]

theorem charge_code (b : Fin T.N → Label n → Label n → ℝ) (j : Fin T.N) (a : Label n) :
    0 ≤ T.charge C P b j a ∧ ∃ Q : Label n → Label n,
    (∀ i k, k ∈ T.Z T.N i → Q i = Q k) ∧
    splitEntropy (T.Z j a) Q + (∑ i ∈ T.Z j a, (dist (T.X i) (T.X (Q i))/T.s j)^2)
      ≤ 11000 * ((T.Z j a).card : ℝ) * T.charge C P b j a := by
  obtain ⟨R,hR⟩ := P.prices (T.nh j a) (T.cloud C j a) (b j a)
  have hr : avg (T.toCells.T j a) R.r = T.charge C P b j a := by
    simp_rw [show R.r = _ from funext hR]
    rw [avg_sub, T.toCells.T_const, charge]
  constructor
  · rw [← hr, T.cell_avg]
    exact mul_nonneg (by positivity) (sum_nonneg R.nn)
  obtain ⟨Q,_,hQ,h⟩ := R.quantize
  refine ⟨Q,fun i k hk => hQ i k ?_,?_⟩
  · rw [T.repeated i T.N (T.horizon i).le] at hk
    unfold cloud
    rw [(T.leaf i k hk).2.1]
  rw [← hr, T.cell_avg]
  have hc : ((T.Z j a).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (T.card_pos' j a)).ne'
  rw [← mul_assoc,show 11000 * ((T.Z j a).card : ℝ) * (1 / (T.Z j a).card) = 11000 by field_simp]
  apply le_trans _ h
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  have hs := T.s_pos j
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [cloud,cloud,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((C (T.X a)).hinge _ _) (by positivity)

include C P in
theorem codes (hv : T.Variation) :
    ∃ G : ℕ → Label n → ℝ,
    (600000000 * (∑ j ∈ range T.N, avg uniform (G j)) ≤
      90000000000000000 * n + T.cap) ∧
    ∀ j < T.N, ∀ a, 0 ≤ G j a ∧ ∃ Q : Label n → Label n,
    (∀ i k, k ∈ T.Z T.N i → Q i = Q k) ∧
    splitEntropy (T.Z j a) Q + (∑ i ∈ T.Z j a, (dist (T.X i) (T.X (Q i))/T.s j)^2)
      ≤ 11000 * ((T.Z j a).card : ℝ) * G j a := by
  obtain ⟨b,hb⟩ := T.total_charge C P hv
  refine ⟨fun j => T.charge C P b (T.clamp j),?_,?_⟩
  · rw [← Fin.sum_univ_eq_sum_range]
    simpa only [show ∀ j : Fin T.N, T.clamp j.val = j from fun j => Fin.ext (T.clamp_eq j.isLt)]
      using hb
  · intro j hj a
    have he := T.charge_code C P b (T.clamp j) a
    rw [T.clamp_eq hj] at he
    exact he
end Betti.Tree
