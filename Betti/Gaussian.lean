import Betti.Gauss
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The Euclidean Gaussian law

The second moment follows from the supporting line of the integral of
`exp (-b * ‖x‖²)` at `b = 1/2`. This avoids differentiating under the
integral. The translation bound uses the geometric mean of the two
oppositely translated densities.
-/
open MeasureTheory Real Filter Set
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Betti.Gaussian
variable {n : ℕ}

def raw (b : ℝ) (x : Tangent n) := exp (-b * ‖x‖ ^ 2)

def Z (n : ℕ) (b : ℝ) := (π / b) ^ ((n:ℝ) / 2)

lemma Z_pos (n : ℕ) {b : ℝ} (hb : 0 < b) : 0 < Z n b := by
  unfold Z; positivity

lemma raw_integral (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x : Tangent n, raw b x = Z n b := by
  unfold raw Z
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]

lemma raw_int (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (raw b : Tangent n → ℝ) := by
  by_contra h
  have h' := raw_integral n hb
  rw [integral_undef h] at h'
  exact (Z_pos n hb).ne h'

lemma support_line (x : Tangent n) (b : ℝ) :
    (1/2 - b) * (‖x‖^2 * raw (1/2) x) + raw (1/2) x ≤ raw b x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp ((1/2 - b) * ‖x‖^2))
    (exp_pos (-(1/2) * ‖x‖^2)).le
  rw [← exp_add, show (1/2 - b) * ‖x‖^2 + -(1/2) * ‖x‖^2 = -b * ‖x‖^2 by ring] at h
  unfold raw
  exact le_trans (by ring_nf; exact le_rfl) h

lemma second_int (n : ℕ) :
    Integrable (fun x : Tangent n => ‖x‖^2 * raw (1/2) x) := by
  refine ((raw_int n (b := 1/4) (by norm_num)).const_mul 4).mono'
    (by unfold raw; fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (show 0 ≤ raw (1/2) x from (exp_pos _).le))]
  have h := support_line x (1/4)
  have hp : 0 ≤ raw (1/2) x := (exp_pos _).le
  linarith

lemma Z_deriv (n : ℕ) : HasDerivAt (Z n) (-(n:ℝ) * Z n (1/2)) (1/2) := by
  have hd : HasDerivAt (fun t : ℝ => π / t) (-4*π) (1/2) := by
    convert (hasDerivAt_const (1/2 : ℝ) π).div (hasDerivAt_id' (1/2 : ℝ))
      (show (1/2 : ℝ) ≠ 0 by norm_num) using 1
    ring
  have hp : (π / (1/2)) ≠ 0 := by positivity
  have h := hd.rpow_const (p := (n:ℝ)/2) (Or.inl hp)
  rw [Real.rpow_sub_one hp] at h
  convert h using 1
  unfold Z
  field_simp
  ring

lemma second_integral (n : ℕ) :
    (∫ x : Tangent n, ‖x‖^2 * raw (1/2) x) = (n:ℝ) * Z n (1/2) := by
  let M := ∫ x : Tangent n, ‖x‖^2 * raw (1/2) x
  have hmin : IsLocalMin (fun b => Z n b + b*M) (1/2) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)] with b hb
    have h := integral_mono (((second_int n).const_mul (1/2 - b)).add
      (raw_int n (b := 1/2) (by norm_num))) (raw_int n hb)
      (show _ ≤ _ from fun x => support_line x b)
    simp only [Pi.add_apply] at h
    rw [integral_add ((second_int n).const_mul _) (raw_int n (by norm_num)),
      integral_const_mul,raw_integral n (show (0:ℝ) < 1/2 by norm_num),
      raw_integral n hb] at h
    dsimp [M]
    linarith
  have h := hmin.hasDerivAt_eq_zero
    ((Z_deriv n).add ((hasDerivAt_id' (1/2 : ℝ)).mul_const M))
  change M = _
  linarith

def density (x : Tangent n) := (Z n (1/2))⁻¹ * raw (1/2) x

lemma density_pos (x : Tangent n) : 0 < density x :=
  mul_pos (inv_pos.mpr (Z_pos n (by norm_num))) (exp_pos _)

lemma density_int (n : ℕ) : Integrable (density : Tangent n → ℝ) :=
  (raw_int n (b := 1/2) (by norm_num)).const_mul _

lemma density_integral (n : ℕ) : ∫ x : Tangent n, density x = 1 := by
  unfold density
  rw [integral_const_mul, raw_integral n (by norm_num),
    inv_mul_cancel₀ (Z_pos n (by norm_num)).ne']

def law (n : ℕ) : Measure (Tangent n) :=
  volume.withDensity (fun x => ENNReal.ofReal (density x))

instance prob (n : ℕ) : IsProbabilityMeasure (law n) := by
  constructor
  have h := ofReal_integral_eq_lintegral_ofReal (density_int n)
    (Eventually.of_forall fun x => (density_pos x).le)
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← h,
    density_integral, ENNReal.ofReal_one]

lemma int_iff (f : Tangent n → ℝ) :
    Integrable f (law n) ↔ Integrable (fun x => f x * density x) := by
  rw [law, integrable_withDensity_iff (by unfold density raw; fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (density_pos _).le]

lemma integral_law (f : Tangent n → ℝ) :
    (∫ x, f x ∂law n) = ∫ x, f x * density x := by
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (by unfold density raw; fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (density_pos _).le, smul_eq_mul, mul_comm]

lemma second (n : ℕ) : Integrable (fun x => ‖x‖^2) (law n) := by
  rw [int_iff]
  simpa only [density,mul_left_comm] using (second_int n).const_mul (Z n (1/2))⁻¹

lemma budget (n : ℕ) : (∫ x, ‖x‖^2 ∂law n) = (n:ℝ) := by
  rw [integral_law]
  simp_rw [density,mul_left_comm _ (Z n (1/2))⁻¹]
  rw [integral_const_mul, second_integral, mul_left_comm,
    inv_mul_cancel₀ (Z_pos n (by norm_num)).ne', mul_one]

lemma linear (v : Tangent n) : Integrable (fun x => ⟪x,v⟫) (law n) := by
  refine ((second n).add (integrable_const (‖v‖^2))).mono' (by fun_prop)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  apply le_trans (abs_real_inner_le_norm x v)
  change _ ≤ ‖x‖^2 + ‖v‖^2
  nlinarith [sq_nonneg (‖x‖-‖v‖),mul_nonneg (norm_nonneg x) (norm_nonneg v)]

lemma density_neg (x : Tangent n) : density (-x) = density x := by
  simp only [density,raw,norm_neg]

lemma symm (f : Tangent n → ℝ) (hf : Integrable f (law n)) :
    Integrable (fun x => f (-x)) (law n) ∧
    (∫ x, f (-x) ∂law n) = ∫ x, f x ∂law n := by
  rw [int_iff] at hf
  rw [int_iff,integral_law,integral_law]
  exact ⟨by simpa only [density_neg] using hf.comp_neg,
    by simpa only [density_neg] using
      integral_neg_eq_self (fun x => f x * density x) volume⟩

lemma centered (v : Tangent n) : (∫ x, ⟪x,v⟫ ∂law n) = 0 := by
  have h := (symm _ (linear v)).2
  simp only [inner_neg_left,integral_neg] at h
  linarith

lemma mass {S : Set (Tangent n)} (hS : MeasurableSet S) :
    (law n).real S = ∫ x in S, density x := by
  rw [measureReal_def, law, withDensity_apply _ hS]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => (density_pos x).le)
    (density_int n).restrict.aestronglyMeasurable).symm

lemma translated_mass {S : Set (Tangent n)} (hS : MeasurableSet S) (w : Tangent n) :
    (law n).real {x | x - w ∈ S} = ∫ x in S, density (x + w) := by
  have hm : MeasurableSet {x | x - w ∈ S} := hS.preimage (measurable_id.sub measurable_const)
  rw [mass hm,← integral_indicator hm,← integral_add_right_eq_self _ w,
    ← integral_indicator hS]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ S <;> simp [Set.indicator, hx]

lemma density_product (x w : Tangent n) :
    (exp (-‖w‖^2/2) * density x)^2 = density (x+w) * density (x + -w) := by
  unfold density raw
  rw [← sub_eq_add_neg, norm_add_sq_real, norm_sub_sq_real]
  calc
    _ = ((Z n (1/2))⁻¹)^2 *
          ((exp (-‖w‖^2/2) * exp (-(1/2) * ‖x‖^2)) *
           (exp (-‖w‖^2/2) * exp (-(1/2) * ‖x‖^2))) := by ring
    _ = ((Z n (1/2))⁻¹)^2 *
          (exp (-(1/2) * (‖x‖^2 + 2*⟪x,w⟫ + ‖w‖^2)) *
           exp (-(1/2) * (‖x‖^2 - 2*⟪x,w⟫ + ‖w‖^2))) := by
      simp only [← exp_add]
      ring_nf
    _ = _ := by ring

lemma point_shift (a : ℝ) (x w : Tangent n) :
    (2*a*exp (-‖w‖^2/2)) * density x ≤
      density (x+w) + a^2 * density (x + -w) := by
  apply le_of_mul_le_mul_left _ (density_pos (x+w))
  have h := sq_nonneg (density (x+w) - a * (exp (-‖w‖^2/2) * density x))
  rw [sub_sq, mul_pow a, density_product] at h
  linarith only [h]

lemma shift (S : Set (Tangent n)) (hS : MeasurableSet S) (w : Tangent n) :
    exp (-‖w‖^2) * ((law n).real S)^2 ≤ (law n).real {x | x - w ∈ S} := by
  let a := exp (-‖w‖^2/2) * (law n).real S
  have h := integral_mono ((density_int n).restrict.const_mul (2*a*exp (-‖w‖^2/2)))
    (((density_int n).comp_add_right w).restrict.add
      (((density_int n).comp_add_right (-w)).restrict.const_mul (a^2)))
    (show _ ≤ _ from fun x => point_shift a x w)
    (μ := volume.restrict S)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add ((density_int n).comp_add_right w).restrict
      (((density_int n).comp_add_right (-w)).restrict.const_mul (a^2)),
    integral_const_mul,← mass hS,← translated_mass hS,← translated_mass hS] at h
  have hb : a^2 * (law n).real {x | x - -w ∈ S} ≤ a^2 :=
    mul_le_of_le_one_right (sq_nonneg _) measureReal_le_one
  have he : exp (-‖w‖^2) * ((law n).real S)^2 = a^2 := by
    unfold a
    rw [mul_pow, sq (exp _), ← exp_add]
    ring_nf
  rw [he]
  have ha : 2*a*exp (-‖w‖^2/2) * (law n).real S = 2*a^2 := by unfold a; ring
  linarith only [ha,h,hb]

end Betti.Gaussian

namespace Betti

/-- Existence of the centered Euclidean probability law with dimension
second moment and the squared-mass translation estimate. -/
theorem gauss (n : ℕ) : Nonempty (Gauss n) :=
  ⟨{ μ := Gaussian.law n
     prob := Gaussian.prob n
     second := Gaussian.second n
     budget := (Gaussian.budget n).le
     linear := Gaussian.linear
     centered := Gaussian.centered
     symm := Gaussian.symm
     shift := Gaussian.shift }⟩

end Betti
