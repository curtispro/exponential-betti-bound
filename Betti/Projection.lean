import Betti.Coding
import Betti.Paths
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! From lower bounds for projections and maxima of a centered Euclidean
random vector to a code. The comparison and tail inputs are independent
of the geometry, the tree and its weights. -/
noncomputable section
namespace Betti
open Real Finset MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ}

/-- Analytic input. A standard Gaussian is the intended law. Existence of
such a law is not being asserted by the definition. -/
structure Probe (n : ℕ) where
  μ : Measure (Tangent n)
  prob : IsProbabilityMeasure μ
  second : Integrable (fun g => ‖g‖ ^ 2) μ
  budget : (∫ g, ‖g‖ ^ 2 ∂μ) ≤ (n:ℝ)
  linear : ∀ x : Tangent n, Integrable (fun g => ⟪g,x⟫) μ
  centered : ∀ x : Tangent n, (∫ g, ⟪g,x⟫ ∂μ) = 0
  tail : ∀ (v : Tangent n) (r : ℝ), 0 ≤ r → 0 < ‖v‖ →
    (if r ≤ 1 then 1 else exp (-r)) / 100 ≤
      μ.real {g | (1 + √r/100)*‖v‖ ≤ ⟪g,v⟫}
  sudakov : ∀ (S : Finset (Label n)) (y : Label n → Tangent n) (k : ℕ), 1 ≤ k →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (k:ℝ) < dist (y i) (y j)^2) →
    ∀ f : Tangent n → ℝ, Integrable f μ → (∀ i ∈ S, ∀ g, ⟪g,y i⟫ ≤ f g) →
      (∫ g, f g ∂μ) ≤ 2*k → (S.card:ℝ) ≤ exp (800*k)

namespace Probe
attribute [local instance] Probe.prob

theorem int_sup {ι : Type} (P : Probe n) (A : Finset ι) (h : A.Nonempty)
    (f : ι → Tangent n → ℝ) (hi : ∀ i, Integrable (f i) P.μ) :
    Integrable (fun g => A.sup' h (fun i => f i g)) P.μ := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at h
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa using hi a
    · simp only [sup'_insert hs]
      exact (hi a).sup (ih hs)

variable (P : Probe n) {A : Finset (Label n)} {y : Label n → Tangent n}
  {f : Tangent n → ℝ} {r : Label n → ℝ}

theorem central_cell {a i : Label n} (ha : a ∈ A) (hi : i ∈ A)
    (hint : Integrable f P.μ) (hzero : ∫ g, f g ∂P.μ = 0)
    (hupper : ∀ b ∈ A, ∀ g, ⟪g,y b⟫ - r b ≤ f g)
    (hn : 0 ≤ r i) (hle : r a ≤ r i)
    (hc : r i ≤ 1 ∨ r a ≤ exp (-r i)) :
    dist (y i) (y a)^2 ≤ 10000 * r i := by
  let v := y i - y a
  rw [dist_eq_norm]
  by_contra! h
  have hv : 100 * √(r i) < ‖v‖ := by
    change 10000 * r i < ‖v‖ ^ 2 at h
    nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (r i),norm_nonneg v]
  let E := {g : Tangent n | (1 + √(r i)/100)*‖v‖ ≤ ⟪g,v⟫}
  have hE : MeasurableSet E := isClosed_le continuous_const
    (continuous_id.inner continuous_const) |>.measurableSet
  have h₁ : 0 ≤ r a := by
    have b := integral_mono ((P.linear (y a)).sub (integrable_const (r a))) hint
      (show (fun g => ⟪g,y a⟫ - r a) ≤ f from hupper a ha)
    simp only [Pi.sub_apply] at b
    rw [integral_sub (P.linear _) (integrable_const _),P.centered,integral_const,hzero] at b
    simpa using b
  have hh : E.indicator (fun _ => ‖v‖) ≤ fun g => f g - (⟪g,y a⟫ - r a) := by
    intro g
    by_cases hg : g ∈ E
    · rw [Set.indicator_of_mem hg]
      change (1 + √(r i)/100)*‖v‖ ≤ ⟪g,y i - y a⟫ at hg
      rw [inner_sub_right] at hg
      nlinarith only [hg, hupper i hi g, h₁, sq_sqrt hn,
        mul_le_mul_of_nonneg_right hv.le (sqrt_nonneg (r i))]
    · rw [Set.indicator_of_notMem hg]
      exact sub_nonneg.mpr (hupper a ha g)
  have hb := integral_mono ((integrable_const _).indicator hE)
    (hint.sub ((P.linear _).sub (integrable_const _))) hh
  simp only [Pi.sub_apply] at hb
  rw [integral_indicator_const _ hE, smul_eq_mul,
    integral_sub (g := fun g => ⟪g,y a⟫ - r a) hint ((P.linear _).sub (integrable_const _)), hzero,
    integral_sub (P.linear _) (integrable_const _), P.centered, integral_const,
    measureReal_univ_eq_one, one_smul, zero_sub, zero_sub, neg_neg] at hb
  have hv0 : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) hv
  have hl := (mul_le_mul_of_nonneg_right (P.tail v _ hn hv0) hv0.le).trans hb
  split at hl
  next h =>
    have h' : r i ≤ √(r i) := by nlinarith [sq_sqrt hn, sqrt_nonneg (r i)]
    linarith
  next h =>
    have h' := hc.resolve_left h
    have hr : 1 < √(r i) := by nlinarith [sq_sqrt hn, sqrt_nonneg (r i)]
    nlinarith only [hl,h',mul_lt_mul_of_pos_left (show 100 < ‖v‖ by linarith) (exp_pos (-r i))]

def peak (ha : A.Nonempty) (v : Label n → Tangent n) (b : Label n → ℝ) (g : Tangent n) :=
  A.sup' ha (fun i => ⟪g,v i⟫ + b i)

theorem peak_int (ha : A.Nonempty) (v : Label n → Tangent n) (b : Label n → ℝ) :
    Integrable (peak ha v b) P.μ :=
  P.int_sup A ha (fun i g => ⟪g,v i⟫ + b i) (fun _ => (P.linear _).add (integrable_const _))

def score (ha : A.Nonempty) (v : Label n → Tangent n) (b : Label n → ℝ) :=
  ∫ g, peak ha v b g ∂P.μ

theorem prices (ha : A.Nonempty) (v : Label n → Tangent n) (b : Label n → ℝ) :
    ∃ R : Quantize.Prices A v, ∀ i, R.r i = P.score ha v b - b i := by
  let m := P.score ha v b
  let r := fun i => m - b i
  let f := fun g => peak ha v b g - m
  have hint : Integrable f P.μ := (P.peak_int ha v b).sub (integrable_const _)
  have hz : ∫ g, f g ∂P.μ = 0 := by
    rw [show f = (fun g => peak ha v b g - m) from rfl,
      integral_sub (P.peak_int ha v b) (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
    exact sub_self _
  have hupper : ∀ i ∈ A, ∀ g, ⟪g,v i⟫ - r i ≤ f g := by
    intro i hi g
    have he : ⟪g,v i⟫ + b i ≤ peak ha v b g := le_sup' (fun j => ⟪g,v j⟫ + b j) hi
    unfold f r
    linarith
  have hnn : ∀ i ∈ A, 0 ≤ r i := by
    intro i hi
    have h := integral_mono ((P.linear (v i)).sub (integrable_const (r i))) hint
      (show (fun g => ⟪g,v i⟫ - r i) ≤ f from hupper i hi)
    simp only [Pi.sub_apply] at h
    rw [integral_sub (P.linear _) (integrable_const _),P.centered,integral_const,hz] at h
    simpa using h
  obtain ⟨i,hi,hm⟩ := exists_min_image A r ha
  refine ⟨⟨r,i,hi,hnn,hm,fun j hj => P.central_cell hi hj hint hz hupper (hnn j hj) (hm j hj),
    ?_⟩,fun _ => rfl⟩
  intro k hk S hS hr hsep
  refine P.sudakov S v k hk hsep (fun g => f g + 2*k) (hint.add (integrable_const _)) ?_ ?_
  · intro j hj g
    linarith only [hupper _ (hS hj) g, hr _ hj]
  · rw [integral_add hint (integrable_const _), hz, integral_const, measureReal_univ_eq_one, one_smul,
      zero_add]
end Probe
end Betti
