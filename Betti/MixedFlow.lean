import Betti.Hinge
import Mathlib.Topology.Order.Compact

/-!
# Short motions from hinge comparison

Section 14 can use a separate map for each small time. We construct it
without a differentiable exponential map or a gradient-flow theorem.
On a finite collection of positions we take a simultaneous step opposite
to the selected log of the test point. The one-point estimate has a
quadratic remainder. The two-point estimate has an additive quadratic
error, which we absorb into an arbitrarily small allowance per unit time.
Maximizing the time up to which the estimates hold and then using compactness
removes both the finite collection and the allowance. The resulting map is
Lipschitz. It suffices that log directions be approximable at arbitrarily small scales.
-/
open Filter Metric Set
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Betti.Motion
variable {n : ℕ} {M : Type*} [MetricSpace M]
variable {D : ℝ} (diam : ∀ x z : M, dist x z ≤ D)

def slope (x y z : M) := dist x y ^ 2 - dist z y ^ 2 + dist x z ^ 2

def factor (s : ℝ) := 1 + 2*s + 4*s^2

def Good (D : ℝ) (y : M) (S : Finset M) (a s : ℝ) (f : M → M) : Prop :=
  ∀ x ∈ S,
    dist (f x) x ≤ s*D ∧
    dist (f x) x ≤ s*dist x y + s^2*D ∧
    (∀ z, dist (f x) z ^ 2 ≤ dist x z ^ 2 + s * slope x y z + 2*s^2*D^2 + a*s*D^2) ∧
    (∀ z ∈ S, dist (f x) (f z) ^ 2 ≤ factor s * dist x z ^ 2 + a*s*D^2)

include diam in
theorem sq_change {x u : M} {s : ℝ} (h : dist u x ≤ s*D) (z : M) :
    dist u z ^ 2 ≤ dist x z ^ 2 + 2*s*D^2 := by
  have h1 : dist u z - dist x z ≤ s*D := by linarith only [dist_triangle u x z, h]
  have h2 : dist u z + dist x z ≤ 2*D := by linarith only [diam u z, diam x z]
  have h3 := mul_le_mul h1 h2 (add_nonneg dist_nonneg dist_nonneg)
    (le_trans dist_nonneg h)
  linarith only [h3]

variable (C : ∀ x : M, ComparisonAt x n)

def Step (C : ∀ x : M, ComparisonAt x n) (y x u : M) (e ε : ℝ) : Prop :=
  ‖(C x).vec u - (-e) • (C x).vec y‖ ≤ ε ∧ dist u x ≤ e * dist x y

variable {C} {y x u z v : M} {e s a ε : ℝ}

theorem Step.size (h : Step C y x u e ε) : dist u x ≤ e * dist x y := h.2

include diam in
theorem Step.bound (h : Step C y x u e ε) (he : 0 ≤ e) :
    dist u x ≤ e * D :=
  h.size.trans (mul_le_mul_of_nonneg_left (diam _ _) he)

include diam in
theorem Step.one (h : Step C y x u e ε) (he : 0 ≤ e) (z : M) :
    dist u z ^ 2 ≤ dist x z ^ 2 + e * slope x y z + e^2*D^2 + 2*ε*D := by
  have h1 := (C x).squared u z
  rw [dist_comm z x] at h1
  have h2 := (C x).commonHinge y z
  rw [dist_comm y x, dist_comm z x, dist_comm y z] at h2
  have h3 := pow_le_pow_left₀ dist_nonneg (h.bound diam he) 2
  have h4 := real_inner_le_norm ((-e) • (C x).vec y - (C x).vec u) ((C x).vec z)
  rw [inner_sub_left,real_inner_smul_left,norm_sub_rev,(C x).radial] at h4
  have h5 := h4.trans (mul_le_mul h.1 (diam z x) dist_nonneg ((norm_nonneg _).trans h.1))
  unfold slope
  linarith only [h1,h3,h5,mul_le_mul_of_nonneg_left h2 he]

include diam in
theorem Step.pair (h : Step C y x u e ε) (h' : Step C y z v e ε) (he : 0 ≤ e) :
    dist u v ^ 2 ≤ (1 + 2*e)*dist x z ^ 2 + 6*e^2*D^2 + 4*ε*D := by
  have h1 := h.one diam he z
  have h2 := h'.one diam he u
  unfold slope at h1 h2
  rw [dist_comm v u, dist_comm z u] at h2
  have hm := h.bound diam he
  have h3 := sq_change diam hm z
  rw [dist_comm] at hm
  have h4 := sq_change diam hm y
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 he, mul_le_mul_of_nonneg_left h4 he]

include diam in
theorem step_eventually (C : ∀ x : M, ComparisonAt x n) (y x : M)
    (ha : 0 < a) (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ u : M, Step C y x u (e*b) (e*(a*D/100)) := by
  rcases (dist_nonneg.trans (diam x y)).eq_or_lt with hd|hd
  · have hxy : x = y := dist_le_zero.mp ((diam x y).trans hd.ge)
    have hzero : (C x).vec x = 0 := norm_eq_zero.mp (by rw [(C x).radial,dist_self])
    exact Eventually.of_forall fun _ => ⟨x,by simp [Step,← hxy,hzero,← hd]⟩
  filter_upwards [(C x).localBall ((-b) • (C x).vec y) (a*D/100) (by positivity)]
    with e he
  obtain ⟨u,hu,hv⟩ := he
  rw [← mul_smul,mul_neg] at hu
  rw [(C x).radial,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hb,
    (C x).radial,dist_comm y x,← mul_assoc] at hv
  exact ⟨u,hu,hv⟩

theorem limit_slack {t d b : ℝ} (h : ∀ a : ℝ, 0 < a → d ≤ b + a*t*D^2) : d ≤ b := by
  have he : Tendsto (fun a : ℝ => b + a*t*D^2) (𝓝[>] 0) (𝓝 b) := by
    have he' : Continuous (fun a : ℝ => b + a*t*D^2) := by fun_prop
    simpa [ContinuousWithinAt] using ((he'.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0))
  exact ge_of_tendsto he (eventually_mem_nhdsWithin.mono fun a ha => h a ha)

theorem allowance (hs : 0 ≤ s) (hs' : s ≤ 1/4) (he : 0 ≤ e) (ha : 24*e ≤ a)
    (d : ℝ) : (1+2*e) * (factor s * d^2 + a*s*D^2) + 6*e^2*D^2 + 4*(e*(a*D/100))*D ≤
    factor (s+e) * d^2 + a*(s+e)*D^2 := by
  have ha' : 0 ≤ a := by linarith
  have h1 : 0 ≤ 4*s*e*(1-2*s)*d^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) he)
      (by linarith only [hs'])) (sq_nonneg _)
  have h2 : 0 ≤ a*e*(1/2-2*s)*D^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg ha' he) (by linarith only [hs'])) (sq_nonneg _)
  unfold factor
  linarith only [h1, h2, mul_nonneg (sq_nonneg e) (sq_nonneg D), mul_nonneg (sq_nonneg e) (sq_nonneg d),
    mul_le_mul_of_nonneg_right ha (mul_nonneg he (sq_nonneg D))]

include diam in
theorem advance {S : Finset M} {f g : M → M}
    (h : Good D y S a s f) (step : ∀ x ∈ S, Step C y (f x) (g x) e (e*(a*D/100)))
    (hs : 0 ≤ s) (hs' : s ≤ 1/4) (he : 0 ≤ e) (ha : 24 * e ≤ a) :
    Good D y S a (s+e) g := by
  intro x hx
  have hh := step x hx
  obtain ⟨h1,h2,h3,h4⟩ := h x hx
  have hd := dist_nonneg.trans (diam x y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hh.bound diam he, h1, dist_triangle (g x) (f x) x]
  · have h5 : dist (f x) y ≤ s*D + dist x y := (dist_triangle _ _ _).trans (add_le_add h1 le_rfl)
    linarith only [h2, dist_triangle (g x) (f x) x, hh.size,
      mul_le_mul_of_nonneg_left h5 he, mul_nonneg (mul_nonneg hs he) hd,
      mul_nonneg (sq_nonneg e) hd]
  · intro z
    have h5 := hh.one diam he z
    have h6 := h3 z
    unfold slope at h5 h6 ⊢
    linarith only [h5, h6, mul_le_mul_of_nonneg_left (sq_change diam h1 y) he,
      mul_le_mul_of_nonneg_left (sq_change diam h1 z) he,
      mul_nonneg (mul_nonneg (show 0 ≤ a by linarith) he) (sq_nonneg D), mul_nonneg (sq_nonneg e) (sq_nonneg D)]
  · intro z hz
    refine (hh.pair diam (step z hz) he).trans ?_
    refine le_trans ?_ (allowance (D := D) hs hs' he ha (dist x z))
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h4 z hz) (by linarith only [he])) le_rfl) le_rfl

theorem closed_good (D : ℝ) (y : M) (S : Finset M) (a : ℝ) :
    IsClosed {p : ℝ × (M → M) | Good D y S a p.1 p.2} := by
  simp only [Good, setOf_forall, setOf_and, factor]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · apply isClosed_le <;> fun_prop
  · apply isClosed_le <;> fun_prop
  · refine isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop
  · refine isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop

include diam in
theorem can_step (C : ∀ x : M, ComparisonAt x n) (y : M) (S : Finset M)
    (f : M → M) {b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ e : ℝ, 0 < e ∧ e ≤ b ∧ ∃ g : M → M, ∀ x ∈ S, Step C y (f x) (g x) e (e*(a*D/100)) := by
  classical
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ x ∈ (S : Set M),
      ∃ u, Step C y (f x) u e (e*(a*D/100)) := by
    refine (eventually_all_finite S.finite_toSet).mpr fun x _ => ?_
    simpa using step_eventually diam C y (f x) ha 1 zero_le_one
  have em : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ b :=
    (eventually_mem_nhdsWithin).and
      ((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le)
  obtain ⟨e, ⟨he,he'⟩, hs⟩ := (em.and ev).exists
  have hchoose (x : M) : ∃ u, x ∈ S → Step C y (f x) u e (e*(a*D/100)) := by
    by_cases hx : x ∈ S
    · obtain ⟨u,hu⟩ := hs x hx
      exact ⟨u, fun _ => hu⟩
    · exact ⟨y, fun h => (hx h).elim⟩
  choose g hg using hchoose
  exact ⟨e, he, he', g, hg⟩

variable [CompactSpace M]

include diam in
theorem finite_motion (C : ∀ x : M, ComparisonAt x n) (y : M) (S : Finset M)
    {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    ∃ f, Good D y S a t f := by
  let B := (Icc 0 t ×ˢ (univ : Set (M → M))) ∩
    {p : ℝ × (M → M) | Good D y S a p.1 p.2}
  have hB : IsCompact B :=
    (isCompact_Icc.prod isCompact_univ).inter_right (closed_good D y S a)
  have hn : B.Nonempty := by
    refine ⟨(0,id), ⟨⟨le_rfl, ht⟩, trivial⟩, ?_⟩
    simp [Good, factor]
  obtain ⟨⟨s,f⟩,⟨⟨⟨hs,hs'⟩,_⟩,hf⟩,hmax⟩ := hB.exists_isMaxOn hn continuous_fst.continuousOn
  change 0 ≤ s at hs
  change s ≤ t at hs'
  change Good D y S a s f at hf
  rcases hs'.eq_or_lt with h | h
  · exact ⟨f, h ▸ hf⟩
  obtain ⟨e,he,he',g,hg⟩ := can_step diam C y S f ha
    (show 0 < min (t-s) (a/24) from lt_min (by linarith) (by linarith))
  obtain ⟨het,hea⟩ := le_min_iff.mp he'
  have hnew := advance diam hf hg hs (hs'.trans ht') he.le (by linarith)
  have hmem : (s+e,g) ∈ B := ⟨⟨⟨add_nonneg hs he.le, by dsimp; linarith⟩,trivial⟩,hnew⟩
  have hle : s+e ≤ s := hmax hmem
  linarith only [hle,he]

/-- Uniform bounds for a time-t motion. There is no assertion that these
motions form a semigroup or that the choice is continuous in time. -/
structure Bounds (D : ℝ) (y : M) (t : ℝ) (f : M → M) : Prop where
  near : ∀ x, dist (f x) x ≤ t*D
  speed : ∀ x, dist (f x) x ≤ t*dist x y + t^2*D
  test : ∀ x z, dist (f x) z ^ 2 ≤ dist x z ^ 2 + t*slope x y z + 2*t^2*D^2
  lipsq : ∀ x z, dist (f x) (f z) ^ 2 ≤ factor t * dist x z ^ 2

include diam in
theorem all_motion (C : ∀ x : M, ComparisonAt x n) (y : M)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    ∃ f, Bounds D y t f := by
  classical
  let I := Finset M × {a : ℝ // 0 < a}
  let A : I → Set (M → M) := fun p => {f | Good D y p.1 p.2.val t f}
  haveI : Nonempty I := ⟨(∅, ⟨1,zero_lt_one⟩)⟩
  have hdir : Directed (· ⊇ ·) A := by
    rintro ⟨S,⟨a,ha⟩⟩ ⟨U,⟨b,hb⟩⟩
    have sub (V : Finset M) (hV : V ⊆ S ∪ U) (c : ℝ) (h : min a b ≤ c)
        (f : M → M) (hf : Good D y (S ∪ U) (min a b) t f) :
        Good D y V c t f := by
      intro x hx
      obtain ⟨h1,h2,h3,h4⟩ := hf x (hV hx)
      refine ⟨h1,h2,fun z => (h3 z).trans ?_,fun z hz => (h4 z (hV hz)).trans ?_⟩ <;>
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h ht) (sq_nonneg D))
    exact ⟨(S ∪ U, ⟨min a b, lt_min ha hb⟩),
      fun f hf => sub S Finset.subset_union_left _ (min_le_left a b) f hf,
      fun f hf => sub U Finset.subset_union_right _ (min_le_right a b) f hf⟩
  have hne : ∀ p, (A p).Nonempty :=
    fun p => finite_motion diam C y p.1 p.2.property ht ht'
  have hcl : ∀ p, IsClosed (A p) := fun p =>
    (closed_good D y p.1 p.2.val).preimage
      (show Continuous (fun f : M → M => (t,f)) from continuous_const.prodMk continuous_id)
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hdir hne (fun p => (hcl p).isCompact) hcl
  have hg (S : Finset M) {a : ℝ} (ha : 0 < a) : Good D y S a t f :=
    mem_iInter.mp hf (S,⟨a,ha⟩)
  have h₀ (x : M) := hg {x} zero_lt_one x (by simp)
  refine ⟨f, fun x => (h₀ x).1, fun x => (h₀ x).2.1, ?_, ?_⟩
  · intro x z
    exact limit_slack (t := t) (D := D) fun a ha => (hg {x} ha x (by simp)).2.2.1 z
  intro x z
  have h (a : ℝ) (ha : 0 < a) := (hg {x,z} ha x (by simp)).2.2.2 z (by simp)
  exact limit_slack h

variable {t : ℝ} {f : M → M}
omit [CompactSpace M] in
theorem Bounds.lip (b : Bounds D y t f) (ht : 0 ≤ t) (x z : M) :
    dist (f x) (f z) ≤ (1+t+2*t^2) * dist x z := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) dist_nonneg)
  rw [mul_pow]
  refine (b.lipsq x z).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  unfold factor
  linarith only [sq_nonneg (t+2*t^2)]

omit [CompactSpace M] in
theorem Bounds.continuous (b : Bounds D y t f) (ht : 0 ≤ t) : Continuous f :=
  (lipschitzWith_iff_dist_le_mul.mpr
    (show ∀ x z, dist (f x) (f z) ≤ (↑(⟨1+t+2*t^2, by positivity⟩ : NNReal) : ℝ) * dist x z
      from b.lip ht)).continuous

include diam in
omit [CompactSpace M] in
theorem Bounds.coarse (b : Bounds D y t f) (x z : M) :
    dist (f x) z ^ 2 ≤ dist x z ^ 2 + 2*t*dist x z*dist x y + 3*t^2*D^2 := by
  have h1 := pow_le_pow_left₀ dist_nonneg (dist_triangle (f x) x z) 2
  have h2 := pow_le_pow_left₀ dist_nonneg (b.near x) 2
  have h3 := mul_le_mul_of_nonneg_right (b.speed x) (dist_nonneg (x := x) (y := z))
  have hd := dist_nonneg.trans (diam x y)
  have h4 := mul_le_mul_of_nonneg_left (diam x z) (mul_nonneg (sq_nonneg t) hd)
  linarith only [h1,h2,h3,h4]

end Betti.Motion
