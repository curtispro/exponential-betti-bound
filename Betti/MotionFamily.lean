import Betti.MixedFlow
import Mathlib.Topology.Homotopy.Basic

/-!
# A simultaneous family of short motions

A compactness argument on the product of the space and the unit interval
gives a map continuous jointly in time and position. Comparing a pair of
steps at different relative speeds introduces the extra square of the
speed difference. This gives the required continuity in the time variable.
-/
noncomputable section
open Filter Set Metric
open scoped Topology unitInterval
namespace Betti.Motion.Family

variable {n : ℕ} {M : Type*} [MetricSpace M] {D : ℝ} (diam : ∀ x z : M, dist x z ≤ D)
variable {C : ∀ x : M, ComparisonAt x n} {y x u z v : M} {e s a : ℝ}

include diam in
lemma slope_pair (x y z : M) (b c : I) :
    (b:ℝ) * slope x y z + (c:ℝ) * slope z y x ≤
      3 * dist x z ^ 2 + D^2 * ((b:ℝ) - c)^2 := by
  have hsq : |dist x y ^ 2 - dist z y ^ 2| ≤ dist x z * (2*D) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    rw [mul_comm (dist x y + dist z y)]
    exact mul_le_mul (abs_dist_sub_le x z y) (by linarith only [diam x y,diam z y])
      (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have h1 : ((b:ℝ)-c)*(dist x y^2-dist z y^2) ≤ dist x z^2 + D^2*((b:ℝ)-c)^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)).trans ?_
    have h := sq_nonneg (dist x z - D*|(b:ℝ)-c|)
    linarith only [h,congrArg (fun w : ℝ => D^2*w) (sq_abs ((b:ℝ)-c))]
  unfold slope
  rw [dist_comm z x]
  linarith only [h1, mul_le_mul_of_nonneg_right b.property.2 (sq_nonneg (dist x z)),
    mul_le_mul_of_nonneg_right c.property.2 (sq_nonneg (dist x z))]

include diam in
lemma scaled_pair {b c : I} (h : Step C y x u (e*b) (e*(a*D/100)))
    (h' : Step C y z v (e*c) (e*(a*D/100)))
    (he : 0 ≤ e) :
    dist u v ^ 2 ≤ (1+3*e)*dist x z^2 + e*(D^2*((b:ℝ)-c)^2) + 6*e^2*D^2 + 4*(e*(a*D/100))*D := by
  have hb := mul_nonneg he b.property.1
  have hc := mul_nonneg he c.property.1
  have hb' : e*b ≤ e := mul_le_of_le_one_right he b.property.2
  have hc' : e*c ≤ e := mul_le_of_le_one_right he c.property.2
  have hD := dist_nonneg.trans (diam x y)
  have h1 := h.one diam hb z
  have h2 := h'.one diam hc u
  have hm := (h.bound diam hb).trans (mul_le_mul_of_nonneg_right hb' hD)
  have h3 := sq_change diam hm z
  rw [dist_comm] at hm
  have h4 := sq_change diam hm y
  have h5 := mul_le_mul_of_nonneg_left (slope_pair diam x y z b c) he
  unfold slope at h1 h2 h5
  rw [dist_comm v u,dist_comm z u] at h2
  rw [dist_comm z x] at h5
  linarith only [h1,h2,h5,mul_le_mul_of_nonneg_left h3 hc,mul_le_mul_of_nonneg_left h4 hc,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hb' 2) (sq_nonneg D),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hc' 2) (sq_nonneg D),
    mul_le_mul_of_nonneg_right hc' (mul_nonneg he (sq_nonneg D))]

def separation (D : ℝ) (x z : I × M) :=
  dist x.2 z.2 ^ 2 + D^2*((x.1:ℝ)-z.1)^2

lemma allowance (x z : I × M) (_hs : 0 ≤ s) (hs' : s ≤ 1/8) (he : 0 ≤ e)
    (ha : 24*e ≤ a) :
    (1+3*e)*((1+8*s)*separation D x z+a*s*D^2) +
      e*(D^2*((x.1:ℝ)-z.1)^2) + 6*e^2*D^2 + 4*(e*(a*D/100))*D ≤
      (1+8*(s+e))*separation D x z + a*(s+e)*D^2 := by
  have hδ : 0 ≤ separation D x z := by unfold separation; positivity
  have h1 := mul_nonneg (mul_nonneg he (show 0 ≤ 4-24*s by linarith)) hδ
  have h2 := mul_nonneg (mul_nonneg he (show 0 ≤ 1/2-3*s by linarith))
    (mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg D))
  have h3 : e*(D^2*((x.1:ℝ)-z.1)^2) ≤ e*separation D x z :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) he
  linarith only [h1,h2,h3,mul_nonneg (sq_nonneg e) (sq_nonneg D),mul_le_mul_of_nonneg_right ha (mul_nonneg he (sq_nonneg D))]

def Good (D : ℝ) (y : M) (S : Finset (I × M)) (a s : ℝ) (f : I × M → M) : Prop :=
  ∀ x ∈ S,
    dist (f x) x.2 ≤ (s*x.1)*D ∧
    (∀ z, dist (f x) z ^ 2 ≤ dist x.2 z ^ 2 +
      (s*x.1) * slope x.2 y z + 2*(s*x.1)^2*D^2 + a*s*D^2) ∧
    (∀ z ∈ S, dist (f x) (f z) ^ 2 ≤ (1+8*s)*separation D x z + a*s*D^2)

include diam in
lemma advance {S : Finset (I × M)} {f g : I × M → M}
    (h : Good D y S a s f) (step : ∀ x ∈ S, Step C y (f x) (g x) (e*x.1) (e*(a*D/100)))
    (hs : 0 ≤ s) (hs' : s ≤ 1/8) (he : 0 ≤ e) (ha : 24*e ≤ a) :
    Good D y S a (s+e) g := by
  intro x hx
  have hh := step x hx
  obtain ⟨h1,h3,h4⟩ := h x hx
  have hb := mul_nonneg he x.1.property.1
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hh.bound diam hb,h1,dist_triangle (g x) (f x) x.2]
  · intro z
    have h5 := hh.one diam hb z
    have h6 := h3 z
    unfold slope at h5 h6 ⊢
    linarith only [h5,h6,mul_le_mul_of_nonneg_left (sq_change diam h1 y) hb,
      mul_le_mul_of_nonneg_left (sq_change diam h1 z) hb,
      mul_nonneg (mul_nonneg (show 0 ≤ a by linarith) he) (sq_nonneg D),
      mul_nonneg (sq_nonneg (e*(x.1:ℝ))) (sq_nonneg D)]
  · intro z hz
    refine (scaled_pair diam hh (step z hz) he).trans ?_
    refine le_trans ?_ (allowance (D := D) x z hs hs' he ha)
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h4 z hz)
      (by linarith only [he])) le_rfl) le_rfl) le_rfl

theorem closed_good (D : ℝ) (y : M) (S : Finset (I × M)) (a : ℝ) :
    IsClosed {p : ℝ × (I × M → M) | Good D y S a p.1 p.2} := by
  simp only [Good, setOf_forall, setOf_and]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · apply isClosed_le <;> fun_prop
  · refine isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop
  · refine isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop

include diam in
theorem can_step (C : ∀ x : M, ComparisonAt x n) (y : M) (S : Finset (I × M))
    (f : I × M → M) {b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ e : ℝ, 0 < e ∧ e ≤ b ∧ ∃ g : I × M → M, ∀ x ∈ S, Step C y (f x) (g x) (e*x.1) (e*(a*D/100)) := by
  classical
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ x ∈ (S : Set (I × M)),
      ∃ u, Step C y (f x) u (e*x.1) (e*(a*D/100)) := by
    refine (eventually_all_finite S.finite_toSet).mpr fun x _ => ?_
    exact step_eventually diam C y (f x) ha _ x.1.property.1
  have em : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ b :=
    (eventually_mem_nhdsWithin).and
      ((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le)
  obtain ⟨e, ⟨he,he'⟩, hs⟩ := (em.and ev).exists
  have hchoose (x : I × M) : ∃ u, x ∈ S → Step C y (f x) u (e*x.1) (e*(a*D/100)) := by
    by_cases hx : x ∈ S
    · obtain ⟨u,hu⟩ := hs x hx
      exact ⟨u, fun _ => hu⟩
    · exact ⟨y, fun h => (hx h).elim⟩
  choose g hg using hchoose
  exact ⟨e, he, he', g, hg⟩

variable [CompactSpace M]

include diam in
theorem finite_motion (C : ∀ x : M, ComparisonAt x n) (y : M) (S : Finset (I × M))
    {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (ht' : t ≤ 1/8) :
    ∃ f, Good D y S a t f := by
  let B := (Icc 0 t ×ˢ (univ : Set (I × M → M))) ∩
    {p : ℝ × (I × M → M) | Good D y S a p.1 p.2}
  have hB : IsCompact B :=
    (isCompact_Icc.prod isCompact_univ).inter_right (closed_good D y S a)
  have hn : B.Nonempty := by
    refine ⟨(0,Prod.snd), ⟨⟨le_rfl, ht⟩, trivial⟩, ?_⟩
    simp [Good, separation, mul_nonneg (sq_nonneg _) (sq_nonneg _)]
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


structure Bounds (D : ℝ) (y : M) (t : ℝ) (f : I × M → M) : Prop where
  near : ∀ x, dist (f x) x.2 ≤ (t*x.1)*D
  test : ∀ x z, dist (f x) z ^ 2 ≤ dist x.2 z ^ 2 +
    (t*x.1) * slope x.2 y z + 2*(t*x.1)^2*D^2
  lipsq : ∀ x z, dist (f x) (f z) ^ 2 ≤ (1+8*t)*separation D x z

include diam in
theorem all_motion (C : ∀ x : M, ComparisonAt x n) (y : M)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/8) :
    ∃ f, Bounds D y t f := by
  classical
  let J := Finset (I × M) × {a : ℝ // 0 < a}
  let A : J → Set (I × M → M) := fun p => {f | Good D y p.1 p.2.val t f}
  haveI : Nonempty J := ⟨(∅, ⟨1,zero_lt_one⟩)⟩
  have hdir : Directed (· ⊇ ·) A := by
    rintro ⟨S,⟨a,ha⟩⟩ ⟨U,⟨b,hb⟩⟩
    have sub (V : Finset (I × M)) (hV : V ⊆ S ∪ U) (c : ℝ) (h : min a b ≤ c)
        (f : I × M → M) (hf : Good D y (S ∪ U) (min a b) t f) :
        Good D y V c t f := by
      intro x hx
      obtain ⟨h1,h2,h4⟩ := hf x (hV hx)
      refine ⟨h1,fun z => (h2 z).trans ?_,fun z hz => (h4 z (hV hz)).trans ?_⟩ <;>
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h ht) (sq_nonneg D))
    exact ⟨(S ∪ U, ⟨min a b, lt_min ha hb⟩),
      fun f hf => sub S Finset.subset_union_left _ (min_le_left a b) f hf,
      fun f hf => sub U Finset.subset_union_right _ (min_le_right a b) f hf⟩
  have hne : ∀ p, (A p).Nonempty :=
    fun p => finite_motion diam C y p.1 p.2.property ht ht'
  have hcl : ∀ p, IsClosed (A p) := fun p =>
    (closed_good D y p.1 p.2.val).preimage
      (show Continuous (fun f : I × M → M => (t,f)) from continuous_const.prodMk continuous_id)
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hdir hne (fun p => (hcl p).isCompact) hcl
  have hg (S : Finset (I × M)) {a : ℝ} (ha : 0 < a) : Good D y S a t f :=
    mem_iInter.mp hf (S,⟨a,ha⟩)
  have h₀ (x : I × M) := hg {x} zero_lt_one x (by simp)
  refine ⟨f, fun x => (h₀ x).1, ?_, ?_⟩
  · intro x z
    exact limit_slack (t := t) (D := D) fun a ha => (hg {x} ha x (by simp)).2.1 z
  intro x z
  have h (a : ℝ) (ha : 0 < a) := (hg {x,z} ha x (by simp)).2.2 z (by simp)
  exact limit_slack h

omit [CompactSpace M] in
theorem Bounds.continuous {t : ℝ} {f : I × M → M} (h : Bounds D y t f) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun z => Real.sqrt ((1+8*t)*separation D z x)) := by
    unfold separation
    fun_prop
  have ht : Tendsto (fun z => Real.sqrt ((1+8*t)*separation D z x)) (𝓝 x) (𝓝 0) := by
    simpa [ContinuousAt,separation] using hc.continuousAt (x := x)
  exact squeeze_zero (fun z => dist_nonneg) (fun z => Real.le_sqrt_of_sq_le (h.lipsq z x)) ht

omit [CompactSpace M] in
theorem Bounds.initial {t : ℝ} {f : I × M → M} (h : Bounds D y t f) (x : M) :
    f (0,x) = x := by
  apply dist_eq_zero.mp
  refine le_antisymm ?_ dist_nonneg
  simpa using h.near (0,x)

end Betti.Motion.Family
