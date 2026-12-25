import Betti.MotionFamily
import Betti.MixedPrism
import Betti.Window

/-!
# Support restriction on a critical-point-free annulus

The hinge comparison gives short continuous motions away from each test point.
A cutoff in their time variables makes them decrease the distance to the pole
where the point witnesses noncriticality, and fix the other points. A finite
composition decreases distance uniformly on the compact annulus. Homotopy
invariance makes its induced homology map the identity.
-/
noncomputable section
open Set Metric
open scoped Topology unitInterval

universe u
namespace Betti
namespace Motion.Family
variable {M K : Type u} [MetricSpace M] [Field K] {D : ℝ} {x y p : M} {n : ℕ}

def speed (D : ℝ) (p y x : M) : I :=
  ⟨min 1 (max 0 (-slope x y p / D^2)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma continuous_speed (D : ℝ) (p y : M) : Continuous (speed D p y) := by
  unfold speed slope
  fun_prop

lemma Bounds.decreases {f : I × M → M} (h : Bounds D y (1/8) f) (hD : 0 < D)
    (p x : M) :
    dist (f (speed D p y x, x)) p < dist x p ∨
      (f (speed D p y x, x) = x ∧ 0 ≤ slope x y p) := by
  rcases lt_or_ge (slope x y p) 0 with neg|nonneg
  · left
    have ht : 0 < (speed D p y x : ℝ) := lt_min zero_lt_one
      (lt_max_of_lt_right (div_pos (neg_pos.mpr neg) (by positivity)))
    have hb : (speed D p y x : ℝ) * D^2 ≤ -slope x y p := by
      apply (le_div_iff₀ (by positivity : 0 < D^2)).mp
      simp only [speed, max_eq_right (div_pos (neg_pos.mpr neg)
          (show 0 < D^2 by positivity)).le, min_le_right]
    have hs := h.test (speed D p y x, x) p
    dsimp only at hs
    apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
    linarith only [hs, mul_le_mul_of_nonneg_left hb ht.le,
      mul_neg_of_pos_of_neg ht neg]
  · right
    have hz : speed D p y x = 0 := by
      apply Subtype.ext
      change min 1 (max 0 (-slope x y p / D^2)) = (0:ℝ)
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nonneg)
        (sq_nonneg _)), min_eq_right zero_le_one]
    exact ⟨by rw [hz,h.initial], nonneg⟩

variable [CompactSpace M] (K) (c : HingeComparison n M)
include c

theorem one_test (p y : M) :
    ∃ g : C(M,M), (∀ a, induced K g a = a) ∧
      ∀ x, dist (g x) p < dist x p ∨ (g x = x ∧ 0 ≤ slope x y p) := by
  let D := diam (univ : Set M) + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos diam_nonneg zero_lt_one
  have hd (x z : M) : dist x z ≤ D :=
    (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ z)).trans
      (le_add_of_nonneg_right zero_le_one)
  obtain ⟨f,h⟩ := all_motion hd (fun x => (c x).some) y (by norm_num : (0:ℝ) ≤ 1/8) le_rfl
  have hc := continuous_speed D p y
  let g : C(M,M) := ⟨fun x => f (speed D p y x,x), h.continuous.comp (hc.prodMk continuous_id)⟩
  have hc' : Continuous (fun x : I × M => x.1 * speed D p y x.2) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (hc.comp continuous_snd))
  let H : (ContinuousMap.id M).Homotopy g :=
    { toFun := fun x => f (x.1 * speed D p y x.2, x.2)
      continuous_toFun := h.continuous.comp
        (hc'.prodMk continuous_snd)
      map_zero_left := fun x => by simp [h.initial]
      map_one_left := fun x => by simp [g] }
  exact ⟨g, fun a => by rw [← induced_homotopy K H, induced_id], h.decreases hD p⟩

theorem finite_tests (p : M) (S : Finset M) :
    ∃ g : C(M,M), (∀ a, induced K g a = a) ∧
      ∀ x, dist (g x) p < dist x p ∨ (g x = x ∧ ∀ y ∈ S, 0 ≤ slope x y p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨ContinuousMap.id M, induced_id K, fun x => Or.inr ⟨rfl,by simp⟩⟩
  | @insert y S _ ih =>
    obtain ⟨g,hg,dg⟩ := ih
    obtain ⟨f,hf,df⟩ := one_test K c p y
    refine ⟨f.comp g, fun a => by rw [induced_comp,hf,hg], fun x => ?_⟩
    rw [ContinuousMap.comp_apply]
    rcases dg x with h|⟨h,hs⟩
    · left
      rcases df (g x) with h'|⟨h',_⟩
      · exact h'.trans h
      · rwa [h']
    rw [h]
    rcases df x with h'|⟨h',hy⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h',by simpa using And.intro hy hs⟩

theorem compact_drop (p : M) (A : Set M) (hA : IsCompact A)
    (hpos : ∀ x ∈ A, 0 < dist x p)
    (hfree : ∀ x ∈ A, ¬ IsDistanceCritical p x) :
    ∃ g : C(M,M), (∀ a, induced K g a = a) ∧ (∀ x, dist (g x) p ≤ dist x p) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, δ ≤ dist x p - dist (g x) p := by
  let U (y : M) := {x | slope x y p < 0}
  have ho (y : M) : IsOpen (U y) := by
    unfold U slope
    apply isOpen_lt <;> fun_prop
  have hu : A ⊆ ⋃ y, U y := by
    intro x hx
    by_contra h
    apply hfree x hx
    refine ⟨hpos x hx, fun y => ?_⟩
    have h' : 0 ≤ slope x y p := not_lt.mp (fun hy => h (mem_iUnion.mpr ⟨y,hy⟩))
    unfold slope at h'
    rw [dist_comm p x]
    linarith only [h']
  obtain ⟨S,hS⟩ := hA.elim_finite_subcover U ho hu
  obtain ⟨g,hg,dg⟩ := finite_tests K c p S
  refine ⟨g,hg,fun x => ?_,?_⟩
  · rcases dg x with h|⟨h,_⟩
    · exact h.le
    · rw [h]
  have strict (x : M) (hx : x ∈ A) : 0 < dist x p - dist (g x) p := by
    apply sub_pos.mpr
    rcases dg x with h|⟨_,h⟩
    · exact h
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨hy',hy''⟩ := mem_iUnion.mp hy
    exact (not_lt_of_ge (h y hy') hy'').elim
  rcases A.eq_empty_or_nonempty with h|h
  · exact ⟨1,zero_lt_one,by simp [h]⟩
  have hc : Continuous (fun x => dist x p - dist (g x) p) := by fun_prop
  obtain ⟨x,hx,hmin⟩ := hA.exists_isMinOn h hc.continuousOn
  exact ⟨_,strict x hx,fun _ hz => hmin hz⟩

end Motion.Family

variable {M K : Type u} [MetricSpace M] [Field K] {n : ℕ}

theorem annulusRestriction_of_hinge [CompactSpace M] (c : HingeComparison n M)
    (proj : H₂ K M →ₗ[K] Space n K) : AnnulusRestriction proj := by
  intro p r s hr hrs h
  let A := {x | r ≤ dist x p ∧ dist x p ≤ s}
  have hA : IsCompact A := by
    apply IsClosed.isCompact
    simp only [A, setOf_and]
    apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  obtain ⟨g,hg,dg,δ,hδ,hdrop⟩ := Motion.Family.compact_drop K c p A hA
    (fun x hx => hr.trans_le hx.1) (fun x hx hf => h x hf hx.1 hx.2)
  have hpush (k : ℕ) : W proj p s ≤ W proj p (max r (s - k*δ)) := by
    induction k with
    | zero => simp [max_eq_right hrs]
    | succ k ih =>
      refine ih.trans (imageIn_push proj g ?_ (fun a => by rw [hg]))
      intro x hx
      rw [mem_ball] at hx ⊢
      by_cases hl : dist x p < r
      · exact (dg x).trans_lt (lt_max_of_lt_left hl)
      have hu : dist x p < s - k*δ := (lt_max_iff.mp hx).resolve_left hl
      have hm : x ∈ A := ⟨le_of_not_gt hl, by
        linarith only [hu, mul_nonneg (Nat.cast_nonneg k) hδ.le]⟩
      apply lt_max_of_lt_right
      rw [Nat.cast_succ]
      linarith only [hu,hdrop x hm]
  obtain ⟨k,hk⟩ := exists_nat_gt ((s-r)/δ)
  have ht := hpush k
  rw [max_eq_left (by linarith only [(div_lt_iff₀ hδ).mp hk] : s - k*δ ≤ r)] at ht
  exact ht.trans (W_le_plus proj p r)

end Betti
