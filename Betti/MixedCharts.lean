import Betti.MixedPrism
import Betti.MixedTrial
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.Compact

open Set Metric Filter
open scoped Topology unitInterval
noncomputable section
namespace Betti
universe u

variable {M X K : Type u} [MetricSpace M] [TopologicalSpace X] [Field K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A constant map factors through a totally disconnected singleton. -/
theorem induced_const (K : Type u) [Field K] (X : Type u) [TopologicalSpace X]
    (p : M) : induced K (ContinuousMap.const X p) = 0 := by
  let Z := ({p} : Set M)
  letI : Subsingleton Z := ⟨fun a b => Subtype.ext (Eq.trans (show a.val = p from a.property)
    (Eq.symm (show b.val = p from b.property)))⟩
  let u : C(X,Z) := ContinuousMap.const X ⟨p,rfl⟩
  haveI : Subsingleton (H₂ K Z) := H₂_trivial K
  have he : ContinuousMap.const X p = (incl Z).comp u := rfl
  apply LinearMap.ext
  intro x
  rw [he, induced_comp, Subsingleton.elim (induced K u x) 0, map_zero, LinearMap.zero_apply]

/-- One patch with room for a smaller ball and a correction supported
away from the edge of the chart. -/
structure Patch (E : Type*) [NormedAddCommGroup E] (p : M) where
  chart : OpenPartialHomeomorph M E
  r : ℝ
  R : ℝ
  pos : 0 < r
  source : closedBall p (3*r) ⊆ chart.source
  target : closedBall (chart p) R ⊆ chart.target
  image : MapsTo chart (closedBall p (3*r)) (closedBall (chart p) R)

theorem exists_patch (E : Type*) [NormedAddCommGroup E] [ChartedSpace E M] (p : M) :
    Nonempty (Patch E p) := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  obtain ⟨R,hR,hR'⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hp))
  have hn : e.source ∩ e ⁻¹' closedBall (e p) R ∈ 𝓝 p := inter_mem
    (e.open_source.mem_nhds hp) ((e.continuousAt hp).preimage_mem_nhds (closedBall_mem_nhds _ hR))
  obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hn
  have hh : closedBall p (3*(s/3)) ⊆ e.source ∩ e ⁻¹' closedBall (e p) R := by
    rwa [show 3*(s/3) = s by ring]
  exact ⟨⟨e,s/3,R,by linarith,fun _ h => (hh h).1,hR',fun _ h => (hh h).2⟩⟩

namespace Patch
variable {p : M} (P : Patch E p)

omit [NormedSpace ℝ E] in
theorem point : p ∈ closedBall p (3*P.r) := mem_closedBall_self (by linarith [P.pos])

omit [NormedSpace ℝ E] in
theorem inside {x : M} (h : dist x p ≤ 2 * P.r) : x ∈ closedBall p (3*P.r) :=
  mem_closedBall.mpr (by linarith [P.pos])

theorem image_segment {x y : M} (hx : x ∈ closedBall p (3*P.r))
    (hy : y ∈ closedBall p (3*P.r)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t) • P.chart x + t • P.chart y ∈ closedBall (P.chart p) P.R :=
  convex_closedBall _ _ (P.image hx) (P.image hy) (sub_nonneg.mpr ht') ht (by ring)

theorem inclusion_contracts :
    ContinuousMap.Homotopic (incl (ball p P.r)) (ContinuousMap.const _ p) := by
  let Z := ball p P.r
  let B : I × Z → E := fun a =>
    (1 - (a.1:ℝ)) • P.chart a.2.val + (a.1:ℝ) • P.chart p
  have hz (x : Z) : x.val ∈ closedBall p (3 * P.r) :=
    mem_closedBall.mpr (by linarith [mem_ball.mp x.property, P.pos])
  have hc : Continuous (fun a : I × Z => P.chart a.2.val) :=
    P.chart.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_snd)
      (fun a => P.source (hz a.2))
  have hB : Continuous B :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hc).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hH : Continuous (P.chart.symm ∘ B) :=
    P.chart.symm.continuousOn.comp_continuous hB fun a =>
      P.target (P.image_segment (hz a.2) P.point a.1.property.1 a.1.property.2)
  refine ⟨⟨⟨_,hH⟩, ?_, ?_⟩⟩
  · intro x
    change P.chart.symm (B (0,x)) = x.val
    simp [B, P.chart.left_inv (P.source (hz x))]
  · intro x
    change P.chart.symm (B (1,x)) = p
    simp [B, P.chart.left_inv (P.source P.point)]

end Patch

/-- In degree two a sufficiently small metric ball maps to zero in the
ambient space. No geodesic convexity of the metric ball is required. -/
theorem Wplus_zero {n : ℕ} [ChartedSpace (Tangent n) M]
    (proj : H₂ K M →ₗ[K] Space n K) (p : M) : Wplus proj p 0 = ⊥ := by
  obtain ⟨P⟩ := exists_patch (Tangent n) p
  obtain ⟨H⟩ := P.inclusion_contracts
  apply bot_unique
  refine (iInf₂_le P.r P.pos).trans ?_
  unfold W imageIn
  rw [induced_homotopy K H, induced_const]
  simp

/-- Correctability on a set allows arbitrarily small perturbations of the
identity to be made exact on that set, keeping every previous fixed point. -/
def CanFix (A : Set M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f : C(M,M), (∀ x, dist (f x) x < δ) →
    ∃ g : C(M,M), f.Homotopic g ∧ (∀ x, dist (g x) x < ε) ∧
      (∀ x ∈ A, g x = x) ∧ (∀ x, f x = x → g x = x)

theorem CanFix.union {A B : Set M} (hA : CanFix A) (hB : CanFix B) : CanFix (A ∪ B) := by
  intro ε hε
  obtain ⟨δ,hδ,hB'⟩ := hB _ hε
  obtain ⟨r,hr,hA'⟩ := hA _ hδ
  refine ⟨r,hr,?_⟩
  intro f hf
  obtain ⟨g,hfg,hg,hga,hfix⟩ := hA' f hf
  obtain ⟨h,hgh,hh,hhb,hfix'⟩ := hB' g hg
  exact ⟨h,hfg.trans hgh,hh,fun x hx =>
    hx.elim (fun h => hfix' x (hga x h)) (hhb x),fun x h => hfix' x (hfix x h)⟩

theorem CanFix.finite (A : M → Set M) (h : ∀ x, CanFix (A x)) (S : Finset M) :
    CanFix (⋃ x ∈ S, A x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    intro ε hε
    exact ⟨ε,hε,fun f hf => ⟨f,ContinuousMap.Homotopic.refl _,hf,
      fun _ h => h.elim,fun _ h => h⟩⟩
  | insert a S _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a).union ih

namespace Patch
variable {p : M} (P : Patch E p)

omit [NormedSpace ℝ E] in
def weight (x : M) := min 1 (2 - dist x p / P.r)

omit [NormedSpace ℝ E] in
theorem weight_mem {x : M} (h : dist x p ≤ 2*P.r) :
    0 ≤ P.weight x ∧ P.weight x ≤ 1 :=
  ⟨le_min zero_le_one (sub_nonneg.mpr ((div_le_iff₀ P.pos).mpr h)), min_le_left _ _⟩

omit [NormedSpace ℝ E] in
theorem weight_one {x : M} (h : x ∈ ball p P.r) : P.weight x = 1 := by
  unfold weight
  have he : dist x p / P.r < 1 := (div_lt_one P.pos).mpr (mem_ball.mp h)
  exact min_eq_left (by linarith)

omit [NormedSpace ℝ E] in
theorem weight_zero {x : M} (h : dist x p = 2*P.r) : P.weight x = 0 := by
  rw [weight, h, mul_div_cancel_right₀ _ P.pos.ne', sub_self, min_eq_right zero_le_one]

omit [NormedSpace ℝ E] in
theorem both {f : C(M,M)} (hf : ∀ x, dist (f x) x < P.r)
    {x : M} (hx : dist x p ≤ 2*P.r) : f x ∈ closedBall p (3*P.r) :=
  mem_closedBall.mpr (by linarith only [dist_triangle (f x) x p,hf x,hx])

def interp (f : C(M,M)) (a : I × M) : E :=
  (1 - (a.1:ℝ) * P.weight a.2) • P.chart (f a.2) +
    ((a.1:ℝ) * P.weight a.2) • P.chart a.2

def slide (f : C(M,M)) (a : I × M) : M :=
  if dist a.2 p ≤ 2*P.r then P.chart.symm (P.interp f a) else f a.2

theorem interp_mem {f : C(M,M)} (hf : ∀ x, dist (f x) x < P.r)
    (a : I × M) (ha : dist a.2 p ≤ 2*P.r) :
    P.interp f a ∈ closedBall (P.chart p) P.R :=
  P.image_segment (P.both hf ha) (P.inside ha)
    (mul_nonneg a.1.property.1 (P.weight_mem ha).1)
    (mul_le_one₀ a.1.property.2 (P.weight_mem ha).1 (P.weight_mem ha).2)

theorem slide_cont {f : C(M,M)} (hf : ∀ x, dist (f x) x < P.r) :
    Continuous (P.slide f) := by
  have hc : Continuous (fun a : I × M => dist a.2 p) := continuous_snd.dist continuous_const
  refine continuous_if_le hc continuous_const ?_ (f.continuous.comp continuous_snd).continuousOn ?_
  · intro a ha
    change dist a.2 p ≤ 2*P.r at ha
    apply ContinuousAt.continuousWithinAt
    have hv : ContinuousAt (fun b : I × M => P.chart b.2) a :=
      (P.chart.continuousAt (P.source (P.inside ha))).comp continuous_snd.continuousAt
    have hw : ContinuousAt (fun b : I × M => P.chart (f b.2)) a :=
      (P.chart.continuousAt (P.source (P.both hf ha))).comp (f := fun b : I × M => f b.2)
        (f.continuous.comp continuous_snd).continuousAt
    have ht : ContinuousAt (fun b : I × M => (b.1:ℝ) * P.weight b.2) a := by
      unfold weight
      fun_prop
    have hb : ContinuousAt (P.interp f) a :=
      ((continuousAt_const.sub ht).smul hw).add (ht.smul hv)
    exact (P.chart.continuousAt_symm (P.target (P.interp_mem hf a ha))).comp hb
  · intro a h
    simp [interp, P.weight_zero h, P.chart.left_inv (P.source (P.both hf h.le))]

theorem slide_zero {f : C(M,M)} (hf : ∀ x, dist (f x) x < P.r) (x : M) :
    P.slide f (0,x) = f x := by
  by_cases hx : dist x p ≤ 2*P.r
  · simp [slide, interp, hx, P.chart.left_inv (P.source (P.both hf hx))]
  · simp [slide, hx]

theorem slide_one {f : C(M,M)} {x : M} (hx : x ∈ ball p P.r) :
    P.slide f (1,x) = x := by
  have hm : dist x p ≤ 2*P.r := by linarith [mem_ball.mp hx,P.pos]
  simp [slide, interp, hm, P.weight_one hx, P.chart.left_inv (P.source (P.inside hm))]

theorem slide_fixed {f : C(M,M)} {x : M} (hx : f x = x) :
    P.slide f (1,x) = x := by
  by_cases hm : dist x p ≤ 2*P.r
  · simp [slide, interp, hm, hx, ← add_smul, P.chart.left_inv (P.source (P.inside hm))]
  · simp [slide, hm, hx]

theorem interp_dist {f : C(M,M)} {x : M} (hx : dist x p ≤ 2*P.r) :
    dist (P.interp f (1,x)) (P.chart x) ≤ dist (P.chart (f x)) (P.chart x) := by
  have he : P.interp f (1,x) - P.chart x =
      (1 - P.weight x) • (P.chart (f x) - P.chart x) := by
    simp only [interp, show ((1 : I) : ℝ) = 1 from rfl, one_mul, sub_smul, one_smul, smul_sub]
    abel
  rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (P.weight_mem hx).2),
    dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (P.weight_mem hx).1)

theorem canFix [CompactSpace M] [ProperSpace E] : CanFix (ball p P.r) := by
  intro ε hε
  have hc : UniformContinuousOn P.chart.symm (closedBall (P.chart p) P.R) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (P.chart.symm.continuousOn.mono P.target)
  obtain ⟨η,hη,hout⟩ := Metric.uniformContinuousOn_iff.mp hc _ hε
  have hc' : UniformContinuousOn P.chart (closedBall p (3*P.r)) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (P.chart.continuousOn.mono P.source)
  obtain ⟨δ,hδ,hin⟩ := Metric.uniformContinuousOn_iff.mp hc' _ hη
  refine ⟨min P.r (min ε δ), lt_min P.pos (lt_min hε hδ), ?_⟩
  intro f hf
  have hnear (x : M) := (lt_min_iff.mp (hf x)).1
  have hsmall (x : M) := lt_min_iff.mp (lt_min_iff.mp (hf x)).2
  let g : C(M,M) := ⟨fun x => P.slide f (1,x),
    (P.slide_cont hnear).comp (continuous_const.prodMk continuous_id)⟩
  have hh : f.Homotopic g :=
    ⟨⟨⟨_,P.slide_cont hnear⟩, P.slide_zero hnear, fun _ => rfl⟩⟩
  refine ⟨g,hh,?_,fun _ hx => P.slide_one hx,fun _ hx => P.slide_fixed hx⟩
  intro x
  change dist (P.slide f (1,x)) x < ε
  by_cases hm : dist x p ≤ 2*P.r
  · have hη' := hin _ (P.both hnear hm) _ (P.inside hm) (hsmall x).2
    have he := hout _ (P.interp_mem hnear (1,x) hm) _ (P.image (P.inside hm))
      ((P.interp_dist hm).trans_lt hη')
    rw [P.chart.left_inv (P.source (P.inside hm))] at he
    simpa only [slide, if_pos hm] using he
  · simpa only [slide, if_neg hm] using (hsmall x).1

end Patch

/-- On a compact charted space, every uniformly small self-map is homotopic
to the identity. Correct the map on finitely many patches in sequence. The
input tolerance for each patch includes all tolerances needed afterwards. -/
theorem small_homotopy (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [ChartedSpace E M] [CompactSpace M] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : C(M,M), (∀ x, dist (f x) x < δ) →
      f.Homotopic (ContinuousMap.id M) := by
  let P := fun p : M => Classical.choice (exists_patch E p)
  let U := fun p : M => ball p (P p).r
  obtain ⟨S,_,hs⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => ball_mem_nhds x (P x).pos
  have hf := CanFix.finite U (fun x => (P x).canFix) S
  obtain ⟨δ,hδ,hδ'⟩ := hf 1 zero_lt_one
  refine ⟨δ,hδ,?_⟩
  intro f h
  obtain ⟨g,hfg,_,hg,_⟩ := hδ' f h
  have he : g = ContinuousMap.id M := ContinuousMap.ext fun x => hg x (hs (Set.mem_univ x))
  rwa [← he]

theorem stableAction_of_charts {n : ℕ} [ChartedSpace (Tangent n) M] [CompactSpace M]
    (proj : H₂ K M →ₗ[K] Space n K) : Tree.StableAction proj := by
  obtain ⟨δ,hδ,h⟩ := small_homotopy (M := M) (Tangent n)
  refine ⟨δ,hδ,?_⟩
  intro f hf v
  obtain ⟨H⟩ := h f hf
  rw [induced_homotopy K H, induced_id]

theorem Tree.variation_from_charts {n : ℕ} [ChartedSpace (Tangent n) M] [CompactSpace M]
    [Nonempty M] (T : Tree n M) (C : ∀ x : M, ComparisonAt x n)
    (proj : H₂ K M →ₗ[K] Space n K) (hmin : T.Minimal proj) : T.Variation :=
  T.variation_of_minimal C proj hmin (stableAction_of_charts proj)

end Betti
