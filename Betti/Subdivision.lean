import Betti.SubdivisionChain
import Betti.SubdivisionMetric
import Betti.CoverRows

/-! # Every degree-two singular homology class admits a small representative

We subdivide each simplex into four signed triangles. At a common level of
iteration every triangle lies in a single member of the cover. The chain
homotopy ensures that a cycle remains homologous to the original cycle.
-/
open CategoryTheory Set Metric Filter
noncomputable section
namespace Betti.Subdiv
open Prism Cech
universe u
variable (K : Type u) [Field K] {M : Type u} [MetricSpace M] {s : Finset M} {U : M → Set M}

lemma in_range (σ : Sing (setsUnion s U) 2) (i : s)
    (h : ∀ x, (View _ 2 σ x).val ∈ U i) :
    unitChain K σ ∈ LinearMap.range (aug K s U 2) := by
  classical
  let f : C(Δ 2,U i) := ⟨fun x => ⟨(View _ 2 σ x).val,h x⟩,
    (continuous_subtype_val.comp (View _ 2 σ).continuous).subtype_mk _⟩
  let τ := (View (U i) 2).symm f
  have he : applyMap (emb (intoUnion U i.property)) τ = σ := by
    apply (View _ 2).injective
    apply ContinuousMap.ext
    intro x
    rw [view_map]
    unfold τ
    rw [Equiv.apply_symm_apply]
    rfl
  let c : L0 K s U 2 := Pi.single i (unitChain K τ)
  refine ⟨c,?_⟩
  rw [aug_apply,Finset.sum_eq_single i]
  · rw [show c i = unitChain K τ from Pi.single_eq_same _ _]
    have hh : mapC K 2 (emb (intoUnion U i.property)) (unitChain K τ) =
        unitChain K (applyMap (emb (intoUnion U i.property)) τ) :=
      congrArg (fun F => F.hom (1:K)) (gen_f K (emb (intoUnion U i.property)) τ)
    rw [hh,he]
  · intro j _ hji
    rw [show c j = 0 by exact Pi.single_eq_of_ne hji _,map_zero]
  · simp

def covered (σ : Sing (setsUnion s U) 2) (r : ℝ) : Prop :=
  ∀ x : Δ 2, ∃ i : s, ∀ y, dist y x ≤ r → (View _ 2 σ y).val ∈ U i

lemma shrink {σ : Sing (setsUnion s U) 2} {r : ℝ} (h : covered σ (r * (1/2)))
    (a b c : Δ 2) (hd : ∀ x y, dist (side a b c x) (side a b c y) ≤ dist x y / 2) :
    covered (tri a b c σ) r := by
  intro x
  obtain ⟨i,hi⟩ := h (side a b c x)
  refine ⟨i,fun y hy => ?_⟩
  rw [tri,view_restrict]
  exact hi (side a b c y) (by linarith [hd y x])

lemma small_refine (n : ℕ) (σ : Sing (setsUnion s U) 2)
    (h : covered σ ((1/2)^n)) :
    refineN K n (unitChain K σ) ∈ LinearMap.range (aug K s U 2) := by
  induction n generalizing σ with
  | zero =>
    rw [pow_zero] at h
    obtain ⟨i,hi⟩ := h A
    exact in_range K σ i fun y => hi y (diameter _ _)
  | succ n ih =>
    rw [pow_succ] at h
    rw [refineN,LinearMap.comp_apply,subdiv_unit,map_sub,map_add,map_add]
    apply Submodule.sub_mem
    · apply Submodule.add_mem
      · apply Submodule.add_mem
        · exact ih _ (shrink h A D E (by simp only [corner0]; exact mid_dist _))
        · exact ih _ (shrink h D B F (by simp only [corner1]; exact mid_dist _))
      · exact ih _ (shrink h E F C (by simp only [corner2]; exact mid_dist _))
    · exact ih _ (shrink h D E F middle_dist)

lemma eventually_small (o : ∀ i, IsOpen (U i)) (σ : Sing (setsUnion s U) 2) :
    ∀ᶠ n in atTop, refineN K n (unitChain K σ) ∈ LinearMap.range (aug K s U 2) := by
  letI := compact
  let W : s → Set (Δ 2) := fun i => {x | (View _ 2 σ x).val ∈ U i}
  have ho (i : s) : IsOpen (W i) :=
    (o i).preimage (continuous_subtype_val.comp (View _ 2 σ).continuous)
  have hc : univ ⊆ ⋃ i, W i := by
    intro x _
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (View _ 2 σ x).property
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
  apply small_refine K n σ
  intro x
  obtain ⟨i,hi⟩ := h x (mem_univ x)
  exact ⟨i,fun _ hy => hi (Metric.mem_ball.mpr (hy.trans_lt hn))⟩

def eventuallySmall (s : Finset M) (U : M → Set M) :
    Submodule K (Cech.C K 2 (setsUnion s U)) where
  carrier := {x | ∀ᶠ n in atTop, refineN K n x ∈ LinearMap.range (aug K s U 2)}
  zero_mem' := Eventually.of_forall fun n => by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun n h => by rw [map_add]; exact Submodule.add_mem _ h.1 h.2
  smul_mem' := by
    intro t x hx
    exact Eventually.mono hx fun n h => by rw [map_smul]; exact Submodule.smul_mem _ _ h

end Betti.Subdiv

namespace Betti.Cech
open Prism Subdiv
universe u

theorem smallChains (K M : Type u) [Field K] [MetricSpace M] : SmallChains K M := by
  intro s U o z
  obtain ⟨x,hx,hc⟩ := representative K z
  have h : ∀ᶠ n in atTop, refineN K n x ∈ LinearMap.range (aug K s U 2) :=
    unitChain_all K LinearMap.id (eventuallySmall K s U)
      (fun σ => eventually_small K o σ) x
  obtain ⟨n,c,hc'⟩ := h.exists
  obtain ⟨hz,he⟩ := refineN_cycle K n x (hc 1)
  exact ⟨c,hc'.symm ▸ hz,by rw [hc',he,cl_eq K hx]⟩

end Betti.Cech
