import Betti.CoverHorizontal
import Betti.CoverDiagram

/-! # The simplexwise contraction of the augmented Čech rows -/
noncomputable section
namespace Betti.Cech
open CategoryTheory CategoryTheory.Limits Prism
open scoped Classical
set_option maxHeartbeats 500000
universe u
variable (K : Type u) [Field K]
section
variable {X : Type u} [TopologicalSpace X] {V : Type u} [AddCommGroup V] [Module K V] {d : ℕ}

def onSimplices (f : Sing X d → V) : C K d X →ₗ[K] V :=
  (Sigma.desc (f := fun _ : Sing X d => ModuleCat.of K K) (P := ModuleCat.of K V)
    fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton K V (f x))).hom

theorem onSimplices_apply (f : Sing X d → V) (x : Sing X d) :
    onSimplices K f (unitChain K x) = f x := by
  have h := Sigma.ι_desc (f := fun _ : Sing X d => ModuleCat.of K K) (P := ModuleCat.of K V)
    (fun y => ModuleCat.ofHom (LinearMap.toSpanSingleton K V (f y))) x
  have h' := congrArg (fun F => F.hom (1:K)) h
  change onSimplices K f (unitChain K x) = (1:K) • f x at h'
  simpa using h'

end
variable {M : Type u} [MetricSpace M] {d : ℕ} {U V : Set M}

def Fits (x : Sing M d) (U : Set M) := ∀ p, View M d x p ∈ U
def inside (x : Sing M d) (h : Fits x U) : Sing U d :=
  (View U d).symm ⟨fun p => ⟨View M d x p,h p⟩,(View M d x).continuous.subtype_mk h⟩

theorem fits_mono {x : Sing M d} (h : Fits x U) (e : U ⊆ V) : Fits x V :=
  fun p => e (h p)

theorem inside_out (x : Sing M d) (h : Fits x U) :
    applyMap (Betti.incl U) (inside x h) = x := by
  apply (View _ _).injective
  ext p
  rw [view_map]
  simp [inside, Betti.incl]

theorem fits_incl (x : Sing U d) : Fits (applyMap (Betti.incl U) x) U :=
  fun p => (View U d x p).property

theorem out_inside (x : Sing U d) :
    inside (applyMap (Betti.incl U) x) (fits_incl x) = x := by
  apply (View _ _).injective
  unfold inside
  rw [Equiv.apply_symm_apply]
  ext p
  rfl

theorem inside_emb (e : U ⊆ V) (x : Sing M d) (h : Fits x U) :
    mapC K d (emb e) (unitChain K (inside x h)) =
      unitChain K (inside x (fits_mono h e)) := by
  have he : applyMap (emb e) (inside x h) = inside x (fits_mono h e) := by
    apply (View _ _).injective
    unfold inside
    rw [Equiv.apply_symm_apply]
    ext p
    rw [view_map,Equiv.apply_symm_apply]
    rfl
  rw [← he]
  exact congrArg (fun F => F.hom (1:K)) (gen_f K (emb e) (inside x h))

variable (s : Finset M) (A : M → Set M)

theorem fits_meet {k : ℕ} (I : Faces s k) {x : Sing M d} (h : ∀ i, Fits x (A (I i))) :
    Fits x (meetAt A I) := fun p => into_meet s A I _ (fun i => h i p)

theorem fits_pair {x : Sing M d} {a b : s} (ha : Fits x (A a)) (hb : Fits x (A b)) :
    Fits x (meetAt A (![a,b] : Faces s 2)) := by
  apply fits_meet
  intro i
  fin_cases i
  · exact ha
  · exact hb

theorem fits_triple {x : Sing M d} {a b c : s} (ha : Fits x (A a))
    (hb : Fits x (A b)) (hc : Fits x (A c)) :
    Fits x (meetAt A (![a,b,c] : Faces s 3)) := by
  apply fits_meet
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

def sectionAmbient (x : Sing M d) : L0 K s A d :=
  if h : ∃ a : s, Fits x (A a) then
    entry K s A d h.choose (unitChain K (inside x h.choose_spec))
  else 0

def sectionFn (y : Sing (setsUnion s A) d) : L0 K s A d :=
  sectionAmbient K s A (applyMap (Betti.incl (setsUnion s A)) y)

def section0 (d : ℕ) : C K d (setsUnion s A) →ₗ[K] L0 K s A d :=
  onSimplices K (sectionFn K s A)

theorem sec_entry (i : s) (x : Sing M d) (hx : Fits x (A i))
    (ha : ∃ a : s, Fits x (A a)) :
    section0 K s A d (aug K s A d (entry K s A d i (unitChain K (inside x hx)))) =
    entry K s A d ha.choose (unitChain K (inside x ha.choose_spec)) := by
  unfold section0
  rw [aug_entry, inside_emb, onSimplices_apply]
  unfold sectionFn
  rw [inside_out]
  unfold sectionAmbient
  rw [dif_pos ha]

def coneAmbient (i : s) (x : Sing M d) : L K s A 2 d :=
  if h : Fits x (A i) then
    let ha : ∃ a : s, Fits x (A a) := ⟨i,h⟩
    cell K s A d ![ha.choose,i] (unitChain K (inside x (fits_pair s A ha.choose_spec h)))
  else 0

def coneFn (i : s) (y : Sing (A i) d) : L K s A 2 d :=
  coneAmbient K s A i (applyMap (Betti.incl (A i)) y)

def cone (d : ℕ) : L0 K s A d →ₗ[K] L K s A 2 d :=
  sumBlocks K (fun i => onSimplices K (coneFn K s A i))

theorem cone_entry (i : s) (x : Sing M d) (hx : Fits x (A i))
    (ha : ∃ a : s, Fits x (A a)) :
    cone K s A d (entry K s A d i (unitChain K (inside x hx))) =
    cell K s A d ![ha.choose,i] (unitChain K (inside x (fits_pair s A ha.choose_spec hx))) := by
  unfold cone
  rw [onBlock, onSimplices_apply]
  unfold coneFn
  rw [inside_out]
  unfold coneAmbient
  rw [dif_pos hx]

theorem homotopy0 (i : s) (x : Sing M d) (hx : Fits x (A i)) :
    entry K s A d i (unitChain K (inside x hx)) -
      section0 K s A d (aug K s A d (entry K s A d i (unitChain K (inside x hx)))) =
    horiz1 K s A d (cone K s A d (entry K s A d i (unitChain K (inside x hx)))) := by
  have ha : ∃ a : s, Fits x (A a) := ⟨i,hx⟩
  rw [sec_entry K s A i x hx ha,cone_entry K s A i x hx ha,h1_cell,inside_emb,inside_emb]
  rfl

theorem exact0 (x : L0 K s A d) (hx : aug K s A d x = 0) : ∃ y, horiz1 K s A d y = x := by
  have h : LinearMap.id - (section0 K s A d).comp (aug K s A d) =
      (horiz1 K s A d).comp (cone K s A d) := by
    apply LinearMap.ext
    intro c
    rw [← block_sum K c,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    let g : L0 K s A d →ₗ[K] L0 K s A d := LinearMap.id - (section0 K s A d).comp (aug K s A d)
    let f := (horiz1 K s A d).comp (cone K s A d)
    have hh : g.comp (entry K s A d i) = f.comp (entry K s A d i) := by
      apply unitChain_ext
      intro y
      have he := homotopy0 K s A i _ (fits_incl y)
      rw [out_inside] at he
      exact he
    exact LinearMap.congr_fun hh (c i)
  refine ⟨cone K s A d x, ?_⟩
  have he := LinearMap.congr_fun h x
  simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hx,map_zero,sub_zero] at he
  exact he.symm

theorem homotopy1 (i j : s) (x : Sing M d)
    (hx : Fits x (meetAt A (![i,j] : Faces s 2))) :
    cell K s A d ![i,j] (unitChain K (inside x hx)) -
      cone K s A d (horiz1 K s A d (cell K s A d ![i,j] (unitChain K (inside x hx)))) ∈
        LinearMap.range (horiz2 K s A d) := by
  let I : Faces s 2 := ![i,j]
  have hi : Fits x (A i) := fits_mono hx (meet_le s A I 0)
  have hj : Fits x (A j) := fits_mono hx (meet_le s A I 1)
  have ha : ∃ a : s, Fits x (A a) := ⟨i,hi⟩
  let J : Faces s 3 := ![ha.choose,i,j]
  have ht : Fits x (meetAt A J) := fits_triple s A ha.choose_spec hi hj
  refine ⟨cell K s A d J (unitChain K (inside x ht)),?_⟩
  rw [h2_cell,inside_emb,inside_emb,inside_emb,h1_cell,inside_emb,inside_emb,map_sub,
    cone_entry K s A _ x _ ha,cone_entry K s A _ x _ ha,sub_sub_eq_add_sub]
  rw [sub_add_eq_add_sub]
  rfl

theorem exact1 (x : L K s A 2 d) (hx : horiz1 K s A d x = 0) : ∃ y, horiz2 K s A d y = x := by
  let g : L K s A 2 d →ₗ[K] L K s A 2 d :=
    LinearMap.id - (cone K s A d).comp (horiz1 K s A d)
  have h : g x ∈ LinearMap.range (horiz2 K s A d) := by
    rw [← block_sum K x,map_sum]
    apply Submodule.sum_mem
    intro I _
    have hi : I = ![I 0,I 1] := by
      funext j
      fin_cases j <;> rfl
    suffices ∀ (i j : s) (c : C K d (meetAt A (![i,j] : Faces s 2))),
        g (cell K s A d ![i,j] c) ∈ LinearMap.range (horiz2 K s A d) by
      rw [hi]
      exact this _ _ _
    intro i j c
    refine unitChain_all K (g.comp (cell K s A d ![i,j])) _ ?_ c
    intro y
    have he := homotopy1 K s A i j _ (fits_incl y)
    rw [out_inside] at he
    exact he
  simp only [g,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hx,map_zero,sub_zero] at h
  exact h

def rows : Rows K s where
  h1 := horiz1 K s
  h2 := horiz2 K s
  aug_h1 := aug_h1 K s
  h1_h2 := h1_h2 K s
  comm1 := comm1 K s
  comm2 := comm2 K s
  nat1 h d := natural1 K s d h
  nat2 h d := natural2 K s d h
  exact0 := exact0 K s
  exact1 := exact1 K s

theorem openCover (small : SmallChains K M) : OpenCoverMV K M :=
  Rows.openCover small (rows K)

end Betti.Cech
