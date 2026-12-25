import Betti.CoverChains

/-! # Affine simplices for the four-triangle midpoint subdivision -/
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial Opposite
open scoped NNReal
noncomputable section
namespace Betti.Subdiv
universe u
abbrev Δ (m : ℕ) := ⦋m⦌.toTopObj

variable {k m n : ℕ}

def aff (V : Fin (m+1) → Δ n) (p : Δ m) : Δ n :=
  ⟨fun i => ∑ j : Fin (m+1), p j * V j i, by
    change ∑ i, ∑ j : Fin (m+1), p j * V j i = 1
    rw [Finset.sum_comm]
    have h (j : Fin (m+1)) : ∑ i, V j i = 1 := (V j).2
    simp only [← Finset.mul_sum,h,mul_one]
    exact p.2⟩

@[fun_prop] lemma continuous_aff (V : Fin (m+1) → Δ n) : Continuous (aff V) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact continuous_finset_sum _ fun j _ =>
    ((continuous_apply j).comp continuous_subtype_val).mul continuous_const

lemma aff_map (f : ⦋k⦌ ⟶ ⦋m⦌) (V : Fin (m+1) → Δ n) (p : Δ k) :
    aff V (SimplexCategory.toTopMap f p) = aff (m := k) (fun j => V (f j)) p := by
  apply SimplexCategory.toTopObj.ext; funext i
  change ∑ j : Fin (m+1), SimplexCategory.toTopMap f p j * V j i =
    ∑ j : Fin (k+1), p j * V (f j) i
  simp only [SimplexCategory.coe_toTopMap,Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp

lemma map_aff (f : ⦋n⦌ ⟶ ⦋k⦌) (V : Fin (m+1) → Δ n) (p : Δ m) :
    SimplexCategory.toTopMap f (aff V p) =
      aff (fun j => SimplexCategory.toTopMap f (V j)) p := by
  apply SimplexCategory.toTopObj.ext; funext i
  rw [SimplexCategory.coe_toTopMap]
  change ∑ j ∈ Finset.univ.filter (f · = i), ∑ a : Fin (m+1), p a * V a j =
    ∑ a : Fin (m+1), p a * SimplexCategory.toTopMap f (V a) i
  rw [Finset.sum_comm]
  simp only [SimplexCategory.coe_toTopMap, Finset.mul_sum]

def A : Δ 2 := ⟨![1,0,0], by simp [Δ,SimplexCategory.toTopObj,SimplexCategory.toType_apply,Fin.sum_univ_succ]⟩
def B : Δ 2 := ⟨![0,1,0], by simp [Δ,SimplexCategory.toTopObj,SimplexCategory.toType_apply,Fin.sum_univ_succ]⟩
def C : Δ 2 := ⟨![0,0,1], by simp [Δ,SimplexCategory.toTopObj,SimplexCategory.toType_apply,Fin.sum_univ_succ]⟩

def mid (x y : Δ n) : Δ n :=
  ⟨fun i => (x i + y i) / 2, by
    change ∑ i, (x i + y i) / 2 = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib,
      show ∑ i, x i = 1 from x.2, show ∑ i, y i = 1 from y.2]
    norm_num⟩
def D := mid A B
def E := mid A C
def F := mid B C

def side (a b c : Δ 2) := aff (m := 2) ![a,b,c]
def tet (a b c d : Δ 2) := aff (m := 3) ![a,b,c,d]

lemma side_id (p : Δ 2) : side A B C p = p := by
  apply SimplexCategory.toTopObj.ext; funext i
  fin_cases i <;> simp [side,aff,Fin.sum_univ_succ,A,B,C]

def u0 : Δ 1 := ⟨![1,0], by simp [Δ,SimplexCategory.toTopObj,SimplexCategory.toType_apply,Fin.sum_univ_succ]⟩
def u1 : Δ 1 := ⟨![0,1], by simp [Δ,SimplexCategory.toTopObj,SimplexCategory.toType_apply,Fin.sum_univ_succ]⟩
def corridor := aff (m := 2) ![u0,mid u0 u1,u1]

lemma map_mid (f : ⦋n⦌ ⟶ ⦋k⦌) (x y : Δ n) :
    SimplexCategory.toTopMap f (mid x y) =
      mid (SimplexCategory.toTopMap f x) (SimplexCategory.toTopMap f y) := by
  apply SimplexCategory.toTopObj.ext; funext i
  simp only [SimplexCategory.coe_toTopMap, mid, ← Finset.sum_div, Finset.sum_add_distrib]

lemma corr (j : Fin 3) (a b : Δ 2)
    (ha : SimplexCategory.toTopMap (SimplexCategory.δ j) u0 = a)
    (hb : SimplexCategory.toTopMap (SimplexCategory.δ j) u1 = b) (p : Δ 2) :
    SimplexCategory.toTopMap (SimplexCategory.δ j) (corridor p) = side a (mid a b) b p := by
  rw [corridor, map_aff]
  unfold side
  congr 2
  funext i
  fin_cases i
  · exact ha
  · exact (map_mid _ _ _).trans (congrArg₂ mid ha hb)
  · exact hb

lemma corr0 (p : Δ 2) :
    SimplexCategory.toTopMap (SimplexCategory.δ (n := 1) 0) (corridor p) = side B F C p := by
  apply corr
  all_goals
    ext i
    fin_cases i <;> simp [SimplexCategory.coe_toTopMap,Finset.sum_filter,
      SimplexCategory.toType_apply,Fin.sum_univ_succ,u0,u1,B,C] <;> decide

lemma corr1 (p : Δ 2) :
    SimplexCategory.toTopMap (SimplexCategory.δ (n := 1) 1) (corridor p) = side A E C p := by
  apply corr
  all_goals
    ext i
    fin_cases i <;> simp [SimplexCategory.coe_toTopMap,Finset.sum_filter,
      SimplexCategory.toType_apply,Fin.sum_univ_succ,u0,u1,A,C] <;> decide

lemma corr2 (p : Δ 2) :
    SimplexCategory.toTopMap (SimplexCategory.δ (n := 1) 2) (corridor p) = side A D B p := by
  apply corr
  all_goals
    ext i
    fin_cases i <;> simp [SimplexCategory.coe_toTopMap,Finset.sum_filter,
      SimplexCategory.toType_apply,Fin.sum_univ_succ,u0,u1,A,B] <;> decide


open Prism
variable {X : Type u} [TopologicalSpace X]

def restrict (s : Sing X n) (f : C(Δ m,Δ n)) : Sing X m :=
  (View X m).symm ((View X n s).comp f)

theorem view_restrict (s : Sing X n) (f : C(Δ m,Δ n)) (p : Δ m) :
    View X m (restrict s f) p = View X n s (f p) := by
  rw [restrict,Equiv.apply_symm_apply]; rfl

def tri (a b c : Δ 2) (s : Sing X 2) :=
  restrict s ⟨side a b c,continuous_aff _⟩

def cone (a b c : Δ 2) (s : Sing X 2) :=
  restrict s ⟨tet A a b c,continuous_aff _⟩

def err (s : Sing X 1) := restrict s ⟨corridor,continuous_aff _⟩

theorem tri_eq (s : Sing X 2) : tri A B C s = s := by
  apply (View X 2).injective
  apply ContinuousMap.ext
  intro i
  rw [tri,view_restrict]
  exact congrArg (View X 2 s) (side_id i)

theorem err0 (s : Sing X 2) : err (face 0 s) = tri B F C s := by
  apply (View X 2).injective
  apply ContinuousMap.ext
  intro i
  rw [err,tri,view_restrict,view_restrict,view_face]
  exact congrArg (View X 2 s) (corr0 i)

theorem err1 (s : Sing X 2) : err (face 1 s) = tri A E C s := by
  apply (View X 2).injective
  apply ContinuousMap.ext
  intro i
  rw [err,tri,view_restrict,view_restrict,view_face]
  exact congrArg (View X 2 s) (corr1 i)

theorem err2 (s : Sing X 2) : err (face 2 s) = tri A D B s := by
  apply (View X 2).injective
  apply ContinuousMap.ext
  intro i
  rw [err,tri,view_restrict,view_restrict,view_face]
  exact congrArg (View X 2 s) (corr2 i)

theorem cone_face (s : Sing X 2) (a b c : Δ 2) (j : Fin 4) (d e f : Δ 2)
    (hv : (fun i : Fin 3 => ![A,a,b,c] (SimplexCategory.δ j i)) = ![d,e,f]) :
    face j (cone a b c s) = tri d e f s := by
  apply (View X 2).injective
  apply ContinuousMap.ext
  intro i
  rw [view_face,cone,tri,view_restrict,view_restrict]
  change View X 2 s (aff (m := 3) ![A,a,b,c]
    (SimplexCategory.toTopMap (SimplexCategory.δ j) i)) = _
  rw [aff_map, hv]
  rfl

theorem cone0 (s : Sing X 2) (a b c : Δ 2) :
    face 0 (cone a b c s) = tri a b c s :=
  cone_face s a b c 0 _ _ _ (by funext i; fin_cases i <;> rfl)
theorem cone1 (s : Sing X 2) (a b c : Δ 2) :
    face 1 (cone a b c s) = tri A b c s :=
  cone_face s a b c 1 _ _ _ (by funext i; fin_cases i <;> rfl)
theorem cone2 (s : Sing X 2) (a b c : Δ 2) :
    face 2 (cone a b c s) = tri A a c s :=
  cone_face s a b c 2 _ _ _ (by funext i; fin_cases i <;> rfl)
theorem cone3 (s : Sing X 2) (a b c : Δ 2) :
    face 3 (cone a b c s) = tri A a b s :=
  cone_face s a b c 3 _ _ _ (by funext i; fin_cases i <;> rfl)

end Betti.Subdiv
