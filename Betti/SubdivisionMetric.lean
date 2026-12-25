import Betti.SubdivisionMaps

/-! # Compactness and contraction of the four midpoint triangles -/
open CategoryTheory Simplicial
open scoped NNReal
noncomputable section
namespace Betti.Subdiv

theorem coord_le (x : Δ 2) (i : Fin 3) : x i ≤ 1 := by
  rw [← show ∑ j, x j = 1 from x.2]
  exact Finset.single_le_sum (f := fun j => x j) (fun _ _ => zero_le _) (Finset.mem_univ i)

theorem diameter (x y : Δ 2) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq,dist_pi_le_iff zero_le_one]
  intro i
  rw [NNReal.dist_eq,abs_le]
  have h (p : Δ 2) : (p i : ℝ) ≤ 1 := by exact_mod_cast coord_le p i
  constructor <;> linarith [h x,h y,NNReal.coe_nonneg (x i),NNReal.coe_nonneg (y i)]

theorem compact : CompactSpace (Δ 2) := by
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ToType ⦋2⦌ → ℝ≥0)) (b := 1))
  · exact isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const
  · intro x hx
    exact ⟨fun _ => zero_le _,fun i => coord_le ⟨x,hx⟩ i⟩

theorem sum_eq (x : Δ 2) : (x 0 : ℝ) + x 1 + x 2 = 1 := by
  have h : ∑ i : Fin 3, x i = 1 := x.2
  rw [Fin.sum_univ_three] at h
  exact_mod_cast h

theorem corner0 (x : Δ 2) : side A D E x = mid A x := by
  ext i
  have h := sum_eq x
  fin_cases i <;> simp [side,aff,Fin.sum_univ_succ,A,B,C,D,E,mid] <;> linarith

theorem corner1 (x : Δ 2) : side D B F x = mid B x := by
  ext i
  have h := sum_eq x
  fin_cases i <;> simp [side,aff,Fin.sum_univ_succ,A,B,C,D,F,mid] <;> linarith

theorem corner2 (x : Δ 2) : side E F C x = mid C x := by
  ext i
  have h := sum_eq x
  fin_cases i <;> simp [side,aff,Fin.sum_univ_succ,A,B,C,E,F,mid] <;> linarith

theorem middle (x : Δ 2) (i : Fin 3) :
    (side D E F x i : ℝ) = (1 - (x i.rev : ℝ))/2 := by
  have h := sum_eq x
  fin_cases i <;> simp [side,aff,Fin.sum_univ_succ,A,B,C,D,E,F,mid,Fin.rev] <;> linarith

theorem mid_dist (a x y : Δ 2) : dist (mid a x) (mid a y) ≤ dist x y / 2 := by
  rw [Subtype.dist_eq,dist_pi_le_iff (by positivity)]
  intro i
  have h := dist_le_pi_dist x.val y.val i
  rw [NNReal.dist_eq] at h
  rw [NNReal.dist_eq,Subtype.dist_eq]
  simp only [mid,NNReal.coe_div,NNReal.coe_add,NNReal.coe_ofNat]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1,h.2]

theorem middle_dist (x y : Δ 2) : dist (side D E F x) (side D E F y) ≤ dist x y / 2 := by
  rw [Subtype.dist_eq,dist_pi_le_iff (by positivity)]
  intro i
  have h := dist_le_pi_dist x.val y.val (Fin.rev i)
  rw [NNReal.dist_eq] at h
  rw [NNReal.dist_eq,Subtype.dist_eq,middle,middle]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1,h.2]

end Betti.Subdiv
