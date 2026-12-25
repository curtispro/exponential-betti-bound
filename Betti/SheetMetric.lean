import Betti.Sheet
import Betti.CoverSegment

/-! # The bounded path metric on a sheet -/
noncomputable section
namespace Betti.Sheet
open CategoryTheory Metric Set
open scoped unitInterval FundamentalGroupoid
universe u
variable {X : Type u} [MetricSpace X] {x : X} {C : ℝ}
  {p q z : Sheet x} {a b : ℝ}

private def lengthSet (C : ℝ) (p q : Sheet x) : Set ℝ := {a | a = C ∨ Run p q a}
private def gap (C : ℝ) (p q : Sheet x) : ℝ := sInf (lengthSet C p q)
private theorem nonempty : (lengthSet C p q).Nonempty := ⟨C,Or.inl rfl⟩

variable (hc : 0 < C) (hd : ∀ y z : X, dist y z ≤ C)
  (sm : ∀ y : X, ∃ δ : ℝ, 0 < δ ∧ ∀ γ η : Path y y, (∀ t, dist (γ t) y ≤ δ) →
    (∀ t, dist (η t) y ≤ δ) → γ.Homotopic η)

include hc in
private theorem bounded : BddBelow (lengthSet C p q) := by
  refine ⟨0,?_⟩
  rintro a (rfl | h)
  · exact hc.le
  · exact h.1

include hc in
private theorem gap_le : gap C p q ≤ C := csInf_le (bounded hc) (Or.inl rfl)

include hc in
private theorem gap_run (h : Run p q a) : gap C p q ≤ a := csInf_le (bounded hc) (Or.inr h)

include hd in
private theorem tip_le : dist p.tip q.tip ≤ gap C p q := by
  apply le_csInf nonempty
  rintro a (rfl|h)
  · exact hd _ _
  · exact h.dist

private theorem gap_run_lt (h : gap C p q < b) (hb : b ≤ C) : ∃ a, Run p q a ∧ a < b := by
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt nonempty h
  exact ⟨a, Or.resolve_left ha (ha'.trans_le hb).ne, ha'⟩

private theorem gap_symm (p q : Sheet x) : gap C p q = gap C q p := by
  have he : lengthSet C p q = lengthSet C q p := by
    ext a
    exact or_congr Iff.rfl ⟨Run.symm,Run.symm⟩
  unfold gap
  rw [he]

include hc in
private theorem gap_tri (p q z : Sheet x) : gap C p z ≤ gap C p q + gap C q z := by
  apply sub_le_iff_le_add.mp
  apply le_csInf nonempty
  intro a ha
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  apply sub_le_iff_le_add.mp
  apply le_csInf nonempty
  intro b hb
  apply sub_le_iff_le_add.mpr
  have hle : gap C p z ≤ C := gap_le hc
  have h₁ : 0 ≤ a := Or.elim ha (fun h => hc.le.trans h.ge) (fun h => h.1)
  have h₂ : 0 ≤ b := Or.elim hb (fun h => hc.le.trans h.ge) (fun h => h.1)
  rcases ha with rfl | h
  · linarith
  rcases hb with rfl | k
  · linarith
  rw [add_comm]
  exact gap_run hc (h.trans k)

include hc hd sm in
private theorem gap_zero (e : gap C p q = 0) : p = q := by
  have he : p.tip = q.tip := dist_le_zero.mp ((tip_le hd).trans e.le)
  obtain ⟨δ,hδ,h⟩ := sm p.tip
  have hs : gap C p q < min δ C := e.trans_lt (lt_min hδ hc)
  obtain ⟨a,ha,ha'⟩ := gap_run_lt hs (min_le_right _ _)
  exact eq_of_small_link (ha.link.mono (ha'.le.trans (min_le_left _ _))) he h

def metric (x : X) (hc : 0 < C) (hd : ∀ y z : X, dist y z ≤ C)
    (sm : ∀ y : X, ∃ δ : ℝ, 0 < δ ∧ ∀ γ η : Path y y, (∀ t, dist (γ t) y ≤ δ) →
      (∀ t, dist (η t) y ≤ δ) → γ.Homotopic η) : MetricSpace (Sheet x) where
  dist := gap C
  dist_self p := le_antisymm (gap_run hc (Run.refl p)) (dist_nonneg.trans (tip_le hd))
  dist_comm := gap_symm
  dist_triangle := gap_tri hc
  eq_of_dist_eq_zero := gap_zero hc hd sm

theorem run_dist (h : Run p q a) :
    letI := metric x hc hd sm
    dist p q ≤ a := gap_run hc h

theorem tip_dist (p q : Sheet x) :
    letI := metric x hc hd sm
    dist p.tip q.tip ≤ dist p q := tip_le hd

theorem run_lt :
    letI := metric x hc hd sm
    dist p q < b → b ≤ C → ∃ a, Run p q a ∧ a < b := gap_run_lt

theorem inv_act_act (g : FundamentalGroup X x) (p : Sheet x) : act g⁻¹ (act g p) = p := by
  change (⟨p.tip, g.hom ≫ g.inv ≫ p.path⟩ : Sheet x) = p
  rw [Iso.hom_inv_id_assoc]

private theorem gap_act (g : FundamentalGroup X x) (p q : Sheet x) :
    gap C (act g p) (act g q) = gap C p q := by
  have he : lengthSet C (act g p) (act g q) = lengthSet C p q := by
    ext a
    apply or_congr Iff.rfl
    constructor
    · intro h
      simpa only [inv_act_act] using h.act g⁻¹
    · exact fun h => h.act g
  unfold gap
  rw [he]

theorem act_dist (g : FundamentalGroup X x) (p q : Sheet x) :
    letI := metric x hc hd sm
    dist (act g p) (act g q) = dist p q := gap_act g p q

theorem approxMid (x : X) {r : ℝ} (hc : 0 < 16*r) (hd : ∀ y z : X, dist y z ≤ 16*r)
    (sm : ∀ y : X, ∃ δ : ℝ, 0 < δ ∧ ∀ γ η : Path y y, (∀ t, dist (γ t) y ≤ δ) →
      (∀ t, dist (η t) y ≤ δ) → γ.Homotopic η) :
    letI := metric x hc hd sm
    ApproxMid (Sheet x) r := by
  letI := metric x hc hd sm
  intro p q hpq t ht ε hε
  rw [dist_comm q p] at hpq ⊢
  have he : dist p q < min (dist p q + ε) (16*r) :=
    lt_min (lt_add_of_pos_right _ hε) hpq
  obtain ⟨a,ha,ha'⟩ := run_lt hc hd sm he (min_le_right _ _)
  have hε' := ha'.le.trans (min_le_left _ _)
  have hta : t*a ∈ Icc (0:ℝ) a := ⟨mul_nonneg ht.1 ha.1,mul_le_of_le_one_left ha.1 ht.2⟩
  obtain ⟨z,hz,hz'⟩ := ha.cut hta
  refine ⟨z,?_,?_⟩
  · rw [dist_comm]
    apply (run_dist hc hd sm hz).trans
    linarith only [mul_le_mul_of_nonneg_left hε' ht.1,mul_le_of_le_one_left hε.le ht.2]
  · apply (run_dist hc hd sm hz').trans
    linarith only [mul_le_mul_of_nonneg_left hε' (sub_nonneg.mpr ht.2),mul_nonneg ht.1 hε.le]

end Betti.Sheet
