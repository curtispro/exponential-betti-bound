import Betti.SheetBase

/-! # Concatenating and cutting paths in the space of path classes -/
noncomputable section
namespace Betti.Sheet
open CategoryTheory Metric Set
open scoped unitInterval FundamentalGroupoid
universe u
variable {X : Type u} [MetricSpace X] {x : X}
  {p q z : Sheet x} {a b : ℝ}
attribute [local instance] Path.Homotopic.setoid

theorem Link.mono (h : Link p q a) (hab : a ≤ b) : Link p q b := by
  obtain ⟨γ,hγ,hg⟩ := h
  exact ⟨γ,fun t => (hγ t).trans hab,hg⟩

theorem Link.dist (h : Link p q a) : dist p.tip q.tip ≤ a := by
  obtain ⟨γ,hγ,_⟩ := h
  rw [dist_comm]
  simpa using hγ 1

theorem Link.trans (h : Link p q a) (k : Link q z b) : Link p z (a+b) := by
  have hd := h.dist
  have hb := dist_nonneg.trans k.dist
  obtain ⟨γ,hγ,hg⟩ := h
  obtain ⟨η,hη,he⟩ := k
  refine ⟨γ.trans η, ?_, ?_⟩
  · intro t
    have ht := mem_range_self (f := γ.trans η) t
    rw [Path.trans_range] at ht
    rcases ht with ⟨u,hu⟩|⟨u,hu⟩
    · rw [← hu]
      exact (hγ u).trans (le_add_of_nonneg_right hb)
    · rw [← hu,dist_comm]
      exact (dist_triangle _ q.tip _).trans (add_le_add hd ((dist_comm _ _).le.trans (hη u)))
  · change p.path ≫ (cls γ ≫ cls η) = z.path
    rw [← Category.assoc,hg,he]

theorem Link.act (h : Link p q a) (g : FundamentalGroup X x) :
    Link (act g p) (act g q) a := by
  obtain ⟨γ,hγ,hg⟩ := h
  refine ⟨γ,hγ,?_⟩
  change (g.inv ≫ p.path) ≫ cls γ = g.inv ≫ q.path
  rw [Category.assoc,hg]

theorem Run.link (h : Run p q a) : Link p q a := by
  obtain ⟨ha,f,h₀,h₁,hf⟩ := h
  have hh := hf 0 ⟨le_rfl,ha⟩ a ⟨ha,le_rfl⟩
  rwa [h₀,h₁,zero_sub,abs_neg,abs_of_nonneg ha] at hh

theorem Run.dist (h : Run p q a) : dist p.tip q.tip ≤ a := h.link.dist

theorem Run.refl (p : Sheet x) : Run p p 0 := by
  refine ⟨le_rfl,fun _ => p,rfl,rfl,fun s _ t _ => ⟨Path.refl _,?_,?_⟩⟩
  · intro u
    rw [Path.refl_apply,dist_self]
    exact abs_nonneg _
  · exact Category.comp_id p.path

theorem Run.act (h : Run p q a) (g : FundamentalGroup X x) :
    Run (act g p) (act g q) a := by
  obtain ⟨ha,f,h₀,h₁,hf⟩ := h
  exact ⟨ha,fun t => Sheet.act g (f t),congrArg _ h₀,congrArg _ h₁,
    fun s hs t ht => (hf s hs t ht).act g⟩

theorem Run.symm (h : Run p q a) : Run q p a := by
  obtain ⟨ha,f,h₀,h₁,hf⟩ := h
  refine ⟨ha,fun t => f (a-t),by simpa using h₁,by simpa using h₀,?_⟩
  intro s hs t ht
  have hi (u : ℝ) (hu : u ∈ Icc (0:ℝ) a) : a-u ∈ Icc (0:ℝ) a :=
    ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  apply (hf _ (hi s hs) _ (hi t ht)).mono
  rw [show a-s-(a-t) = t-s by ring,abs_sub_comm]

theorem Run.cut (h : Run p q a) (hb : b ∈ Icc (0:ℝ) a) :
    ∃ y, Run p y b ∧ Run y q (a-b) := by
  obtain ⟨ha,f,h₀,h₁,hf⟩ := h
  refine ⟨f b,⟨hb.1,f,h₀,rfl,?_⟩,⟨sub_nonneg.mpr hb.2,fun t => f (t+b),
    by simp,by simpa using h₁,?_⟩⟩
  · intro s hs t ht
    exact hf s ⟨hs.1,hs.2.trans hb.2⟩ t ⟨ht.1,ht.2.trans hb.2⟩
  · intro s hs t ht
    have hi (u : ℝ) (hu : u ∈ Icc (0:ℝ) (a-b)) : u+b ∈ Icc (0:ℝ) a :=
      ⟨add_nonneg hu.1 hb.1, le_sub_iff_add_le.mp hu.2⟩
    apply (hf _ (hi s hs) _ (hi t ht)).mono
    rw [add_sub_add_right_eq_sub]

theorem Run.trans (h : Run p q a) (k : Run q z b) : Run p z (a+b) := by
  obtain ⟨ha,f,h₀,h₁,hf⟩ := h
  obtain ⟨hb,g,k₀,k₁,hg⟩ := k
  let F := fun t => if t ≤ a then f t else g (t-a)
  have left (t : ℝ) (ht : t ≤ a) : F t = f t := if_pos ht
  have right (t : ℝ) (ht : a ≤ t) : F t = g (t-a) := by
    rcases ht.eq_or_lt with rfl | hlt
    · rw [left _ le_rfl,sub_self,h₁,k₀]
    · exact if_neg hlt.not_ge
  refine ⟨add_nonneg ha hb,F,(left _ ha).trans h₀,?_,?_⟩
  · rw [right _ (le_add_of_nonneg_right hb),add_sub_cancel_left,k₁]
  intro s hs t ht
  have hi (u : ℝ) (hu : u ∈ Icc (0:ℝ) (a+b)) (hu' : a ≤ u) : u-a ∈ Icc (0:ℝ) b :=
    ⟨sub_nonneg.mpr hu', by linarith [hu.2]⟩
  rcases le_total s a with hsa | has <;> rcases le_total t a with hta | hat
  · rw [left _ hsa,left _ hta]
    exact hf s ⟨hs.1,hsa⟩ t ⟨ht.1,hta⟩
  · rw [left _ hsa,right _ hat]
    have h := hf s ⟨hs.1,hsa⟩ a ⟨ha,le_rfl⟩
    rw [h₁,← k₀] at h
    apply (h.trans (hg 0 ⟨le_rfl,hb⟩ _ (hi t ht hat))).mono
    rw [zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr hat),
      abs_of_nonpos (sub_nonpos.mpr hsa),abs_of_nonpos (sub_nonpos.mpr (hsa.trans hat))]
    linarith
  · rw [right _ has,left _ hta]
    have h := hf a ⟨ha,le_rfl⟩ t ⟨ht.1,hta⟩
    rw [h₁,← k₀] at h
    apply ((hg _ (hi s hs has) 0 ⟨le_rfl,hb⟩).trans h).mono
    rw [sub_zero,abs_of_nonneg (sub_nonneg.mpr has),abs_of_nonneg (sub_nonneg.mpr hta),
      abs_of_nonneg (sub_nonneg.mpr (hta.trans has))]
    linarith
  · rw [right _ has,right _ hat]
    apply (hg _ (hi s hs has) _ (hi t ht hat)).mono
    rw [sub_sub_sub_cancel_right]


/-- If the tips agree, one sufficiently small link identifies the sheets. -/
theorem eq_of_small_link (h : Link p q a) (ht : p.tip = q.tip)
    (sm : ∀ γ η : Path p.tip p.tip, (∀ t, dist (γ t) p.tip ≤ a) →
      (∀ t, dist (η t) p.tip ≤ a) → γ.Homotopic η) : p = q := by
  rcases p with ⟨y,v⟩
  rcases q with ⟨z,w⟩
  change y = z at ht
  subst z
  have ha := dist_nonneg.trans h.dist
  obtain ⟨γ,hγ,hw⟩ := h
  change v ≫ cls γ = w at hw
  have he : cls γ = 𝟙 (FundamentalGroupoid.mk y) :=
    Quotient.sound (sm γ (Path.refl y) hγ (by intro t; simpa using ha))
  rw [he,Category.comp_id] at hw
  rw [hw]

end Betti.Sheet
