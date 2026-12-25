import Betti.LocalArm

/-!
# Descent from short motions on a compact ball

Maximize the distance allowance up to which the desired quadratic
improvement can be achieved. A small extra error makes the next motion
strictly admissible. At the end the error is sent to zero.
-/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Betti.Chord

variable {D : Type*} [MetricSpace D]

def Down (f : D → ℝ) (k : D) (g : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ t : ℝ, 0 < t ∧ t ≤ b ∧
    ∃ u, dist u k ≤ t ∧ f u ≤ f k - 2*g*t + 2*t^2

theorem descent {p : D} {m U : ℝ} (f : D → ℝ) (hf : Continuous f)
    (hm : ∀ k, m ≤ f k) (hu : 0 ≤ U) (hc : IsCompact (closedBall p (U/2)))
    (init : ∀ g, g < U → Down f p g)
    (hs : ∀ k, dist k p ≤ U/2 → ∃ V : ℝ, 0 ≤ V ∧ f p ≤ f k +
      2*V*dist k p + 2*dist k p^2 ∧ ∀ g, g < V → Down f k g) :
    m ≤ f p - U^2/2 := by
  let G (δ s : ℝ) := f p - 2*(U-δ)*s + (2+δ)*s^2
  have bound (δ : ℝ) (hδ : 0 < δ) : m ≤ G δ (U/2) := by
    let A := (Icc 0 (U/2) ×ˢ closedBall p (U/2)) ∩
      {z : ℝ × D | dist z.2 p ≤ z.1 ∧ f z.2 ≤ G δ z.1}
    have hA : IsCompact A := by
      apply (isCompact_Icc.prod hc).inter_right
      rw [setOf_and]
      unfold G
      apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
    have hn : A.Nonempty := by
      have hu' : 0 ≤ U/2 := by positivity
      exact ⟨(0,p),⟨⟨le_rfl,hu'⟩,mem_closedBall_self hu'⟩,by simp [G]⟩
    obtain ⟨⟨s,k⟩,⟨⟨⟨h₀,h₁⟩,_⟩,h₂,h₃⟩,hmax⟩ :=
      hA.exists_isMaxOn hn continuous_fst.continuousOn
    change 0 ≤ s at h₀
    change s ≤ U/2 at h₁
    change dist k p ≤ s at h₂
    change f k ≤ G δ s at h₃
    rcases h₁.eq_or_lt with h|h
    · exact (hm k).trans (h ▸ h₃)
    let g := U-δ-(2+δ)*s
    have hdown : Down f k g := by
      rcases h₀.eq_or_lt with e|e
      · have hk : k = p := dist_eq_zero.mp (le_antisymm (h₂.trans_eq e.symm) dist_nonneg)
        rw [hk]
        apply init
        unfold g
        rw [← e]
        linarith
      obtain ⟨V,hV,hp,hstep⟩ := hs k (h₂.trans h₁)
      apply hstep
      apply lt_of_mul_lt_mul_right _ e.le
      have hlin := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*V by positivity)
      have hsq := pow_le_pow_left₀ dist_nonneg h₂ 2
      unfold g
      unfold G at h₃
      linarith only [hp,hlin,hsq,h₃,mul_pos hδ (sq_pos_of_pos e)]
    obtain ⟨t,ht,ht',u,hu',hu''⟩ := hdown _ (sub_pos.mpr h)
    have hdist : dist u p ≤ s+t := by linarith only [dist_triangle u k p,hu',h₂]
    have hle : s+t ≤ U/2 := by linarith only [ht']
    have hmem : (s+t,u) ∈ A := by
      refine ⟨⟨⟨add_nonneg h₀ ht.le,hle⟩,mem_closedBall.mpr (hdist.trans hle)⟩,hdist,?_⟩
      change f u ≤ G δ (s+t)
      unfold g at hu''
      unfold G at h₃ ⊢
      linarith only [hu'',h₃,mul_nonneg hδ.le (sq_nonneg t)]
    have hbad : s+t ≤ s := hmax hmem
    linarith only [hbad,ht]
  have hc' : Continuous (fun δ => G δ (U/2)) := by unfold G; fun_prop
  have hlim : Tendsto (fun δ => G δ (U/2)) (𝓝[>] 0) (𝓝 (G 0 (U/2))) :=
    hc'.continuousAt.continuousWithinAt
  rw [show f p - U^2/2 = G 0 (U/2) by unfold G; ring]
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ hδ => bound δ hδ)

end Betti.Chord
