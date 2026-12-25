import Betti.InfinitesimalFrame

/-! # Local bound on chart distance from Riemannian distance

Near-minimizing paths between nearby points stay in the chart by the
distance-length inequality. Integrate the derivative estimate along each
such path.
-/
open Bundle Bornology Set MeasureTheory Manifold Filter Metric
open scoped ENNReal ContDiff Topology NNReal
noncomputable section
namespace Betti.Infinitesimal
set_option maxHeartbeats 600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [IsManifold 𝓘(ℝ, E) 1 M]
  [bc : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [riem : IsRiemannianManifold 𝓘(ℝ, E) M]

private theorem mapped_path {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {η : ℝ → E} (hη' : ContDiffOn ℝ 1 η (Icc 0 1)) :
    edist (L (η 0)) (L (η 1)) ≤
    ∫⁻ t in Icc (0:ℝ) 1, ‖L (fderivWithin ℝ η (Icc 0 1) t 1)‖ₑ := by
  have hηL : ContDiffOn ℝ 1 (L ∘ η) (Icc 0 1) := L.contDiff.comp_contDiffOn hη'
  rw [edist_comm,edist_eq_enorm_sub]
  apply (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hηL zero_le_one).trans
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hd : fderivWithin ℝ (L ∘ η) (Icc 0 1) t =
      L ∘L fderivWithin ℝ η (Icc 0 1) t :=
    (L.hasFDerivAt.comp_hasFDerivWithinAt t
      (hη'.differentiableOn le_rfl t ht).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_Icc zero_lt_one _ ht)
  rw [← fderivWithin_derivWithin,hd,ContinuousLinearMap.comp_apply]

variable {p : M} {r : ℝ} {γ : ℝ → M}

omit bc riem in
theorem path_estimate (p : M) (hr : 0 ≤ r)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ (chartAt E p).source ∧
        ∀ v : TangentSpace 𝓘(ℝ, E) (γ t),
          ‖frame E p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (γ t) v)‖ ≤ r * ‖v‖) :
    edist (frame E p (extChartAt 𝓘(ℝ, E) p (γ 0))) (frame E p (extChartAt 𝓘(ℝ, E) p (γ 1))) ≤
      ENNReal.ofReal r * pathELength 𝓘(ℝ, E) γ 0 1 := by
  let η := extChartAt 𝓘(ℝ, E) p ∘ γ
  let L : E →L[ℝ] TangentSpace 𝓘(ℝ, E) p := (frame E p).toContinuousLinearMap
  have hη : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1) :=
    ContMDiffOn.comp (I' := 𝓘(ℝ, E)) (t := (chartAt E p).source) contMDiffOn_extChartAt
      hγ (fun t ht => (h t ht).1)
  have hη' : ContDiffOn ℝ 1 η (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hη
  have he := @mapped_path E (TangentSpace 𝓘(ℝ, E) p) _ _
    (inferInstance : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) p))
    (inferInstance : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) p)) L η hη'
  apply he.trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hm : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) η (Icc 0 1) t =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (γ t)) ∘L
        (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t) := by
    apply mfderiv_comp_mfderivWithin
    · exact mdifferentiableAt_extChartAt (h t ht).1
    · exact hγ.mdifferentiableOn le_rfl _ ht
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one _ ht
  have hm' : fderivWithin ℝ η (Icc 0 1) t 1 =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (γ t))
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1) := by
    rw [mfderivWithin_eq_fderivWithin] at hm
    exact congr($hm 1)
  rw [hm',
    ← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hr]
  exact ENNReal.ofReal_le_ofReal ((h t ht).2 _)


include bc riem

theorem lower (p : M) {r : ℝ} (hr : 1 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball p δ, ∀ y ∈ ball p δ,
      dist (frame E p (extChartAt 𝓘(ℝ, E) p x)) (frame E p (extChartAt 𝓘(ℝ, E) p y)) ≤ r * dist x y := by
  obtain ⟨b,hb,h⟩ := Metric.mem_nhds_iff.mp (forward (E := E) p hr)
  refine ⟨b/4, by positivity,?_⟩
  intro x hx y hy
  have hp : 0 < r := by linarith
  let f := frame E p ∘ extChartAt 𝓘(ℝ, E) p
  change dist (f x) (f y) ≤ r * dist x y
  by_contra! hh
  rw [← lt_div_iff₀' hp] at hh
  have hd : dist x y < b/2 := by
    linarith only [mem_ball.mp hx,mem_ball.mp hy, dist_triangle_right x y p]
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hd hh)
  have ha0 := dist_nonneg.trans_lt ha
  have hd' : riemannianEDist 𝓘(ℝ, E) x y < ENNReal.ofReal a := by
    rw [← IsRiemannianManifold.out,edist_dist,ENNReal.ofReal_lt_ofReal_iff ha0]
    exact ha
  obtain ⟨γ,hx',hy',hγ,hl⟩ := exists_lt_of_riemannianEDist_lt hd'
  have hγ' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ball p b := by
    have h₁ := riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hx' rfl ht.1
    have h₂ := (h₁.trans (pathELength_mono le_rfl ht.2)).trans_lt hl
    rw [← IsRiemannianManifold.out,edist_dist,ENNReal.ofReal_lt_ofReal_iff ha0] at h₂
    apply mem_ball.mpr
    linarith only [h₂,mem_ball.mp hx,(lt_min_iff.mp ha').1,
      dist_triangle (γ t) x p,dist_comm x (γ t),hb]
  have he := path_estimate p hp.le hγ (fun t ht => h (hγ' t ht))
  rw [hx',hy',edist_dist] at he
  have he' := he.trans (mul_le_mul_left' hl.le (ENNReal.ofReal r))
  rw [← ENNReal.ofReal_mul hp.le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp.le ha0.le)] at he'
  exact (not_le.mpr ((lt_div_iff₀' hp).mp (lt_min_iff.mp ha').2)) he'

end Betti.Infinitesimal
