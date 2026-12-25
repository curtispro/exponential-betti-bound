import Betti.InfinitesimalFrame

/-! # Local upper bound on Riemannian distance from chart distance

Map the straight segment between two coordinate images back into the
manifold, and estimate its length using the inverse derivative.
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

include bc riem

theorem upper (p : M) {r : ℝ} (hr : 1 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball p δ, ∀ y ∈ ball p δ,
      dist x y ≤ r * dist (frame E p (extChartAt 𝓘(ℝ, E) p x)) (frame E p (extChartAt 𝓘(ℝ, E) p y)) := by
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp (backward (E := E) p hr)
  have hn := (continuousAt_extChartAt (I := 𝓘(ℝ, E)) p).preimage_mem_nhds (ball_mem_nhds _ hb)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hn (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p))
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy
  let e := extChartAt 𝓘(ℝ, E) p
  let η := ContinuousAffineMap.lineMap (R := ℝ) (e x) (e y)
  let γ := e.symm ∘ η
  have hη : MapsTo η (Icc 0 1) (ball (e p) b) := by
    rw [mapsTo_iff_image_subset, show (⇑η) = AffineMap.lineMap (e x) (e y) from
      ContinuousAffineMap.coe_lineMap_eq _ _,← segment_eq_image_lineMap]
    exact (convex_ball _ _).segment_subset (hδ' hx).1 (hδ' hy).1
  have ht : MapsTo η (Icc 0 1) e.target := fun _ h => (hb' (hη h)).1
  have hη' : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mpr η.contDiff.contDiffOn
  have hl : riemannianEDist 𝓘(ℝ, E) x y ≤ pathELength 𝓘(ℝ, E) γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm p).comp hη' ht
    · simp [γ,η,ContinuousAffineMap.coe_lineMap_eq,e.left_inv (hδ' hx).2]
    · simp [γ,η,ContinuousAffineMap.coe_lineMap_eq,e.left_inv (hδ' hy).2]
  have hp : 0 ≤ r := by linarith
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp dist_nonneg)).mp
  rw [← edist_dist, IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  apply hl.trans
  change _ ≤ ENNReal.ofReal (r * dist (frame E p (e x)) (frame E p (e y)))
  rw [dist_eq_norm', ← map_sub, pathELength_eq_lintegral_mfderivWithin_Icc]
  have hc (a : ℝ≥0∞) : a = ∫⁻ _ in Icc (0:ℝ) 1, a := by simp
  rw [hc (ENNReal.ofReal _)]
  apply setLIntegral_mono' measurableSet_Icc
  intro t h
  have hd : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t =
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (range 𝓘(ℝ, E)) (η t)) ∘L
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) η (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (ht h)
    · exact hη'.mdifferentiableOn le_rfl t h
    · exact ht.mono_right (extChartAt_target_subset_range p)
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one _ h
  have hd' : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) η (Icc 0 1) t 1 = e y - e x := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one _ h)
      (ContinuousAffineMap.differentiableAt _)]
    change (fderiv ℝ η t) (1:ℝ) = e y - e x
    simp [η]
  have he : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1 =
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (range 𝓘(ℝ, E)) (η t))
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) η (Icc 0 1) t 1) := congr($hd 1)
  rw [he,hd',← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hb' (hη h)).2 _)

end Betti.Infinitesimal
