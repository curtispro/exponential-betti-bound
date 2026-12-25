import Betti.Finish
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.StdSimplex

/-! Finite separation in place of simultaneous optimal Gaussian transports.
If the reward of every law with prescribed marginals is strictly below B,
separate the image of the probability simplex from the vertical ray at B. -/
noncomputable section
namespace Betti
open Finset Mixed
variable {I Ω : Type} [Fintype I] [Fintype Ω]

def payout (x : Ω → I → ℝ) (y : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ((I → ℝ) × ℝ) where
  toFun w := ∑ a, w a • (x a, y a)
  map_add' v w := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' k w := by simp [smul_sum,smul_smul,mul_assoc]

theorem separate (x : Ω → I → ℝ) (target : I → ℝ) (y : Ω → ℝ) (B : ℝ)
    (h : ∀ w : Ω → ℝ, (∀ a, 0 ≤ w a) → ∑ a, w a = 1 →
      (∀ i, avg w (fun a => x a i) = target i) → avg w y < B) :
    ∃ (f : (I → ℝ) →ₗ[ℝ] ℝ) (c u : ℝ), 0 ≤ c ∧
      (∀ a, f (x a) + c*y a ≤ u) ∧ u < f target + c*B := by
  classical
  let F := payout x y
  let S := F '' stdSimplex ℝ Ω
  let R := {target} ×ˢ Set.Ici B
  have hS : IsCompact S := (isCompact_stdSimplex Ω).image (F.continuous_of_finiteDimensional)
  have hR : IsClosed R := isClosed_singleton.prod isClosed_Ici
  have disj : Disjoint S R := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,hw,rfl⟩ hmem
    have hw₁ : (F w).1 = target := hmem.1
    have hw₂ : B ≤ (F w).2 := hmem.2
    have hwt : ∀ i, avg w (fun a => x a i) = target i := by
      intro i
      rw [← hw₁]
      simp [F,payout,Prod.fst_sum,sum_apply,avg]
    have hy : (F w).2 = avg w y := by simp [F,payout,Prod.snd_sum,avg]
    exact (h w hw.1 hw.2 hwt).not_ge (hw₂.trans_eq hy)
  obtain ⟨l,u,v,hs,hu,hv⟩ := geometric_hahn_banach_compact_closed
    ((convex_stdSimplex ℝ Ω).linear_image F) hS
    ((convex_singleton target).prod (convex_Ici B)) hR disj
  let f : (I → ℝ) →ₗ[ℝ] ℝ := l.toLinearMap.comp (LinearMap.inl ℝ _ _)
  let c := l (0,1)
  have E (p : I → ℝ) (t : ℝ) : l (p,t) = f p + c*t := by
    calc
      _ = l ((p,0) + t • ((0,1) : (I → ℝ) × ℝ)) := by simp
      _ = _ := by rw [map_add, map_smul, smul_eq_mul, mul_comm t]; rfl
  have hb (t : ℝ) (ht : B ≤ t) : v < f target + c*t := by
    rw [← E]
    exact hv _ ⟨rfl,ht⟩
  refine ⟨f,c,u,?_,?_,hu.trans (hb _ le_rfl)⟩
  · by_contra! hc
    let t := max B ((v - f target) / c)
    have h₁ := hb t (le_max_left _ _)
    have h₂ := (div_le_iff_of_neg hc).mp (show (v - f target)/c ≤ t from le_max_right _ _)
    linarith
  · intro a
    rw [← E]
    apply le_of_lt
    apply hs
    refine ⟨Pi.single a 1, ?_, ?_⟩
    · constructor
      · intro b; simp [Pi.single_apply]; split <;> norm_num
      · simp [Pi.single_apply]
    · simp only [F,payout,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]
end Betti
