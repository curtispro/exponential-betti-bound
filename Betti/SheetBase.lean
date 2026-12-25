import Betti.ShortCover
import Betti.Segments
noncomputable section
namespace Betti
open CategoryTheory Metric Set
open scoped unitInterval FundamentalGroupoid
universe u
variable {X : Type u} [MetricSpace X]
structure Sheet (x : X) where
  tip : X
  path : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk tip
namespace Sheet
attribute [local instance] Path.Homotopic.setoid
variable {x : X} {p q z : Sheet x} {a b : ℝ}

def cls {y w : X} (γ : Path y w) :
    FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk w := ⟦γ⟧

def step (p : Sheet x) {y : X} (γ : Path p.tip y) : Sheet x := ⟨y,p.path ≫ cls γ⟩

def Link (p q : Sheet x) (a : ℝ) : Prop :=
  ∃ γ : Path p.tip q.tip, (∀ t, dist (γ t) p.tip ≤ a) ∧ p.path ≫ cls γ = q.path

def Run (p q : Sheet x) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ f : ℝ → Sheet x, f 0 = p ∧ f a = q ∧
  ∀ s ∈ Icc (0:ℝ) a, ∀ t ∈ Icc (0:ℝ) a, Link (f s) (f t) |s-t|

def act (g : FundamentalGroup X x) (p : Sheet x) : Sheet x := ⟨p.tip, g.inv ≫ p.path⟩

end Sheet
end Betti
