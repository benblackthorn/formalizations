module

public import RFT41OrdinaryPrismMap

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- On cycles the boundary of the prism is the difference of the two ends. -/
abbrev okPrism (n : ℕ) (p : ModelQ.{u} n) : Prop :=
  ∀ (X : TopCat.{u}) (x : cq X n), ((chainQ.obj X).d n (n - 1)).hom x = 0 →
    bd (cyl X) n (rawPrism n p X x) = ends X n x

/-- Model cylinder chains satisfying the prism identity on cycles. -/
abbrev StageQ (n : ℕ) := {p : ModelQ.{u} n // okPrism n p}

theorem cycle_bd (n : ℕ) (x : cq X (n + 1)) :
    ((chainQ.obj X).d n (n - 1)).hom (bd X n x) = 0 :=
  congrArg (fun a : cq X (n + 1) ⟶ cq X (n - 1) => a.hom x)
    ((chainQ.obj X).d_comp_d (n + 1) n (n - 1))

/-- Endpoint difference corrected by the prism on the boundary. -/
noncomputable abbrev shell (n : ℕ) (p : StageQ.{u} n) (X : TopCat.{u}) :
    cq X (n + 1) →ₗ[ℚ] cq (cyl X) (n + 1) :=
  ends X (n + 1) - (rawPrism n p.val X).comp (bd X n)

theorem shell_read (n : ℕ) (p : StageQ.{u} n) (x : cq X (n + 1)) :
    shell n p X x = ends X (n + 1) x - rawPrism n p.val X (bd X n x) := rfl

theorem shell_act (n : ℕ) (p : StageQ.{u} n) (f : X ⟶ Y) (x : cq X (n + 1)) :
    shell n p Y (act f (n + 1) x) = act (cylMap f) (n + 1) (shell n p X x) := by
  rw [shell_read, shell_read, map_sub, ends_act, bd_act, raw_act]

theorem shell_cycle (n : ℕ) (p : StageQ.{u} n) (x : cq X (n + 1)) :
    bd (cyl X) n (shell n p X x) = 0 := by
  rw [shell_read, map_sub, bd_ends, p.property X _ (cycle_bd n x), sub_self]

theorem shell_fill (n : ℕ) (p : StageQ.{u} n) :
    ∃ v : ModelQ.{u} (n + 1), bd (cyl (simplexQ (n + 1))) (n + 1) v =
      shell n p (simplexQ (n + 1)) (basic (n + 1)) :=
  contractible_bounds (cyl_contractible (n + 1)) n _ (shell_cycle n p _)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
