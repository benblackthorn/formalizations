module

public import RFT41OrdinaryPrismStep

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- Chosen filling of the endpoint difference of the basic vertex. -/
noncomputable abbrev prismSeed : ModelQ.{u} 0 :=
  (ends_bounds (basic.{u} 0)).choose

theorem seed_read (x : cq X 0) :
    bd (cyl X) 0 (rawPrism 0 prismSeed X x) = ends X 0 x :=
  raw_boundary 0 prismSeed (fun Y => ends Y 0) (fun _ _ f => ends_act 0 f)
    (ends_bounds (basic.{u} 0)).choose_spec x

theorem successor_read (n : ℕ) (p : StageQ.{u} n) (x : cq X (n + 1)) :
    bd (cyl X) (n + 1) (rawPrism (n + 1) (shell_fill n p).choose X x) =
    shell n p X x :=
  raw_boundary (n + 1) _ (shell n p) (fun _ _ f => shell_act n p f)
    (shell_fill n p).choose_spec x

/-- Prism model in the next degree obtained by filling the corrected boundary. -/
noncomputable abbrev prismNext (n : ℕ) (p : StageQ.{u} n) : StageQ.{u} (n + 1) :=
  ⟨(shell_fill n p).choose, by
    intro X x hx
    change bd X n x = 0 at hx
    rw [successor_read, shell_read, hx, map_zero, sub_zero]⟩

/-- Recursive choice of prism models in all degrees. -/
noncomputable def stageQ : ∀ n : ℕ, StageQ.{u} n := fun n =>
  match n with
  | 0 => ⟨prismSeed, fun _ x _ => seed_read x⟩
  | n + 1 => prismNext n (stageQ n)

/-- Underlying chain of the prism model in the specified degree. -/
noncomputable abbrev templateQ (n : ℕ) : ModelQ.{u} n := (stageQ n).val

/-- Degree-raising prism operator from the chosen model. -/
noncomputable abbrev prism (X : TopCat.{u}) (n : ℕ) :
    cq X n →ₗ[ℚ] cq (cyl X) (n + 1) :=
  rawPrism n (templateQ n) X

theorem prism_zero (x : cq X 0) :
    bd (cyl X) 0 (prism X 0 x) = ends X 0 x := by
  rw [prism, templateQ, stageQ]
  exact seed_read x

theorem prism_succ (n : ℕ) (x : cq X (n + 1)) :
    bd (cyl X) (n + 1) (prism X (n + 1) x) =
      ends X (n + 1) x - prism X n (bd X n x) := by
  rw [prism, templateQ, stageQ]
  exact successor_read n (stageQ n) x

theorem prism_atom (n : ℕ) (f : simplexQ.{u} n ⟶ X) :
    prism X n (atom n f) = act (cylMap f) (n + 1) (templateQ n) := raw_atom n _ f

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
