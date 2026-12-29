module

public import RFT41OrdinaryPrisms

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

variable (H : cyl X ⟶ Y)

/-- Chain operator obtained by mapping the prism along a homotopy. -/
noncomputable abbrev sweep (n : ℕ) : cq X n →ₗ[ℚ] cq Y (n + 1) :=
  (act H (n + 1)).comp (prism X n)

theorem sweep_atom (n : ℕ) (f : simplexQ.{u} n ⟶ X) :
    sweep H n (atom n f) = act (cylMap f ≫ H) (n + 1) (templateQ n) := by
  rw [sweep, LinearMap.comp_apply, prism_atom, act_comp]

theorem sweep_zero (x : cq X 0) :
    bd Y 0 (sweep H 0 x) = act (side X 1 ≫ H) 0 x - act (side X 0 ≫ H) 0 x := by
  rw [sweep, LinearMap.comp_apply, bd_act, prism_zero, ends_read, map_sub, act_comp, act_comp]

theorem sweep_succ (n : ℕ) (x : cq X (n + 1)) :
    bd Y (n + 1) (sweep H (n + 1) x) + sweep H n (bd X n x) =
      act (side X 1 ≫ H) (n + 1) x - act (side X 0 ≫ H) (n + 1) x := by
  simp only [sweep, LinearMap.comp_apply]
  rw [bd_act, prism_succ, map_sub, sub_add_cancel, ends_read, map_sub, act_comp, act_comp]

/-- Generator-level track support independent of which fillers were chosen. -/
theorem sweep_track (n : ℕ) (f : simplexQ.{u} n ⟶ X) (N : Submodule ℚ (cq Y (n + 1)))
    (h : ∀ g : simplexQ.{u} (n + 1) ⟶ cyl (simplexQ n),
      atom (n + 1) (g ≫ cylMap f ≫ H) ∈ N) :
    sweep H n (atom n f) ∈ N := by
  rw [sweep_atom]
  refine all_atoms (X := cyl (simplexQ n)) (n := n + 1)
    (N.comap (act (cylMap f ≫ H) (n + 1))) ?_ (templateQ n)
  intro g
  change act (cylMap f ≫ H) (n + 1) (atom (n + 1) g) ∈ N
  rw [atom_act]
  exact h g

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
