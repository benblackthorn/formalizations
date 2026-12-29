module

public import RFT41OrdinaryCylFill

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- Chains one degree higher in the cylinder of the standard simplex. -/
abbrev ModelQ (n : ℕ) : Type u := cq (cyl (simplexQ.{u} n)) (n + 1)

/-- Prism operator obtained by transporting a cylinder chain along simplices. -/
noncomputable abbrev rawPrism (n : ℕ) (p : ModelQ.{u} n) (X : TopCat.{u}) :
    cq X n →ₗ[ℚ] cq (cyl X) (n + 1) :=
  extend n (fun f => act (cylMap f) (n + 1) p)

theorem raw_atom (n : ℕ) (p : ModelQ.{u} n) (x : simplexQ.{u} n ⟶ X) :
    rawPrism n p X (atom n x) = act (cylMap x) (n + 1) p :=
  extend_atom (fun y => act (cylMap y) (n + 1) p) x

theorem raw_act (n : ℕ) (p : ModelQ.{u} n) (f : X ⟶ Y) (x : cq X n) :
    rawPrism n p Y (act f n x) = act (cylMap f) (n + 1) (rawPrism n p X x) := by
  suffices (rawPrism n p Y).comp (act f n) =
      (act (cylMap f) (n + 1)).comp (rawPrism n p X) from DFunLike.congr_fun this x
  apply atom_ext
  intro a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, atom_act, raw_atom, raw_atom,
    cyl_comp, act_comp]

theorem raw_boundary (n : ℕ) (p : ModelQ.{u} n)
    (g : ∀ X : TopCat.{u}, cq X n →ₗ[ℚ] cq (cyl X) n)
    (nat : ∀ (X Y : TopCat.{u}) (f : X ⟶ Y) (x : cq X n),
      g Y (act f n x) = act (cylMap f) n (g X x))
    (h : bd (cyl (simplexQ n)) n p = g (simplexQ n) (basic n)) (x : cq X n) :
    bd (cyl X) n (rawPrism n p X x) = g X x := by
  suffices (bd (cyl X) n).comp (rawPrism n p X) = g X from DFunLike.congr_fun this x
  apply atom_ext
  intro a
  rw [LinearMap.comp_apply, raw_atom, bd_act, h, ← nat, basic_act]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
