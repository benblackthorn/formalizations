module

public import RFT41OrdinaryCylinder
public import RFT41OrdinaryPoint
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Tactic.Abel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

theorem cyl_contractible (n : ℕ) : ContractibleSpace (cyl (simplexQ.{u} n)) := by
  let := interval_contractible
  let := simplex_contractible.{u} n
  exact inferInstanceAs (ContractibleSpace (unitInterval × simplexQ.{u} n))

theorem contractible_bounds (hc : ContractibleSpace X) (n : ℕ)
    (x : cq X (n + 1)) (hz : bd X n x = 0) : ∃ v : cq X (n + 2), bd X (n + 1) v = x := by
  let := hc
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{u + 1}
  let := tiny_higher PUnit.{u + 1} (n + 1) (Nat.succ_ne_zero n)
  have hs : Subsingleton ((chainQ.obj X).homology (n + 1)) :=
    ⟨fun _ _ => (groupEquiv e (n + 1)).toLinearEquiv.injective (Subsingleton.elim _ _)⟩
  let := hs
  have he : (chainQ.obj X).ExactAt (n + 1) :=
    (exactAt_iff_isZero_homology _ _).mpr (ModuleCat.isZero_of_subsingleton _)
  exact (up_exact _ _).mp he x hz

theorem endpoint_homotopic (X : TopCat.{u}) :
    Nonempty (TopCat.Homotopy (side X 0) (side X 1)) :=
  ⟨⟨⟨fun p => p, continuous_id⟩, fun _ => rfl, fun _ => rfl⟩⟩

/-- The base uses unreduced chains: the endpoint *difference* bounds. -/
theorem ends_bounds (x : cq X 0) :
    ∃ v : cq (cyl X) 1, bd (cyl X) 0 v = ends X 0 x := by
  obtain ⟨H⟩ := endpoint_homotopic X
  let h : _root_.Homotopy (chainQ.map (side X 0)) (chainQ.map (side X 1)) :=
    TopCat.Homotopy.singularChainComplexFunctorObjMap H coeffQ.{u}
  have he := h.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at he
  have he' : act (side X 0) 0 x =
      bd (cyl X) 0 ((h.hom 0 1).hom x) + act (side X 1) 0 x :=
    congrArg (fun a : cq X 0 ⟶ cq (cyl X) 0 => a.hom x) he
  refine ⟨-((h.hom 0 1).hom x), ?_⟩
  rw [map_neg, ends_read, he']
  abel

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
