module

public import Cyc22PaleyEightNoSpareExtension

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

variable {U V : Shore} {q : C22ProjectiveRoot} {A B : Signal}

theorem add_even (p : (U,V) ∈ positiveSites q 8 9) (e : On q U V A B)
    {t : F} (ht : t ∉ keys V 0) (hs : ft q (A+B) t = 0) : (U,V) ∈ deleted := by
  let W := pack (insert t (keys V 0)) (keys V 1)
  have h : V ⊆ W := by
    apply recover
    · dsimp only [W]
      rw [pack_even]
      exact Finset.subset_insert _ _
    dsimp only [W]
    rw [pack_odd]
  have c : W.card = V.card + 1 := by
    dsimp only [W]
    rw [pack_size,Finset.card_insert_of_notMem ht,← key_total V]
    omega
  apply extend (A := A) (B := B) p h c
  unfold On
  dsimp only [W]
  rw [pack_even,pack_odd]
  refine ⟨e.left,e.right,?_,e.minus,e.nontrivial⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h₀
  · exact hs
  exact e.plus x h₀

theorem add_odd (p : (U,V) ∈ positiveSites q 8 9) (e : On q U V A B)
    {t : F} (ht : t ∉ keys V 1) (hs : ft q (A-B) t = 0) : (U,V) ∈ deleted := by
  let W := pack (keys V 0) (insert t (keys V 1))
  have h : V ⊆ W := by
    apply recover
    · dsimp only [W]
      rw [pack_even]
    dsimp only [W]
    rw [pack_odd]
    exact Finset.subset_insert _ _
  have c : W.card = V.card + 1 := by
    dsimp only [W]
    rw [pack_size,Finset.card_insert_of_notMem ht,← key_total V]
    omega
  apply extend (A := A) (B := B) p h c
  unfold On
  dsimp only [W]
  rw [pack_even,pack_odd]
  refine ⟨e.left,e.right,e.plus,?_,e.nontrivial⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h₁
  · exact hs
  exact e.minus x h₁

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
