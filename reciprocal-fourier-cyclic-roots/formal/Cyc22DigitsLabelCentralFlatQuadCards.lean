module

public import Cyc22DigitsLabelCentralFlatQuadTicket

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The fixed affine types of actual minority quadruples. -/
abbrev shapeIndex (i : Fin 4) : Fin 9 := ⟨i.val,by omega⟩
/-- Four explicit quartet representatives for the jet calculation. -/
abbrev cloud (i : Fin 4) : Quartet :=
  ![(1,![10,2,9]),(1,![10,3,8]),(0,![1,2,8]),(1,![2,3,5])] i

theorem cloud_tag (i : Fin 4) : positions (cloud i) = plainSeed (shapeIndex i) := by
  fin_cases i <;> rfl

theorem cloud_clean (i : Fin 4) : Separated (cloud i) := by fin_cases i <;> decide

/-- Quartet with three integer words and directed and reverse counts. -/
structure Card4 where
  /-- Quartet of sites on this card. -/
  t : Quartet
  /-- Integer word used in the forward ticket. -/
  z : Four ℤ
  /-- First integer word used in the reverse ticket. -/
  l : Four ℤ
  /-- Second integer word used in the reverse ticket. -/
  m : Four ℤ
  /-- First coordinate of the forward card bin. -/
  first : ℕ
  /-- First coordinate of the reverse card bin. -/
  opposite : ℕ
  /-- Overlap count in the second coordinate of the reverse bin. -/
  overlap : ℕ

/-- Finite table of quartet cards with its width. -/
structure Deck where
  /-- Number of quartet cards in the table. -/
  width : ℕ
  /-- Quartet card at each valid table index. -/
  cards : Fin width → Card4

/-- Zero word in the distinguished coordinate and all three other coordinates. -/
abbrev blank4 : Four ℤ := (0,![0,0,0])

/-- Rows of central-quad-signed.stdout.txt. The sign and order
of a displayed certificate are part of its independent test. -/
abbrev deck : Fin 4 → Deck :=
  ![⟨8,![⟨(0,![1,3,9]),(0,![1,-1,0]),(1,![4,1,-6]),(3,![4,-1,-2]),2,0,0⟩,
      ⟨(0,![2,8,10]),(-1,![0,0,1]),(1,![-6,1,4]),(-3,![2,1,-4]),2,0,0⟩,
      ⟨(2,![3,5,6]),(0,![1,0,-1]),(0,![0,-4,4]),(0,![0,0,0]),2,2,1⟩,
      ⟨(1,![4,7,10]),(-2,![2,-1,1]),(-8,![-2,2,8]),(0,![2,2,0]),0,0,0⟩,
      ⟨(2,![4,7,9]),(-1,![1,0,0]),(-4,![1,-1,4]),(0,![-3,-3,0]),2,0,0⟩,
      ⟨(3,![4,7,8]),(0,![0,1,-1]),(8,![4,-4,-8]),(0,![4,4,0]),2,0,0⟩,
      ⟨(4,![5,6,7]),(-1,![1,1,-1]),(0,![8,-8,0]),(0,![0,0,0]),0,2,1⟩,
      ⟨(5,![6,8,9]),(-1,![0,1,0]),(4,![-4,0,0]),(0,![0,0,0]),2,2,1⟩]⟩,
    ⟨6,![⟨(0,![2,5,7]),(0,![1,0,-1]),(-8,![12,-8,4]),(0,![4,0,4]),2,0,0⟩,
      ⟨(2,![3,6,7]),(-1,![0,0,1]),(6,![-8,-8,10]),(-2,![0,0,-2]),2,0,0⟩,
      ⟨(0,![4,6,9]),(-1,![0,1,0]),(-8,![4,-8,12]),(0,![-4,0,-4]),2,0,0⟩,
      ⟨(2,![4,7,9]),(-1,![1,0,0]),(-8,![8,-8,8]),(0,![0,0,0]),2,0,1⟩,
      ⟨(1,![5,6,10]),(0,![0,1,-1]),(2,![3,-3,-2]),(-2,![1,1,-2]),2,0,0⟩,
      ⟨(4,![5,8,9]),(0,![1,-1,0]),(-10,![8,8,-6]),(-2,![0,0,-2]),2,0,0⟩]⟩,
    ⟨6,![⟨(2,![3,6,7]),(0,![1,0,-1]),(4,![-2,-6,4]),(-4,![-2,2,0]),2,0,0⟩,
      ⟨(0,![4,6,10]),(0,![0,1,-1]),(4,![-6,-8,10]),(-4,![-2,0,-2]),2,0,0⟩,
      ⟨(3,![5,8,10]),(-1,![0,1,0]),(-6,![8,4,-6]),(-2,![4,4,-2]),2,0,0⟩,
      ⟨(4,![5,7,8]),(-1,![1,0,0]),(-6,![8,-6,4]),(-2,![4,-2,4]),2,0,0⟩,
      ⟨(5,![6,8,9]),(0,![1,-1,0]),(0,![6,-12,6]),(4,![2,4,2]),2,0,0⟩,
      ⟨(1,![7,9,10]),(-1,![0,0,1]),(-12,![-2,10,4]),(-4,![-2,2,0]),2,0,0⟩]⟩,
    ⟨13,![⟨(0,![2,6,8]),(0,![0,1,-1]),(-2,![-4,10,-4]),(2,![4,2,4]),2,0,0⟩,
      ⟨(1,![3,4,6]),(0,![1,0,-1]),(2,![-2,-3,3]),(-2,![2,3,-1]),2,0,0⟩,
      ⟨(0,![4,6,9]),(-1,![0,1,0]),(4,![4,-12,4]),(-4,![-4,-4,-4]),2,0,0⟩,
      ⟨(2,![4,5,6]),(-1,![2,1,-2]),(-2,![1,2,-1]),(0,![0,0,0]),0,0,1⟩,
      ⟨(0,![6,7,10]),(-1,![0,0,1]),(0,![8,-4,-4]),(0,![0,4,4]),2,1,0⟩,
      ⟨(1,![6,7,10]),(2,![1,-1,-2]),(0,![-8,4,4]),(0,![0,-4,-4]),0,1,0⟩,
      ⟨(2,![6,7,10]),(-1,![2,-2,1]),(0,![4,-2,-2]),(0,![0,2,2]),0,1,0⟩,
      ⟨(3,![6,7,10]),(1,![2,-2,-1]),(0,![4,-2,-2]),(0,![0,2,2]),0,1,0⟩,
      ⟨(4,![6,7,10]),(1,![1,-1,-1]),(0,![-8,4,4]),(0,![0,-4,-4]),0,1,0⟩,
      ⟨(5,![6,7,10]),(-2,![1,-1,2]),(0,![8,-4,-4]),(0,![0,4,4]),0,1,0⟩,
      ⟨(5,![6,8,9]),(-1,![1,0,0]),(-4,![6,-4,2]),(4,![-2,4,-2]),2,0,0⟩,
      ⟨(6,![7,8,10]),(-1,![1,-1,1]),(-8,![4,0,4]),(0,![-4,0,-4]),0,1,0⟩,
      ⟨(6,![7,9,10]),(0,![1,-1,0]),(-8,![4,0,4]),(0,![-4,0,-4]),2,1,0⟩]⟩]

/-- Number of cards attached to the given quartet representative. -/
abbrev nCard (i : Fin 4) := (deck i).width
/-- Card selected by representative and local index. -/
abbrev cardAt (i : Fin 4) : Fin (nCard i) → Card4 := (deck i).cards

/-- Distinctness of the quartet and both directed ticket conditions. -/
abbrev cardTest (i : Fin 4) (k : Fin (nCard i)) :=
  let p := cardAt i k
  Separated p.t ∧ Ticket (cloud i) p.t p.z blank4 p.first 1 ∧
    Ticket p.t (cloud i) p.l p.m p.opposite p.overlap

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
