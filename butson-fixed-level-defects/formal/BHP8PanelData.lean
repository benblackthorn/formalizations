module

public import BHP8SheetInput
public import BHP8PanelK
public import BHP8PanelL
public import BHP8PanelM
public import BHP8PanelR
public import BHP8PanelW
public import BHP8PanelJ
public import BHP8PanelR2
public import BHP8PanelW2
public import BHP8PanelJ2
public import BHP8PanelT1
public import BHP8PanelT2
public import BHP8PanelT3

public section

namespace Butson.EightMoment.Exact.Packet

open Butson.EightGap.Spin.RowCheck (Prefix chunk)

/-- Exact matrices for both rotation blocks and the order-four action on their complement. -/
@[expose] def panel : Panels :=
  ⟨BoardK.sheet,
   BoardL.sheet,
   BoardM.sheet,
   BoardR.sheet,
   BoardW.sheet,
   BoardJ.sheet,
   BoardR2.sheet,
   BoardW2.sheet,
   BoardJ2.sheet,
   BoardT1.sheet,
   BoardT2.sheet,
   BoardT3.sheet⟩

namespace Operands

/-- Projection onto the first rank-nine rotation block. -/
@[expose] def sheetK : Sheet := panel.K
/-- Projection onto the second rank-nine rotation block. -/
@[expose] def sheetL : Sheet := panel.L
/-- Projection onto the rank-eighteen complement of the rotation blocks. -/
@[expose] def sheetM : Sheet := panel.M
/-- Apply the untwisted Berezin operator to the complementary projection. -/
@[expose] def stepM : Sheet := (product (letter 1) panel.M)
/-- Apply the exponent-three twist to the complementary projection. -/
@[expose] def thirdM : Sheet := (product (letter Rotation.three) panel.M)
/-- Third iterate on the complement, also the proposed inverse of the first iterate. -/
@[expose] def sheetT₃ : Sheet := panel.T₃
/-- Rank-three first-axis projection in the first rotation block. -/
@[expose] def sheetR : Sheet := panel.R
/-- Isometry from the first axis to the second in the first block, extended by zero. -/
@[expose] def sheetW : Sheet := panel.W
/-- Rank-three first-axis projection in the second rotation block. -/
@[expose] def sheetR₂ : Sheet := panel.R₂
/-- Isometry from the first axis to the second in the second block, extended by zero. -/
@[expose] def sheetW₂ : Sheet := panel.W₂

end Operands

/-- Equality after clearing denominators on row `(i,j)` and the six columns starting with `k`. -/
def row (A B : Sheet) (i j k : Fin 6) : Prop :=
  Prefix (side A B) (side B A) ((i,j),k) 6

theorem halves (A B : Sheet) (i j k : Fin 6)
    (a : chunk (side A B) (side B A) ((i,j),k) 0 3 = true)
    (b : chunk (side A B) (side B A) ((i,j),k) 3 3 = true) :
    row A B i j k := two_halves A B ((i,j),k) a b

theorem cover (A B : Sheet) (h : ∀ i j k : Fin 6, row A B i j k) :
    EqualRows A B :=
  fun p => h p.1.1 p.1.2 p.2

end Butson.EightMoment.Exact.Packet
