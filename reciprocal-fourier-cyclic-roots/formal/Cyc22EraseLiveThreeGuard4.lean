module

public import Cyc22EraseLiveThreeReach

public section

/- Each closed guard below has one universal 11-key variable. The address
   is not supplied; the missing row dyad is recovered from u and v. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators
open Moment

/-- Decision procedure for the explicit list of known recovery tickets. -/
local instance knownDec (k : Ticket) : Decidable (Known k) := by
  unfold Known
  repeat' first | refine @instDecidableOr _ _ ?_ ?_ | infer_instance

/-- Decision procedure for the five moment checks on recovered pairs. -/
local instance decFive (r : Dyad) (t s : Triad) (u v : Axis) :
    Decidable (fiveChecks r t s u v) := by unfold fiveChecks; infer_instance

/-- Known-ticket requirement for ordered pairs passing all five checks. -/
@[expose] def rail (d : Scene) (u : Axis) : Prop :=
  ∀ v : Axis, u.val < v.val →
    let t := core (I d.1)
    let s := core d.2
    let r := recover t s u v
    r.1.val < r.2.val → r.1 ≠ 0 → r.1 ≠ 1 →
      fiveChecks r t s u v → Known (d,u,v,r)

private theorem r02 : rail (2,3,4,7) 2 := by unfold rail; decide +kernel
private theorem r03 : rail (2,3,4,7) 3 := by unfold rail; decide +kernel
private theorem r04 : rail (2,3,4,7) 4 := by unfold rail; decide +kernel
private theorem r05 : rail (2,3,4,7) 5 := by unfold rail; decide +kernel
private theorem r06 : rail (2,3,4,7) 6 := by unfold rail; decide +kernel
private theorem r07 : rail (2,3,4,7) 7 := by unfold rail; decide +kernel
private theorem r08 : rail (2,3,4,7) 8 := by unfold rail; decide +kernel
private theorem r09 : rail (2,3,4,7) 9 := by unfold rail; decide +kernel

private theorem r12 : rail (2,3,5,6) 2 := by unfold rail; decide +kernel
private theorem r13 : rail (2,3,5,6) 3 := by unfold rail; decide +kernel
private theorem r14 : rail (2,3,5,6) 4 := by unfold rail; decide +kernel
private theorem r15 : rail (2,3,5,6) 5 := by unfold rail; decide +kernel
private theorem r16 : rail (2,3,5,6) 6 := by unfold rail; decide +kernel
private theorem r17 : rail (2,3,5,6) 7 := by unfold rail; decide +kernel
private theorem r18 : rail (2,3,5,6) 8 := by unfold rail; decide +kernel
private theorem r19 : rail (2,3,5,6) 9 := by unfold rail; decide +kernel

private theorem r22 : rail (2,6,9,10) 2 := by unfold rail; decide +kernel
private theorem r23 : rail (2,6,9,10) 3 := by unfold rail; decide +kernel
private theorem r24 : rail (2,6,9,10) 4 := by unfold rail; decide +kernel
private theorem r25 : rail (2,6,9,10) 5 := by unfold rail; decide +kernel
private theorem r26 : rail (2,6,9,10) 6 := by unfold rail; decide +kernel
private theorem r27 : rail (2,6,9,10) 7 := by unfold rail; decide +kernel
private theorem r28 : rail (2,6,9,10) 8 := by unfold rail; decide +kernel
private theorem r29 : rail (2,6,9,10) 9 := by unfold rail; decide +kernel

private theorem r32 : rail (2,7,8,10) 2 := by unfold rail; decide +kernel
private theorem r33 : rail (2,7,8,10) 3 := by unfold rail; decide +kernel
private theorem r34 : rail (2,7,8,10) 4 := by unfold rail; decide +kernel
private theorem r35 : rail (2,7,8,10) 5 := by unfold rail; decide +kernel
private theorem r36 : rail (2,7,8,10) 6 := by unfold rail; decide +kernel
private theorem r37 : rail (2,7,8,10) 7 := by unfold rail; decide +kernel
private theorem r38 : rail (2,7,8,10) 8 := by unfold rail; decide +kernel
private theorem r39 : rail (2,7,8,10) 9 := by unfold rail; decide +kernel

private theorem r42 : rail (3,2,4,9) 2 := by unfold rail; decide +kernel
private theorem r43 : rail (3,2,4,9) 3 := by unfold rail; decide +kernel
private theorem r44 : rail (3,2,4,9) 4 := by unfold rail; decide +kernel
private theorem r45 : rail (3,2,4,9) 5 := by unfold rail; decide +kernel
private theorem r46 : rail (3,2,4,9) 6 := by unfold rail; decide +kernel
private theorem r47 : rail (3,2,4,9) 7 := by unfold rail; decide +kernel
private theorem r48 : rail (3,2,4,9) 8 := by unfold rail; decide +kernel
private theorem r49 : rail (3,2,4,9) 9 := by unfold rail; decide +kernel

private theorem r52 : rail (3,2,5,8) 2 := by unfold rail; decide +kernel
private theorem r53 : rail (3,2,5,8) 3 := by unfold rail; decide +kernel
private theorem r54 : rail (3,2,5,8) 4 := by unfold rail; decide +kernel
private theorem r55 : rail (3,2,5,8) 5 := by unfold rail; decide +kernel
private theorem r56 : rail (3,2,5,8) 6 := by unfold rail; decide +kernel
private theorem r57 : rail (3,2,5,8) 7 := by unfold rail; decide +kernel
private theorem r58 : rail (3,2,5,8) 8 := by unfold rail; decide +kernel
private theorem r59 : rail (3,2,5,8) 9 := by unfold rail; decide +kernel

private theorem r62 : rail (3,2,6,7) 2 := by unfold rail; decide +kernel
private theorem r63 : rail (3,2,6,7) 3 := by unfold rail; decide +kernel
private theorem r64 : rail (3,2,6,7) 4 := by unfold rail; decide +kernel
private theorem r65 : rail (3,2,6,7) 5 := by unfold rail; decide +kernel
private theorem r66 : rail (3,2,6,7) 6 := by unfold rail; decide +kernel
private theorem r67 : rail (3,2,6,7) 7 := by unfold rail; decide +kernel
private theorem r68 : rail (3,2,6,7) 8 := by unfold rail; decide +kernel
private theorem r69 : rail (3,2,6,7) 9 := by unfold rail; decide +kernel

private theorem r72 : rail (3,4,5,6) 2 := by unfold rail; decide +kernel
private theorem r73 : rail (3,4,5,6) 3 := by unfold rail; decide +kernel
private theorem r74 : rail (3,4,5,6) 4 := by unfold rail; decide +kernel
private theorem r75 : rail (3,4,5,6) 5 := by unfold rail; decide +kernel
private theorem r76 : rail (3,4,5,6) 6 := by unfold rail; decide +kernel
private theorem r77 : rail (3,4,5,6) 7 := by unfold rail; decide +kernel
private theorem r78 : rail (3,4,5,6) 8 := by unfold rail; decide +kernel
private theorem r79 : rail (3,4,5,6) 9 := by unfold rail; decide +kernel

private theorem r82 : rail (3,7,9,10) 2 := by unfold rail; decide +kernel
private theorem r83 : rail (3,7,9,10) 3 := by unfold rail; decide +kernel
private theorem r84 : rail (3,7,9,10) 4 := by unfold rail; decide +kernel
private theorem r85 : rail (3,7,9,10) 5 := by unfold rail; decide +kernel
private theorem r86 : rail (3,7,9,10) 6 := by unfold rail; decide +kernel
private theorem r87 : rail (3,7,9,10) 7 := by unfold rail; decide +kernel
private theorem r88 : rail (3,7,9,10) 8 := by unfold rail; decide +kernel
private theorem r89 : rail (3,7,9,10) 9 := by unfold rail; decide +kernel

theorem rails {d : Scene} {u : Axis} (scr : Screen d)
    (key : u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9) : rail d u := by
  rcases scr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r02
    · exact r03
    · exact r04
    · exact r05
    · exact r06
    · exact r07
    · exact r08
    · exact r09
  · rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r12
    · exact r13
    · exact r14
    · exact r15
    · exact r16
    · exact r17
    · exact r18
    · exact r19
  · rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r22
    · exact r23
    · exact r24
    · exact r25
    · exact r26
    · exact r27
    · exact r28
    · exact r29
  · rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r32
    · exact r33
    · exact r34
    · exact r35
    · exact r36
    · exact r37
    · exact r38
    · exact r39
  · rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r42
    · exact r43
    · exact r44
    · exact r45
    · exact r46
    · exact r47
    · exact r48
    · exact r49
  · rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r52
    · exact r53
    · exact r54
    · exact r55
    · exact r56
    · exact r57
    · exact r58
    · exact r59
  · rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r62
    · exact r63
    · exact r64
    · exact r65
    · exact r66
    · exact r67
    · exact r68
    · exact r69
  · rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r72
    · exact r73
    · exact r74
    · exact r75
    · exact r76
    · exact r77
    · exact r78
    · exact r79
  · rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r82
    · exact r83
    · exact r84
    · exact r85
    · exact r86
    · exact r87
    · exact r88
    · exact r89

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
