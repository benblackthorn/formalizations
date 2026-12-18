module

public import ConductorDescent.Further.AtFortyFour.Lifts.Pairs

/-!
# The cyclic group, pattern 5

Indices refer to `Layouts`. The period identifies two sites above each quotient site.
-/

public section

namespace ConductorDescent.FortyFour.Lift

namespace Cyclic5

/-- Two means and 22 deviations for the paired cyclic layout with `F = 13` and `E = 02`. -/
def change : Change where
  forward :=
    [⟨0,0x1000004⟩, ⟨0,0x400001000⟩, ⟨0x800000,2⟩, ⟨0x1000000,4⟩, ⟨0x400000000,0x1000⟩,
     ⟨0x2000000,8⟩, ⟨0x4000000,16⟩, ⟨0x8000000,32⟩, ⟨0x10000000,64⟩, ⟨0x20000000,128⟩,
     ⟨0x40000000,256⟩, ⟨0x80000000,512⟩, ⟨0x100000000,1024⟩, ⟨0x200000000,0x800⟩,
     ⟨0x800000000,0x2000⟩, ⟨0x1000000000,0x4000⟩, ⟨0x2000000000,0x8000⟩,
     ⟨0x4000000000,0x10000⟩, ⟨0x8000000000,0x20000⟩, ⟨0x10000000000,0x40000⟩,
     ⟨0x20000000000,0x80000⟩, ⟨0x40000000000,0x100000⟩, ⟨0x80000000000,0x200000⟩,
     ⟨0x100000000000,0x400000⟩]
  inverse :=
    [⟨8,0⟩, ⟨18,0⟩, ⟨66,0⟩, ⟨128,0⟩, ⟨258,0⟩, ⟨514,0⟩, ⟨0x402,0⟩, ⟨0x800,0⟩, ⟨0x1000,0⟩,
     ⟨0x2000,0⟩, ⟨0x4002,0⟩, ⟨36,0⟩, ⟨0x8004,0⟩, ⟨0x10000,0⟩, ⟨0x20004,0⟩, ⟨0x40004,0⟩,
     ⟨0x80004,0⟩, ⟨0x100000,0⟩, ⟨0x200000,0⟩, ⟨0x400000,0⟩, ⟨0x800004,0⟩, ⟨0x1000000,0⟩, ⟨0,8⟩,
     ⟨2,16⟩, ⟨2,64⟩, ⟨0,128⟩, ⟨2,256⟩, ⟨2,512⟩, ⟨2,1024⟩, ⟨0,0x800⟩, ⟨0,0x1000⟩, ⟨0,0x2000⟩,
     ⟨2,0x4000⟩, ⟨4,32⟩, ⟨4,0x8000⟩, ⟨0,0x10000⟩, ⟨4,0x20000⟩, ⟨4,0x40000⟩, ⟨4,0x80000⟩,
     ⟨0,0x100000⟩, ⟨0,0x200000⟩, ⟨0,0x400000⟩, ⟨4,0x800000⟩, ⟨0,0x1000000⟩]
  proof :=
    [⟨0x800000100e25,0x84000⟩, ⟨0,0⟩, ⟨0x10c3c6,0xa0410⟩, ⟨0x8000000701d5,0x188e20⟩,
     ⟨0x1941c2,0x20830⟩, ⟨0x1908d0,0x268026⟩, ⟨0x2008e0,0x1bc100⟩, ⟨0x8000000801c1,0x27cc22⟩,
     ⟨0x800000340841,0x247a6⟩, ⟨0x8000000a0201,0x1485b6⟩, ⟨0x168434,0x14bc2⟩, ⟨0,0⟩,
     ⟨0x110804,0x44432⟩, ⟨0xc001,0x8000001f0056⟩, ⟨0x100c6,0x22ce20⟩, ⟨0x200102,0x188604⟩,
     ⟨0x240724,0x1c810⟩, ⟨0x1407a1,0x80000021c842⟩, ⟨0x80fa5,0x800000238000⟩,
     ⟨0x270211,0x800000108c26⟩, ⟨0xa0b24,0x2104d0⟩, ⟨0x320985,0x800000058460⟩,
     ⟨0x800000100e25,0x84000⟩, ⟨0,0⟩, ⟨0x10c3c6,0xa0410⟩, ⟨0x8000000701d5,0x188e20⟩,
     ⟨0x1941c2,0x20830⟩, ⟨0x1908d0,0x268026⟩, ⟨0x2008e0,0x1bc100⟩, ⟨0x8000000801c1,0x27cc22⟩,
     ⟨0x800000340841,0x247a6⟩, ⟨0x8000000a0201,0x1485b6⟩, ⟨0x168434,0x14bc2⟩, ⟨0,0⟩,
     ⟨0x110804,0x44432⟩, ⟨0xc001,0x8000001f0056⟩, ⟨0x100c6,0x22ce20⟩, ⟨0x200102,0x188604⟩,
     ⟨0x240724,0x1c810⟩, ⟨0x1407a1,0x80000021c842⟩, ⟨0x80fa5,0x800000238000⟩,
     ⟨0x270211,0x800000108c26⟩, ⟨0xa0b24,0x2104d0⟩, ⟨0x320985,0x800000058460⟩]

theorem valid : ∀ i : Fin 44, change.agrees true
    (marks 5) i.val := by
  decide +kernel

/-- An equation excluding every terminal choice of two means and three deviation squares. -/
def terminal : Sweep where
  d := 2
  binary := 3
  proof :=
    [⟨0,⟨0x611e0184784,0x18620c618832⟩⟩]
  keep :=
    []

theorem terminal_ok : terminal.check
    (squares change true true (marks 5)) := by
  decide +kernel

theorem stop {h : Board} (eq : Rules true true (marks 5) h) : False := by
  have hz := satisfies change valid eq
  exact Grid.empty (Sweep.screen terminal_ok (change.param_zero h) hz) rfl

/-- A square test retaining 36 projected rows for the two means and three deviation squares. -/
def projected : Sweep where
  d := 2
  binary := 3
  proof :=
    [⟨16,⟨0xb81402e0501,0x10280040a0⟩⟩]
  keep :=
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23, 24, 25, 26, 36, 37, 38, 39, 40, 41, 42,
     43, 44, 54, 55, 56, 57, 58, 59, 60, 61, 62]

theorem projected_ok : projected.check
    (squares change true false (marks 5)) := by
  decide +kernel

/-- One combination of projected equations per site for reducing the squared difference across
fibres two apart. -/
def eliminate : Table :=
  [⟨0,0⟩, ⟨0,0⟩, ⟨0x12144048510,0xa1200284800⟩, ⟨0x3a1400e8500,0xc008c300232⟩,
   ⟨0xda1303684c4,0x21284084a12⟩, ⟨0x1284004a10,0x5a0701681c4⟩, ⟨0x492701249c0,0x10080040204⟩,
   ⟨0x9620c258834,0x81700205c0⟩, ⟨0x42020108082,0x352800d4a04⟩, ⟨0x4008c100232,0x8a120228480⟩,
   ⟨0x180000602,0x6a0741a81d0⟩, ⟨0,0⟩, ⟨0x2a2b00a8ac6,0xd1144344510⟩,
   ⟨0xb81402e0501,0x10280040a0⟩, ⟨0x16088058224,0x291700a45c0⟩, ⟨0x890302240c4,0x26288098a20⟩,
   ⟨0x281740a05d4,0x6288018a20⟩, ⟨0xd00283400a7,0x9140024500⟩, ⟨0x720081c8023,0x891e4224794⟩,
   ⟨0x410381040e1,0x181c0060700⟩, ⟨0x4d378134de2,4⟩, ⟨0x20020080081,0x40040100100⟩, ⟨0,0⟩,
   ⟨0,0⟩, ⟨0x12144048510,0xa1200284800⟩, ⟨0x3a1400e8500,0xc008c300232⟩,
   ⟨0xda1303684c4,0x21284084a12⟩, ⟨0x1284004a10,0x5a0701681c4⟩, ⟨0x492701249c0,0x10080040204⟩,
   ⟨0x9620c258834,0x81700205c0⟩, ⟨0x42020108082,0x352800d4a04⟩, ⟨0x4008c100232,0x8a120228480⟩,
   ⟨0x180000602,0x6a0741a81d0⟩, ⟨0,0⟩, ⟨0x2a2b00a8ac6,0xd1144344510⟩,
   ⟨0xb81402e0501,0x10280040a0⟩, ⟨0x16088058224,0x291700a45c0⟩, ⟨0x890302240c4,0x26288098a20⟩,
   ⟨0x281740a05d4,0x6288018a20⟩, ⟨0xd00283400a7,0x9140024500⟩, ⟨0x720081c8023,0x891e4224794⟩,
   ⟨0x410381040e1,0x181c0060700⟩, ⟨0x4d378134de2,4⟩, ⟨0x20020080081,0x40040100100⟩]

theorem checked : ∀ x, change.checked true 5 projected eliminate x := by
  decide +kernel

theorem paired {h : Board} (eq : Rules true false (marks 5) h) :
    Paired true 5 h := by
  exact Change.paired valid eq projected_ok checked

end Cyclic5

end ConductorDescent.FortyFour.Lift
