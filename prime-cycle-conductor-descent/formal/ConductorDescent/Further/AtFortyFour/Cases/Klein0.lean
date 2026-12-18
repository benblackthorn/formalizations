module

public import ConductorDescent.Further.AtFortyFour.Lifts.Pairs

/-!
# The Klein group, pattern 0

Indices refer to `Layouts`. The period identifies two sites above each quotient site.
-/

public section

namespace ConductorDescent.FortyFour.Lift

namespace Klein0

/-- Two means and 22 deviations for the paired Klein layout with `F = 23` and `E = 01`. -/
def change : Change where
  forward :=
    [⟨0,0x2004⟩, ⟨0,0x400800000⟩, ⟨0x1000,2⟩, ⟨0x2000,4⟩, ⟨0x400000000,0x800000⟩, ⟨0x4000,8⟩,
     ⟨0x8000,16⟩, ⟨0x10000,32⟩, ⟨0x20000,64⟩, ⟨0x40000,128⟩, ⟨0x80000,256⟩, ⟨0x100000,512⟩,
     ⟨0x200000,1024⟩, ⟨0x400000,0x800⟩, ⟨0x800000000,0x1000000⟩, ⟨0x1000000000,0x2000000⟩,
     ⟨0x2000000000,0x4000000⟩, ⟨0x4000000000,0x8000000⟩, ⟨0x8000000000,0x10000000⟩,
     ⟨0x10000000000,0x20000000⟩, ⟨0x20000000000,0x40000000⟩, ⟨0x40000000000,0x80000000⟩,
     ⟨0x80000000000,0x100000000⟩, ⟨0x100000000000,0x200000000⟩]
  inverse :=
    [⟨8,0⟩, ⟨18,0⟩, ⟨66,0⟩, ⟨128,0⟩, ⟨258,0⟩, ⟨514,0⟩, ⟨0x402,0⟩, ⟨0x800,0⟩, ⟨0x1000,0⟩,
     ⟨0x2000,0⟩, ⟨0x4002,0⟩, ⟨0,8⟩, ⟨2,16⟩, ⟨2,64⟩, ⟨0,128⟩, ⟨2,256⟩, ⟨2,512⟩, ⟨2,1024⟩,
     ⟨0,0x800⟩, ⟨0,0x1000⟩, ⟨0,0x2000⟩, ⟨2,0x4000⟩, ⟨36,0⟩, ⟨0x8004,0⟩, ⟨0x10000,0⟩,
     ⟨0x20004,0⟩, ⟨0x40004,0⟩, ⟨0x80004,0⟩, ⟨0x100000,0⟩, ⟨0x200000,0⟩, ⟨0x400000,0⟩,
     ⟨0x800004,0⟩, ⟨0x1000000,0⟩, ⟨4,32⟩, ⟨4,0x8000⟩, ⟨0,0x10000⟩, ⟨4,0x20000⟩, ⟨4,0x40000⟩,
     ⟨4,0x80000⟩, ⟨0,0x100000⟩, ⟨0,0x200000⟩, ⟨0,0x400000⟩, ⟨4,0x800000⟩, ⟨0,0x1000000⟩]
  proof :=
    [⟨0x4000080000e25,0x42000000⟩, ⟨0,0⟩, ⟨0x860003c6,0x50000410⟩,
     ⟨0x40000380001d5,0xc4000e20⟩, ⟨0xca0001c2,0x10000830⟩, ⟨0xc80008d0,0x134000026⟩,
     ⟨0x1000008e0,0xde000100⟩, ⟨0x40000400001c1,0x13e000c22⟩, ⟨0x40001a0000841,0x120007a6⟩,
     ⟨0x4000050000201,0xa40005b6⟩, ⟨0xb4000434,0xa000bc2⟩, ⟨0x4000080000e25,0x42000000⟩, ⟨0,0⟩,
     ⟨0x860003c6,0x50000410⟩, ⟨0x40000380001d5,0xc4000e20⟩, ⟨0xca0001c2,0x10000830⟩,
     ⟨0xc80008d0,0x134000026⟩, ⟨0x1000008e0,0xde000100⟩, ⟨0x40000400001c1,0x13e000c22⟩,
     ⟨0x40001a0000841,0x120007a6⟩, ⟨0x4000050000201,0xa40005b6⟩, ⟨0xb4000434,0xa000bc2⟩, ⟨0,0⟩,
     ⟨0x88000804,0x22000432⟩, ⟨0x6000001,0x40000f8000056⟩, ⟨0x80000c6,0x116000e20⟩,
     ⟨0x100000102,0xc4000604⟩, ⟨0x120000724,0xe000810⟩, ⟨0xa00007a1,0x400010e000842⟩,
     ⟨0x40000fa5,0x400011c000000⟩, ⟨0x138000211,0x4000084000c26⟩, ⟨0x50000b24,0x1080004d0⟩,
     ⟨0x190000985,0x400002c000460⟩, ⟨0,0⟩, ⟨0x88000804,0x22000432⟩,
     ⟨0x6000001,0x40000f8000056⟩, ⟨0x80000c6,0x116000e20⟩, ⟨0x100000102,0xc4000604⟩,
     ⟨0x120000724,0xe000810⟩, ⟨0xa00007a1,0x400010e000842⟩, ⟨0x40000fa5,0x400011c000000⟩,
     ⟨0x138000211,0x4000084000c26⟩, ⟨0x50000b24,0x1080004d0⟩, ⟨0x190000985,0x400002c000460⟩]

theorem valid : ∀ i : Fin 44, change.agrees false
    (marks 0) i.val := by
  decide +kernel

/-- An equation excluding every terminal choice of two means and three deviation squares. -/
def terminal : Sweep where
  d := 2
  binary := 3
  proof :=
    [⟨0,⟨0x610c23c0784,0x18630c418832⟩⟩]
  keep :=
    []

theorem terminal_ok : terminal.check
    (squares change false true (marks 0)) := by
  decide +kernel

theorem stop {h : Board} (eq : Rules false true (marks 0) h) : False := by
  have hz := satisfies change valid eq
  exact Grid.empty (Sweep.screen terminal_ok (change.param_zero h) hz) rfl

/-- A square test retaining 36 projected rows for the two means and three deviation squares. -/
def projected : Sweep where
  d := 2
  binary := 3
  proof :=
    [⟨16,⟨0xb8170280501,0x10020500a0⟩⟩]
  keep :=
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23, 24, 25, 26, 36, 37, 38, 39, 40, 41, 42,
     43, 44, 54, 55, 56, 57, 58, 59, 60, 61, 62]

theorem projected_ok : projected.check
    (squares change false false (marks 0)) := by
  decide +kernel

/-- One combination of projected equations per site for reducing the squared difference under
translation by fibre index one. -/
def eliminate : Table :=
  [⟨0,0⟩, ⟨0,0⟩, ⟨0x12024288510,0xa1142400800⟩, ⟨0x3a074280500,0xc0180118232⟩,
   ⟨0xda1b42604c4,0x21042508a12⟩, ⟨0x1002508a10,0x5a0b40e01c4⟩, ⟨0x490924e09c0,0x10020100204⟩,
   ⟨0x9612c418834,0x80102e05c0⟩, ⟨0x42084040082,0x3506a500a04⟩, ⟨0x40080118232,0x8a114240480⟩,
   ⟨0x300602,0x6a0d40e81d0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0x12024288510,0xa1142400800⟩,
   ⟨0x3a074280500,0xc0180118232⟩, ⟨0xda1b42604c4,0x21042508a12⟩, ⟨0x1002508a10,0x5a0b40e01c4⟩,
   ⟨0x490924e09c0,0x10020100204⟩, ⟨0x9612c418834,0x80102e05c0⟩, ⟨0x42084040082,0x3506a500a04⟩,
   ⟨0x40080118232,0x8a114240480⟩, ⟨0x300602,0x6a0d40e81d0⟩, ⟨0,0⟩,
   ⟨0x2a054560ac6,0xd11a2288510⟩, ⟨0xb8170280501,0x10020500a0⟩, ⟨0x1602c110224,0x290522e05c0⟩,
   ⟨0x891120600c4,0x2604c510a20⟩, ⟨0x280502e85d4,0x600c510a20⟩, ⟨0xd01a00500a7,0x9012280500⟩,
   ⟨0x720e4010023,0x891123c8794⟩, ⟨0x410820700e1,0x18030380700⟩, ⟨0x4d09a6f0de2,4⟩,
   ⟨0x20040040081,0x40080080100⟩, ⟨0,0⟩, ⟨0x2a054560ac6,0xd11a2288510⟩,
   ⟨0xb8170280501,0x10020500a0⟩, ⟨0x1602c110224,0x290522e05c0⟩, ⟨0x891120600c4,0x2604c510a20⟩,
   ⟨0x280502e85d4,0x600c510a20⟩, ⟨0xd01a00500a7,0x9012280500⟩, ⟨0x720e4010023,0x891123c8794⟩,
   ⟨0x410820700e1,0x18030380700⟩, ⟨0x4d09a6f0de2,4⟩, ⟨0x20040040081,0x40080080100⟩]

theorem checked : ∀ x, change.checked false 0 projected eliminate x := by
  decide +kernel

theorem paired {h : Board} (eq : Rules false false (marks 0) h) :
    Paired false 0 h := by
  exact Change.paired valid eq projected_ok checked

end Klein0

end ConductorDescent.FortyFour.Lift
