module

public import ConductorDescent.Further.AtFortyFour.Lifts.Uniform

/-!
# The Klein group, pattern 2

Indices refer to `Layouts`. The projection forces a common digit on each moving fibre.
-/

public section

namespace ConductorDescent.FortyFour.Lift

namespace Klein2

/-- Twelve coordinates and reconstruction identities for the Klein layout
with `F = 23` and `E = 03`. -/
def change : Change where
  forward :=
    [⟨8,4⟩, ⟨32,4⟩, ⟨64,4⟩, ⟨128,4⟩, ⟨0x2000,0x1000⟩, ⟨0x8000,0x1000⟩, ⟨0x10000,0x1000⟩,
     ⟨0x20000,0x1000⟩, ⟨4,0⟩, ⟨0x1000,0⟩, ⟨0x800000,0⟩, ⟨0x800000000,0⟩]
  inverse :=
    [⟨18,8⟩, ⟨512,0⟩, ⟨514,0⟩, ⟨4,24⟩, ⟨516,0⟩, ⟨520,0⟩, ⟨528,0⟩, ⟨10,20⟩, ⟨16,6⟩, ⟨12,2⟩,
     ⟨512,30⟩, ⟨1024,0⟩, ⟨0x420,0⟩, ⟨64,384⟩, ⟨0x440,0⟩, ⟨0x480,0⟩, ⟨0x500,0⟩, ⟨160,320⟩,
     ⟨256,96⟩, ⟨192,32⟩, ⟨1024,480⟩, ⟨288,128⟩, ⟨0x800,0⟩, ⟨0x800,32⟩, ⟨384,64⟩, ⟨0x800,64⟩,
     ⟨0x800,128⟩, ⟨0x800,256⟩, ⟨320,160⟩, ⟨96,256⟩, ⟨32,192⟩, ⟨0x9e0,0⟩, ⟨128,288⟩, ⟨8,18⟩,
     ⟨0x1000,0⟩, ⟨0x1000,2⟩, ⟨24,4⟩, ⟨0x1000,4⟩, ⟨0x1000,8⟩, ⟨0x1000,16⟩, ⟨20,10⟩, ⟨6,16⟩,
     ⟨2,12⟩, ⟨0x101e,0⟩]
  proof :=
    [⟨0x248020008a0401,0x4030c282⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0x24804004868811,0x20387841a0⟩, ⟨0,0⟩,
     ⟨0,0⟩, ⟨0,0⟩, ⟨0x248140204c04c7,0x50104930⟩, ⟨0x24800050948321,0x40006b0c92⟩,
     ⟨0x24800058410933,0x140041284c4⟩, ⟨0xf84042,0x681a4⟩, ⟨0,0⟩, ⟨0,0⟩,
     ⟨0x4002000060041,0x2080400898c816⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩,
     ⟨0x400406c440c93,0x20800000324324⟩, ⟨0x4000020110247,0x2080204ce2c520⟩,
     ⟨0x400201048c761,0x20810064350810⟩, ⟨0x681a0,0xf84042⟩,
     ⟨0x401004c028935,0x20802030d44682⟩, ⟨0,0⟩, ⟨0x10afcbf2,0x16044400004⟩,
     ⟨0x80000019c643,0x240000008609b0⟩, ⟨0x10218240,0x14008d849a0⟩, ⟨0x12028818da4,0x10384010⟩,
     ⟨0x14000018210,0x30184c62⟩, ⟨0x800000300241,0x24000000064d02⟩,
     ⟨0x800000848311,0x24000000310840⟩, ⟨0x800000364483,0x24000000888940⟩,
     ⟨0x40440f4802,0x700600⟩, ⟨0x800000920821,0x2400000020c502⟩,
     ⟨0x2000000020c8a1,0x4800000920212⟩, ⟨0,0⟩, ⟨0x10058360244,0x4024818da0⟩,
     ⟨0x20000000860853,0x480000019c7a0⟩, ⟨0x2014a001d2,0x40281fce20⟩,
     ⟨0x4008460410,0x12014a18244⟩, ⟨0x12030184246,0x4000018410⟩,
     ⟨0x20000000064c01,0x4800000300190⟩, ⟨0x20000000310d01,0x4800000848242⟩,
     ⟨0x20000000888193,0x4800000364c00⟩, ⟨0x34084a10,0x160486101a6⟩]

theorem valid : ∀ i : Fin 44, change.agrees false
    (marks 2) i.val := by
  decide +kernel

/-- Seven terminal tests exclude every assignment to the first eight coordinates. -/
def terminal1 : Step where
  extra := 8
  proof :=
    [⟨0x4000000aa1,0xa000000410⟩, ⟨0x2000000480,0x14000000840⟩, ⟨353,0x4000000a90⟩, ⟨544,209⟩,
     ⟨0x820,401⟩, ⟨0,0x480⟩, ⟨32,464⟩]
  keep :=
    []

theorem terminal1_ok : terminal1.check
    (squares change false true (marks 2))
    Grid.start := by
  decide +kernel

theorem stop {h : Board} (eq : Rules false true (marks 2) h) :
    False := by
  have hz := satisfies change valid eq
  have h0 : ∃ i, Grid.start.holds (change.params h) i :=
    ⟨0,Grid.initial (change.param_zero h)⟩
  have h1 := Step.advance terminal1_ok hz h0
  exact Grid.empty h1 rfl

/-- Eight projected tests leave only zero on the eight variation coordinates. -/
def projected1 : Step where
  extra := 8
  proof :=
    [⟨0x4000000aa1,0xa000000410⟩, ⟨0x2000000480,0x14000000840⟩, ⟨353,0x4000000a90⟩, ⟨544,209⟩,
     ⟨0x820,401⟩, ⟨1,0x1000000000000⟩, ⟨0,0x480⟩, ⟨0,1⟩]
  keep :=
    [0]

theorem projected1_ok : projected1.check
    (squares change false false (marks 2))
    Grid.start := by
  decide +kernel

theorem uniform {h : Board} (eq : Rules false false (marks 2) h) :
    Uniform (marks 2) h := by
  have hz := satisfies change valid eq
  have h0 : ∃ i, Grid.start.holds (change.params h) i :=
    ⟨0,Grid.initial (change.param_zero h)⟩
  have h1 := Step.advance projected1_ok hz h0
  exact uniform_of_flat (d := 8) valid eq (by decide +kernel) h1 (by decide +kernel)

end Klein2

end ConductorDescent.FortyFour.Lift
