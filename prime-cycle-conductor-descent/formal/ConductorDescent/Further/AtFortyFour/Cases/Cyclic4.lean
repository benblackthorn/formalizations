module

public import ConductorDescent.Further.AtFortyFour.Lifts.Uniform

/-!
# The cyclic group, pattern 4

Indices refer to `Layouts`. The projection forces a common digit on each moving fibre.
-/

public section

namespace ConductorDescent.FortyFour.Lift

namespace Cyclic4

/-- Nine coordinates and reconstruction identities for the cyclic layout
with `F = 13` and `E = 03`. -/
def change : Change where
  forward :=
    [⟨8,4⟩, ⟨32,4⟩, ⟨128,4⟩, ⟨2,0⟩, ⟨0x4000,0⟩, ⟨4,0⟩, ⟨0x1000,0⟩, ⟨0x800000,0⟩,
     ⟨0x800000000,0⟩]
  inverse :=
    [⟨16,0⟩, ⟨64,0⟩, ⟨66,0⟩, ⟨28,2⟩, ⟨68,0⟩, ⟨64,4⟩, ⟨72,0⟩, ⟨24,0⟩, ⟨22,0⟩, ⟨18,12⟩, ⟨64,10⟩,
     ⟨128,0⟩, ⟨136,0⟩, ⟨32,0⟩, ⟨130,8⟩, ⟨128,14⟩, ⟨134,0⟩, ⟨44,2⟩, ⟨36,2⟩, ⟨32,6⟩, ⟨136,2⟩,
     ⟨34,12⟩, ⟨256,0⟩, ⟨256,8⟩, ⟨12,16⟩, ⟨264,2⟩, ⟨270,0⟩, ⟨256,6⟩, ⟨2,16⟩, ⟨10,16⟩, ⟨10,20⟩,
     ⟨258,8⟩, ⟨0,30⟩, ⟨0,44⟩, ⟨512,0⟩, ⟨512,2⟩, ⟨14,32⟩, ⟨512,4⟩, ⟨516,0⟩, ⟨512,8⟩, ⟨8,36⟩,
     ⟨4,42⟩, ⟨0,34⟩, ⟨522,0⟩]
  proof :=
    [⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0x6160968102,0x484680814⟩, ⟨0,0⟩, ⟨0x101fa200106,0x4041c0850⟩,
     ⟨0,0⟩, ⟨0x4120e50480,0x2410004a20⟩, ⟨0x10008060ac0,0x6784084504⟩,
     ⟨0x10444400912,0x61208e8204⟩, ⟨0x2301c0914,0x104082000e0⟩, ⟨0,0⟩,
     ⟨0x200c38010,0x120fa304840⟩, ⟨0,0⟩, ⟨0x142000a02e0,0x210461c116⟩,
     ⟨0xc2000a22,0x30c494414⟩, ⟨0x20000c0600,0x7fe200086⟩, ⟨0x640118de0,0x180c80212⟩,
     ⟨0x2802146c6,0x141525a0010⟩, ⟨0x40043c8900,0x22b2430274⟩, ⟨0x20345308e0,0x44088c0712⟩,
     ⟨0x16420594,0x10240a50862⟩, ⟨0,0⟩, ⟨0x40ec950,0x40fa200622⟩,
     ⟨0x103a8d1c0a0,0x804054080811⟩, ⟨0x1610806c870,0x4c6680482⟩, ⟨0x1220c710600,0x5308e4182⟩,
     ⟨0x140300200a6,0x260ced0100⟩, ⟨0x14004028244,0x802018304d33⟩,
     ⟨0x644a4508a2,0x810080a04345⟩, ⟨0x2268430206,0x80408284c901⟩, ⟨0xc6428c12,0x6730b84184⟩,
     ⟨0x24040c4400,0x8003007189d5⟩, ⟨0x80000ac84b80,0x12494268057⟩, ⟨0,0⟩,
     ⟨0x1020c054052,0x45c2708380⟩, ⟨0x800430c84a32,0x121c2268485⟩, ⟨0x2400448912,0x43fe230260⟩,
     ⟨0x140081b0084,0x22c2448b52⟩, ⟨0x1260c384d84,0x4130c50012⟩, ⟨0x800040c44552,0x253a1282a1⟩,
     ⟨0x81002cf04716,0x21520a8861⟩, ⟨0x800004c448c0,0x2148128623⟩, ⟨0x4c6a8caa6,0x6008500110⟩]

theorem valid : ∀ i : Fin 44, change.agrees true
    (marks 4) i.val := by
  decide +kernel

/-- A nonzero constant obtained by combining the terminal equations. -/
def terminal1 : Step where
  extra := 0
  proof :=
    [⟨0x2000000,0x4002⟩]
  keep :=
    []

theorem terminal1_ok : terminal1.check
    (squares change true true (marks 4))
    Grid.start := by
  decide +kernel

theorem stop {h : Board} (eq : Rules true true (marks 4) h) :
    False := by
  have hz := satisfies change valid eq
  have h0 : ∃ i, Grid.start.holds (change.params h) i :=
    ⟨0,Grid.initial (change.param_zero h)⟩
  have h1 := Step.advance terminal1_ok hz h0
  exact Grid.empty h1 rfl

/-- Five projected tests force all five variation coordinates to vanish. -/
def projected1 : Step where
  extra := 5
  proof :=
    [⟨770,0x4840⟩, ⟨0xc1d8a50,0x10020400⟩, ⟨544,208⟩, ⟨0,0x800000000001⟩, ⟨1,0⟩]
  keep :=
    [0]

theorem projected1_ok : projected1.check
    (squares change true false (marks 4))
    Grid.start := by
  decide +kernel

theorem uniform {h : Board} (eq : Rules true false (marks 4) h) :
    Uniform (marks 4) h := by
  have hz := satisfies change valid eq
  have h0 : ∃ i, Grid.start.holds (change.params h) i :=
    ⟨0,Grid.initial (change.param_zero h)⟩
  have h1 := Step.advance projected1_ok hz h0
  exact uniform_of_flat (d := 5) valid eq (by decide +kernel) h1 (by decide +kernel)

end Cyclic4

end ConductorDescent.FortyFour.Lift
