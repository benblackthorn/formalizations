module

public import ConductorDescent.Further.AtFortyFour.Lifts.Uniform

/-!
# The cyclic group, pattern 0

Indices refer to `Layouts`. The projection forces a common digit on each moving fibre.
-/

public section

namespace ConductorDescent.FortyFour.Lift

namespace Cyclic0

/-- Twelve coordinates and reconstruction identities for the cyclic layout
with `F = 23` and `E = 01`. -/
def change : Change where
  forward :=
    [⟨8,4⟩, ⟨32,4⟩, ⟨128,4⟩, ⟨2,0⟩, ⟨16,0⟩, ⟨256,0⟩, ⟨512,0⟩, ⟨0x1000,0⟩, ⟨4,0⟩, ⟨0x2000,0⟩,
     ⟨0x800000,0⟩, ⟨0x400000000,0⟩]
  inverse :=
    [⟨16,0⟩, ⟨512,0⟩, ⟨514,0⟩, ⟨32,0⟩, ⟨516,0⟩, ⟨512,4⟩, ⟨520,0⟩, ⟨64,0⟩, ⟨128,0⟩, ⟨0,48⟩,
     ⟨512,10⟩, ⟨256,0⟩, ⟨1024,0⟩, ⟨1024,2⟩, ⟨272,32⟩, ⟨1024,4⟩, ⟨0x404,0⟩, ⟨1024,8⟩, ⟨272,64⟩,
     ⟨272,128⟩, ⟨288,16⟩, ⟨0x40a,0⟩, ⟨0x800,0⟩, ⟨0x808,0⟩, ⟨0,242⟩, ⟨0x802,8⟩, ⟨0x800,14⟩,
     ⟨0x806,0⟩, ⟨32,204⟩, ⟨32,148⟩, ⟨20,96⟩, ⟨0x808,2⟩, ⟨30,192⟩, ⟨0x1000,0⟩, ⟨0x1000,8⟩,
     ⟨226,256⟩, ⟨0x1008,2⟩, ⟨0x100e,0⟩, ⟨0x1000,6⟩, ⟨204,304⟩, ⟨132,288⟩, ⟨112,260⟩,
     ⟨0x1002,8⟩, ⟨208,270⟩]
  proof :=
    [⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0x62c60030,0x1000088280c04⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩,
     ⟨0x108080b04,0x10000a2c20432⟩, ⟨0x3000088280c00,0x62c60034⟩, ⟨0,0⟩, ⟨0,0⟩,
     ⟨0x50000410,0x860003c6⟩, ⟨0x4000000,0xba000ff0⟩, ⟨0x10000830,0xca0001c2⟩,
     ⟨0x1000154280412,0x2c600c4⟩, ⟨0xde000100,0x1000008e0⟩, ⟨0x1fc000206,0xde0⟩,
     ⟨0x10000182,0x160000664⟩, ⟨0x1000044c20084,0x138080212⟩, ⟨0xc0c607c2,0x3000016280000⟩,
     ⟨0,0⟩, ⟨0x300010638cae4,0x58c60112⟩, ⟨0x409c4180,0x38000ac030467⟩,
     ⟨0x17caa0016,0x300000210c2e0⟩, ⟨0xa0540420,0x828ca06⟩, ⟨0x200013292c800,0x10000c46c06c4⟩,
     ⟨0x106c44016,0x38000f0308c41⟩, ⟨0x19a400010,0x2800044224da7⟩,
     ⟨0x100002c220a02,0x28001824005e1⟩, ⟨0x485401c0,0x3000016820a22⟩,
     ⟨0x20001482d82a2,0x1800020824411⟩, ⟨0,0⟩, ⟨0x70c60d04,0x300018438c2d2⟩,
     ⟨0x38000d0030014,0x289c4bc3⟩, ⟨0x300000810cc06,0x62aa0230⟩, ⟨0x4c28c800,0x120540324⟩,
     ⟨0x10001e86c00d0,0x200001492c120⟩, ⟨0x380001a308a24,0xc0c445d1⟩,
     ⟨0x28000c0224202,0x4400c35⟩, ⟨0x28000e84005e0,0x1000012220811⟩,
     ⟨0x3000146820512,0x540004⟩, ⟨0x1800186824ed4,0x20000302d8123⟩]

theorem valid : ∀ i : Fin 44, change.agrees true
    (marks 0) i.val := by
  decide +kernel

/-- A combination of terminal equations giving a nonzero constant before any digit is chosen. -/
def terminal1 : Step where
  extra := 0
  proof :=
    [⟨0x80020a69052,0x20042000404⟩]
  keep :=
    []

theorem terminal1_ok : terminal1.check
    (squares change true true (marks 0))
    Grid.start := by
  decide +kernel

theorem stop {h : Board} (eq : Rules true true (marks 0) h) :
    False := by
  have hz := satisfies change valid eq
  have h0 : ∃ i, Grid.start.holds (change.params h) i :=
    ⟨0,Grid.initial (change.param_zero h)⟩
  have h1 := Step.advance terminal1_ok hz h0
  exact Grid.empty h1 rfl

/-- Projected equations that leave only zero for the eight variation coordinates. -/
def projected1 : Step where
  extra := 8
  proof :=
    [⟨0x208e9550,0x102000006⟩, ⟨0x4822c06c920,0x40c0c01242⟩, ⟨0x54010840,0x208120330⟩,
     ⟨0x4000,0⟩, ⟨0x11d0,0⟩, ⟨0x10020320400,0x42dc490270⟩, ⟨0x6014270900,0x180620⟩,
     ⟨0x6084040110,0x8180284a1a21⟩, ⟨0x4050c20,0x680080⟩, ⟨0x45a8a60,0x48240590⟩, ⟨1,0⟩]
  keep :=
    [0]

theorem projected1_ok : projected1.check
    (squares change true false (marks 0))
    Grid.start := by
  decide +kernel

theorem uniform {h : Board} (eq : Rules true false (marks 0) h) :
    Uniform (marks 0) h := by
  have hz := satisfies change valid eq
  have h0 : ∃ i, Grid.start.holds (change.params h) i :=
    ⟨0,Grid.initial (change.param_zero h)⟩
  have h1 := Step.advance projected1_ok hz h0
  exact uniform_of_flat (d := 8) valid eq (by decide +kernel) h1 (by decide +kernel)

end Cyclic0

end ConductorDescent.FortyFour.Lift
