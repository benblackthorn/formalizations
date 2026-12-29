module

public import Cyc22EraseFirstPacket

public section

/- One fixed d=4 line. P={4,9}, Q={2,8}, M={1,10}, I={1,2,8}, J={0,5,6}.
   Each key x and bit b has physical label 12*x + 11*b mod 22. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.First
open Split.Dyad

/-- Integer point mass at the selected residue. -/
@[expose] def dot (a : F) : Packet := fun t => if t = a then 1 else 0

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.First
end
