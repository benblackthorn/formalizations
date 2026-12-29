module

public import RFT31NineReaderDefinitions
public import RFT31TriCounts
import RFT31TriCells32
import RFT31TriCells34
import RFT31TriCells36
import RFT31TriCells38
import RFT31TriCells40
import RFT31TriCells42
import RFT31TriCells44
import RFT31TriCells46
import RFT31TriCells48

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

/-- Roster slot starting at position 32. -/
abbrev slot (j : Fin 17) : Index := ⟨32 + j.val, by omega⟩

private theorem by_rows (P : Index → Prop)
    (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35)
    (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39)
    (h40 : P 40) (h41 : P 41) (h42 : P 42) (h43 : P 43)
    (h44 : P 44) (h45 : P 45) (h46 : P 46) (h47 : P 47)
    (h48 : P 48)
    (j : Fin 17) : P (slot j) := by
  fin_cases j
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48

theorem tested (j : Fin 17) (b : Bool) : accepted (key (slot j) b) :=
  by_rows (fun i => accepted (key i b))
    (cells32 b) (cells33 b) (cells34 b) (cells35 b) (cells36 b) (cells37 b)
    (cells38 b) (cells39 b) (cells40 b) (cells41 b) (cells42 b) (cells43 b)
    (cells44 b) (cells45 b) (cells46 b) (cells47 b) (cells48 b) j

theorem all_keys (i : Index) (hi : 32 ≤ i.val) (b : Bool) : accepted (key i b) := by
  let j : Fin 17 := ⟨i.val - 32, by omega⟩
  have he : slot j = i := Fin.ext (Nat.add_sub_of_le hi)
  rw [← he]
  exact tested j b

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
