module

public import RFT31NineReaderDefinitions
public import RFT31JointEncoder
import RFT31JointKey33
import RFT31JointKey34
import RFT31JointKey35
import RFT31JointKey36
import RFT31JointKey37
import RFT31JointKey38
import RFT31JointKey39
import RFT31JointKey40
import RFT31JointKey41
import RFT31JointKey42
import RFT31JointKey43
import RFT31JointKey44
import RFT31JointKey45
import RFT31JointKey46
import RFT31JointKey47

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

/-- Roster index obtained by adding 33 to the given position. -/
abbrev middle (j : Fin 15) : Index := ⟨33 + j.val, by omega⟩

private theorem by_rows (P : Index → Prop)
    (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36)
    (h37 : P 37) (h38 : P 38) (h39 : P 39) (h40 : P 40)
    (h41 : P 41) (h42 : P 42) (h43 : P 43) (h44 : P 44)
    (h45 : P 45) (h46 : P 46) (h47 : P 47)
    (j : Fin 15) : P (middle j) := by
  fin_cases j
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

theorem all_banks (j : Fin 15) : halfBank (key (middle j)) :=
  by_rows (fun i => halfBank (key i))
    bank33 bank34 bank35 bank36 bank37 bank38
    bank39 bank40 bank41 bank42 bank43 bank44
    bank45 bank46 bank47 j

theorem certified (i : Index) (hl : 33 ≤ i.val) (hh : i.val < 48) :
    halfBank (key i) := by
  let j : Fin 15 := ⟨i.val - 33, by omega⟩
  have h : middle j = i := Fin.ext (Nat.add_sub_of_le hl)
  rw [← h]
  exact all_banks j

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine
