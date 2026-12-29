module

public import RFT31NinthHist
import RFT31RigidColors

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

open RigidTrace

theorem lag1 (d : Phase) : joint 1 1 d = pattern 2 8 d := by
  refine all_colors (P := fun q => joint 1 1 q = pattern 2 8 q) ?_ d
  intro i
  fin_cases i <;> rfl

theorem lag2 (d : Phase) : joint 2 2 d = pattern 10 4 d := by
  refine all_colors (P := fun q => joint 2 2 q = pattern 10 4 q) ?_ d
  intro i
  fin_cases i <;> rfl

theorem lag4 (d : Phase) : joint 4 4 d = pattern 10 4 d := by
  refine all_colors (P := fun q => joint 4 4 q = pattern 10 4 q) ?_ d
  intro i
  fin_cases i <;> rfl

theorem lag5 (d : Phase) : joint 5 5 d = pattern 2 8 d := by
  refine all_colors (P := fun q => joint 5 5 q = pattern 2 8 q) ?_ d
  intro i
  fin_cases i <;> rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
