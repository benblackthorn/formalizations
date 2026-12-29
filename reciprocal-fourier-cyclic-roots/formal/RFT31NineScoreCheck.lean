module

public import RFT31NineScore
public import RFT31NineIteration

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

/-- Word score computed by summing over the first 26 integers. -/
noncomputable abbrev quickScore (w : Word) (k : Time) : ℕ :=
  addUntil (fun j => localScore w k j) 26

/-- Product of the two scores computed by bounded summation. -/
noncomputable abbrev quick (x : Pair) (k : Time) : ℕ :=
  quickScore (x false) k * quickScore (x true) k

theorem quickScore_eq (w : Word) (k : Time) : quickScore w k = score w k :=
  add_time (localScore w k)

theorem quick_eq (x : Pair) (k : Time) : quick x k = product x k := by
  rw [quick, quickScore_eq, quickScore_eq, product]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
