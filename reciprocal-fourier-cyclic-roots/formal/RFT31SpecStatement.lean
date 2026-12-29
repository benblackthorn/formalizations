module

import RFT31NineHeightDefinitions
public import RFT31NinthStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

/-- The original P17 colors on T55 and its two signed height words;
this abbreviation also admits the zero slot for the ternary specialization. -/
abbrev p17Word (a : Phase) : Pair :=
  fun b j => ternary (shape 16).1 b j + a * (shape 16).2 b j

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
