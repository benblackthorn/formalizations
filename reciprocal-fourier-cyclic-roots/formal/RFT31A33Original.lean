module

public import RFT31B33Original
public import RFT31A33Mirror

public section

namespace RFT31.OriginalSix.Pilot

theorem avoids_A33 : Avoids p33A :=
  A33_from_B33 avoids_B33

end RFT31.OriginalSix.Pilot
