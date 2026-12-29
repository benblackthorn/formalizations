module

public import RFT31B30Mirror

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- P33 has its own original static colours. This check relates the
two P33 shores only; it does not treat a P30 wave as a P33 wave. -/
theorem data_A33 : Mirror30 p33B p33A := by
  unfold Mirror30
  decide

/-- A transfer only; it does not supply the P33/B input. -/
theorem A33_from_B33 : Avoids p33B → Avoids p33A :=
  avoid_mirror30 data_A33

end RFT31.OriginalSix.Pilot
