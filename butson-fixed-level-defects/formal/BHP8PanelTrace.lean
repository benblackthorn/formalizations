module

public import BHP8PanelData

public section

namespace Butson.EightMoment.Exact.Packet

theorem traceK : TraceAt panel.K 9 := by
  unfold TraceAt
  decide

theorem traceL : TraceAt panel.L 9 := by
  unfold TraceAt
  decide

theorem traceM : TraceAt panel.M 18 := by
  unfold TraceAt
  decide

theorem traceT1 : TraceAt panel.T₁ 10 := by
  unfold TraceAt
  decide

theorem traceT2 : TraceAt panel.T₂ 10 := by
  unfold TraceAt
  decide

theorem traceT3 : TraceAt panel.T₃ 10 := by
  unfold TraceAt
  decide

theorem traceR : TraceAt panel.R 3 := by
  unfold TraceAt
  decide

theorem traceR2 : TraceAt panel.R₂ 3 := by
  unfold TraceAt
  decide

end Butson.EightMoment.Exact.Packet
