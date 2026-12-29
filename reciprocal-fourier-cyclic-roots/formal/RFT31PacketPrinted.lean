module

public import RFT31PacketApply
public import RFT31PacketP01
public import RFT31PacketP02
public import RFT31PacketP03
public import RFT31PacketP04
public import RFT31PacketP05
public import RFT31PacketP06
public import RFT31PacketP07
public import RFT31PacketP08
public import RFT31PacketP09
public import RFT31PacketP10
public import RFT31PacketP11
public import RFT31PacketP12
public import RFT31PacketP13
public import RFT31PacketP14
public import RFT31PacketP15
public import RFT31PacketP16
public import RFT31PacketP17
public import RFT31PacketP18
public import RFT31PacketP19
public import RFT31PacketP20
public import RFT31PacketP21
public import RFT31PacketP22
public import RFT31PacketP23
public import RFT31PacketP24
public import RFT31PacketP25
public import RFT31PacketP26
public import RFT31PacketP27
public import RFT31PacketP28
public import RFT31PacketP29

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

theorem complete (i : Fin 29) : through (ordered i) 25 = true := by
  fin_cases i
  · exact p01
  · exact p02
  · exact p03
  · exact p04
  · exact p05
  · exact p06
  · exact p07
  · exact p08
  · exact p09
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
  · exact p16
  · exact p17
  · exact p18
  · exact p19
  · exact p20
  · exact p21
  · exact p22
  · exact p23
  · exact p24
  · exact p25
  · exact p26
  · exact p27
  · exact p28
  · exact p29

theorem actual_29 : actual29 := by
  intro i u hu
  have hw := complete i
  exact ⟨fun _ ht => legal hu hw ht, fun _ ht => apply_at hu hw ht⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
