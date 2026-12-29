module

public import BHP8PanelData

import BHP8PanelTrace
import BHP8PanelCheck01
import BHP8PanelCheck02
import BHP8PanelCheck03
import BHP8PanelCheck04
import BHP8PanelCheck05
import BHP8PanelCheck06
import BHP8PanelCheck07
import BHP8PanelCheck08
import BHP8PanelCheck09
import BHP8PanelCheck10
import BHP8PanelCheck11
import BHP8PanelCheck12
import BHP8PanelCheck13
import BHP8PanelCheck14
import BHP8PanelCheck15
import BHP8PanelCheck16
import BHP8PanelCheck17
import BHP8PanelCheck18
import BHP8PanelCheck19
import BHP8PanelCheck20
import BHP8PanelCheck21
import BHP8PanelCheck22
import BHP8PanelCheck23
import BHP8PanelCheck24
import BHP8PanelCheck25
import BHP8PanelCheck26
import BHP8PanelCheck27
import BHP8PanelCheck28
import BHP8PanelCheck29
import BHP8PanelCheck30
import BHP8PanelCheck31
import BHP8PanelCheck32
import BHP8PanelCheck33
import BHP8PanelCheck34
import BHP8PanelCheck35
import BHP8PanelCheck36
import BHP8PanelCheck37
import BHP8PanelCheck38
import BHP8PanelCheck39
import BHP8PanelCheck40
import BHP8PanelCheck41
import BHP8PanelCheck42
import BHP8PanelCheck43
import BHP8PanelCheck44
import BHP8PanelCheck45
import BHP8PanelCheck46
import BHP8PanelCheck47
import BHP8PanelCheck48
import BHP8PanelCheck49
import BHP8PanelCheck50
import BHP8PanelCheck51
import BHP8PanelCheck52
import BHP8PanelCheck53

public section

namespace Butson.EightMoment.Exact.Packet

theorem certified : Checked panel :=
  ⟨⟨⟨Check01.accepted,Check02.accepted,traceK⟩,
     ⟨Check03.accepted,Check04.accepted,traceL⟩,
     ⟨Check05.accepted,Check06.accepted,traceM⟩,
     Check07.accepted,
     Check08.accepted,
     Check09.accepted,
     Check10.accepted⟩,
   Check11.accepted,
   Check12.accepted,
   Check13.accepted,
   Check14.accepted,
   Check15.accepted,
   Check16.accepted,
   ⟨Check17.accepted,Check18.accepted,Check19.accepted,Check20.accepted,Check21.accepted,
     traceT1,traceT2,traceT3⟩,
   ⟨⟨Check22.accepted,Check23.accepted,traceR⟩,Check24.accepted,Check25.accepted,
     Check26.accepted,Check27.accepted,Check28.accepted,Check29.accepted,Check30.accepted,
     Check31.accepted⟩,
   ⟨Check32.accepted,Check33.accepted,Check34.accepted,Check35.accepted,Check36.accepted,
     Check37.accepted⟩,
   ⟨⟨Check38.accepted,Check39.accepted,traceR2⟩,Check40.accepted,Check41.accepted,
     Check42.accepted,Check43.accepted,Check44.accepted,Check45.accepted,Check46.accepted,
     Check47.accepted⟩,
   ⟨Check48.accepted,Check49.accepted,Check50.accepted,Check51.accepted,Check52.accepted,
     Check53.accepted⟩⟩

theorem exact_input :
    Rotation.Input (unpack (root 8) panel.K)
      (unpack (root 8) panel.L)
      (unpack (root 8) panel.M)
      (unpack (root 8) panel.R)
      (unpack (root 8) panel.W)
      (unpack (root 8) panel.J)
      (unpack (root 8) panel.R₂)
      (unpack (root 8) panel.W₂)
      (unpack (root 8) panel.J₂) :=
  checked_input certified

end Butson.EightMoment.Exact.Packet
