module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Empty0
import ConductorDescent.NineMotion.Middle.Empty4
import ConductorDescent.NineMotion.Middle.Empty7
import ConductorDescent.NineMotion.Middle.Empty10
import ConductorDescent.NineMotion.Middle.Empty12
import ConductorDescent.NineMotion.Middle.Empty14
import ConductorDescent.NineMotion.Middle.Empty16
import ConductorDescent.NineMotion.Middle.Empty18
import ConductorDescent.NineMotion.Middle.Empty20
import ConductorDescent.NineMotion.Middle.Empty22
import ConductorDescent.NineMotion.Middle.Empty24
import ConductorDescent.NineMotion.Middle.Empty27
import ConductorDescent.NineMotion.Middle.Empty31
import ConductorDescent.NineMotion.Middle.Empty44
import ConductorDescent.NineMotion.Middle.Empty62
import ConductorDescent.NineMotion.Middle.Empty77
import ConductorDescent.NineMotion.Middle.Empty92
import ConductorDescent.NineMotion.Middle.Empty103
import ConductorDescent.NineMotion.Middle.Empty121
import ConductorDescent.NineMotion.Middle.Empty134
import ConductorDescent.NineMotion.Middle.Empty148
import ConductorDescent.NineMotion.Middle.Empty158
import ConductorDescent.NineMotion.Middle.Empty171

/-!
# No four masks pass the required comparisons
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

theorem none : Absent 0 183 := by
  have h4 := empty0.join empty4
  have h7 := h4.join empty7
  have h10 := h7.join empty10
  have h12 := h10.join empty12
  have h14 := h12.join empty14
  have h16 := h14.join empty16
  have h18 := h16.join empty18
  have h20 := h18.join empty20
  have h22 := h20.join empty22
  have h24 := h22.join empty24
  have h27 := h24.join empty27
  have h31 := h27.join empty31
  have h44 := h31.join empty44
  have h62 := h44.join empty62
  have h77 := h62.join empty77
  have h92 := h77.join empty92
  have h103 := h92.join empty103
  have h121 := h103.join empty121
  have h134 := h121.join empty134
  have h148 := h134.join empty148
  have h158 := h148.join empty158
  have h171 := h158.join empty171
  exact h171

end ConductorDescent.NineMotion.Middle.Square
