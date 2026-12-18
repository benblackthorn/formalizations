module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 112 through 127
-/

public section

namespace ConductorDescent.Solo

theorem piece_112 : Span 112 2 := span (by decide +kernel)

theorem piece_114 : Span 114 2 := span (by decide +kernel)

theorem piece_116 : Span 116 2 := span (by decide +kernel)

theorem piece_118 : Span 118 2 := span (by decide +kernel)

theorem piece_120 : Span 120 2 := span (by decide +kernel)

theorem piece_122 : Span 122 2 := span (by decide +kernel)

theorem piece_124 : Span 124 2 := span (by decide +kernel)

theorem piece_126 : Span 126 2 := span (by decide +kernel)

theorem range_112 : Span 112 16 :=
  piece_112
    |>.append piece_114
    |>.append piece_116
    |>.append piece_118
    |>.append piece_120
    |>.append piece_122
    |>.append piece_124
    |>.append piece_126

end ConductorDescent.Solo
