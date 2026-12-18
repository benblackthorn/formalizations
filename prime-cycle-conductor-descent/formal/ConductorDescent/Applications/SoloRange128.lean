module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 128 through 143
-/

public section

namespace ConductorDescent.Solo

theorem piece_128 : Span 128 2 := span (by decide +kernel)

theorem piece_130 : Span 130 2 := span (by decide +kernel)

theorem piece_132 : Span 132 2 := span (by decide +kernel)

theorem piece_134 : Span 134 2 := span (by decide +kernel)

theorem piece_136 : Span 136 2 := span (by decide +kernel)

theorem piece_138 : Span 138 2 := span (by decide +kernel)

theorem piece_140 : Span 140 2 := span (by decide +kernel)

theorem piece_142 : Span 142 2 := span (by decide +kernel)

theorem range_128 : Span 128 16 :=
  piece_128
    |>.append piece_130
    |>.append piece_132
    |>.append piece_134
    |>.append piece_136
    |>.append piece_138
    |>.append piece_140
    |>.append piece_142

end ConductorDescent.Solo
