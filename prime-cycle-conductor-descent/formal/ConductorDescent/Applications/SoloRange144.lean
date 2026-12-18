module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 144 through 159
-/

public section

namespace ConductorDescent.Solo

theorem piece_144 : Span 144 2 := span (by decide +kernel)

theorem piece_146 : Span 146 2 := span (by decide +kernel)

theorem piece_148 : Span 148 2 := span (by decide +kernel)

theorem piece_150 : Span 150 2 := span (by decide +kernel)

theorem piece_152 : Span 152 2 := span (by decide +kernel)

theorem piece_154 : Span 154 2 := span (by decide +kernel)

theorem piece_156 : Span 156 2 := span (by decide +kernel)

theorem piece_158 : Span 158 2 := span (by decide +kernel)

theorem range_144 : Span 144 16 :=
  piece_144
    |>.append piece_146
    |>.append piece_148
    |>.append piece_150
    |>.append piece_152
    |>.append piece_154
    |>.append piece_156
    |>.append piece_158

end ConductorDescent.Solo
