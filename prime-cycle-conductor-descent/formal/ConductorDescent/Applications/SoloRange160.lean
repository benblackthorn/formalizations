module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 160 through 175
-/

public section

namespace ConductorDescent.Solo

theorem piece_160 : Span 160 2 := span (by decide +kernel)

theorem piece_162 : Span 162 2 := span (by decide +kernel)

theorem piece_164 : Span 164 2 := span (by decide +kernel)

theorem piece_166 : Span 166 2 := span (by decide +kernel)

theorem piece_168 : Span 168 2 := span (by decide +kernel)

theorem piece_170 : Span 170 2 := span (by decide +kernel)

theorem piece_172 : Span 172 2 := span (by decide +kernel)

theorem piece_174 : Span 174 2 := span (by decide +kernel)

theorem range_160 : Span 160 16 :=
  piece_160
    |>.append piece_162
    |>.append piece_164
    |>.append piece_166
    |>.append piece_168
    |>.append piece_170
    |>.append piece_172
    |>.append piece_174

end ConductorDescent.Solo
