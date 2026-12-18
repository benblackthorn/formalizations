module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 208 through 223
-/

public section

namespace ConductorDescent.Solo

theorem piece_208 : Span 208 2 := span (by decide +kernel)

theorem piece_210 : Span 210 2 := span (by decide +kernel)

theorem piece_212 : Span 212 2 := span (by decide +kernel)

theorem piece_214 : Span 214 2 := span (by decide +kernel)

theorem piece_216 : Span 216 2 := span (by decide +kernel)

theorem piece_218 : Span 218 2 := span (by decide +kernel)

theorem piece_220 : Span 220 2 := span (by decide +kernel)

theorem piece_222 : Span 222 2 := span (by decide +kernel)

theorem range_208 : Span 208 16 :=
  piece_208
    |>.append piece_210
    |>.append piece_212
    |>.append piece_214
    |>.append piece_216
    |>.append piece_218
    |>.append piece_220
    |>.append piece_222

end ConductorDescent.Solo
