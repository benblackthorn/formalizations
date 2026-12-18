module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 240 through 255
-/

public section

namespace ConductorDescent.Solo

theorem piece_240 : Span 240 2 := span (by decide +kernel)

theorem piece_242 : Span 242 2 := span (by decide +kernel)

theorem piece_244 : Span 244 2 := span (by decide +kernel)

theorem piece_246 : Span 246 2 := span (by decide +kernel)

theorem piece_248 : Span 248 2 := span (by decide +kernel)

theorem piece_250 : Span 250 2 := span (by decide +kernel)

theorem piece_252 : Span 252 2 := span (by decide +kernel)

theorem piece_254 : Span 254 2 := span (by decide +kernel)

theorem range_240 : Span 240 16 :=
  piece_240
    |>.append piece_242
    |>.append piece_244
    |>.append piece_246
    |>.append piece_248
    |>.append piece_250
    |>.append piece_252
    |>.append piece_254

end ConductorDescent.Solo
