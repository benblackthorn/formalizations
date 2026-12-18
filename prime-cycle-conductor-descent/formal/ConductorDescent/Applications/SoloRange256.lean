module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 256 through 271
-/

public section

namespace ConductorDescent.Solo

theorem piece_256 : Span 256 2 := span (by decide +kernel)

theorem piece_258 : Span 258 2 := span (by decide +kernel)

theorem piece_260 : Span 260 2 := span (by decide +kernel)

theorem piece_262 : Span 262 2 := span (by decide +kernel)

theorem piece_264 : Span 264 2 := span (by decide +kernel)

theorem piece_266 : Span 266 2 := span (by decide +kernel)

theorem piece_268 : Span 268 2 := span (by decide +kernel)

theorem piece_270 : Span 270 2 := span (by decide +kernel)

theorem range_256 : Span 256 16 :=
  piece_256
    |>.append piece_258
    |>.append piece_260
    |>.append piece_262
    |>.append piece_264
    |>.append piece_266
    |>.append piece_268
    |>.append piece_270

end ConductorDescent.Solo
