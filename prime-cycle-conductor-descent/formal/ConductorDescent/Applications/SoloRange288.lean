module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 288 through 303
-/

public section

namespace ConductorDescent.Solo

theorem piece_288 : Span 288 2 := span (by decide +kernel)

theorem piece_290 : Span 290 2 := span (by decide +kernel)

theorem piece_292 : Span 292 2 := span (by decide +kernel)

theorem piece_294 : Span 294 2 := span (by decide +kernel)

theorem piece_296 : Span 296 2 := span (by decide +kernel)

theorem piece_298 : Span 298 2 := span (by decide +kernel)

theorem piece_300 : Span 300 2 := span (by decide +kernel)

theorem piece_302 : Span 302 2 := span (by decide +kernel)

theorem range_288 : Span 288 16 :=
  piece_288
    |>.append piece_290
    |>.append piece_292
    |>.append piece_294
    |>.append piece_296
    |>.append piece_298
    |>.append piece_300
    |>.append piece_302

end ConductorDescent.Solo
