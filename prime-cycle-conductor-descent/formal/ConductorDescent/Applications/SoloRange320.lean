module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 320 through 326
-/

public section

namespace ConductorDescent.Solo

theorem piece_320 : Span 320 2 := span (by decide +kernel)

theorem piece_322 : Span 322 2 := span (by decide +kernel)

theorem piece_324 : Span 324 2 := span (by decide +kernel)

theorem piece_326 : Span 326 1 := span (by decide +kernel)

theorem range_320 : Span 320 7 :=
  piece_320
    |>.append piece_322
    |>.append piece_324
    |>.append piece_326

end ConductorDescent.Solo
