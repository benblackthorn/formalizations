module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 272 through 287
-/

public section

namespace ConductorDescent.Solo

theorem piece_272 : Span 272 2 := span (by decide +kernel)

theorem piece_274 : Span 274 2 := span (by decide +kernel)

theorem piece_276 : Span 276 2 := span (by decide +kernel)

theorem piece_278 : Span 278 2 := span (by decide +kernel)

theorem piece_280 : Span 280 2 := span (by decide +kernel)

theorem piece_282 : Span 282 2 := span (by decide +kernel)

theorem piece_284 : Span 284 2 := span (by decide +kernel)

theorem piece_286 : Span 286 2 := span (by decide +kernel)

theorem range_272 : Span 272 16 :=
  piece_272
    |>.append piece_274
    |>.append piece_276
    |>.append piece_278
    |>.append piece_280
    |>.append piece_282
    |>.append piece_284
    |>.append piece_286

end ConductorDescent.Solo
