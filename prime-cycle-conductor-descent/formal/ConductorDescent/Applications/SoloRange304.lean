module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 304 through 319
-/

public section

namespace ConductorDescent.Solo

theorem piece_304 : Span 304 2 := span (by decide +kernel)

theorem piece_306 : Span 306 2 := span (by decide +kernel)

theorem piece_308 : Span 308 2 := span (by decide +kernel)

theorem piece_310 : Span 310 2 := span (by decide +kernel)

theorem piece_312 : Span 312 2 := span (by decide +kernel)

theorem piece_314 : Span 314 2 := span (by decide +kernel)

theorem piece_316 : Span 316 2 := span (by decide +kernel)

theorem piece_318 : Span 318 2 := span (by decide +kernel)

theorem range_304 : Span 304 16 :=
  piece_304
    |>.append piece_306
    |>.append piece_308
    |>.append piece_310
    |>.append piece_312
    |>.append piece_314
    |>.append piece_316
    |>.append piece_318

end ConductorDescent.Solo
