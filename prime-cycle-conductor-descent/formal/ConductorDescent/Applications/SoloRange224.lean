module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 224 through 239
-/

public section

namespace ConductorDescent.Solo

theorem piece_224 : Span 224 2 := span (by decide +kernel)

theorem piece_226 : Span 226 2 := span (by decide +kernel)

theorem piece_228 : Span 228 2 := span (by decide +kernel)

theorem piece_230 : Span 230 2 := span (by decide +kernel)

theorem piece_232 : Span 232 2 := span (by decide +kernel)

theorem piece_234 : Span 234 2 := span (by decide +kernel)

theorem piece_236 : Span 236 2 := span (by decide +kernel)

theorem piece_238 : Span 238 2 := span (by decide +kernel)

theorem range_224 : Span 224 16 :=
  piece_224
    |>.append piece_226
    |>.append piece_228
    |>.append piece_230
    |>.append piece_232
    |>.append piece_234
    |>.append piece_236
    |>.append piece_238

end ConductorDescent.Solo
