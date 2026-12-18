module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 192 through 207
-/

public section

namespace ConductorDescent.Solo

theorem piece_192 : Span 192 2 := span (by decide +kernel)

theorem piece_194 : Span 194 2 := span (by decide +kernel)

theorem piece_196 : Span 196 2 := span (by decide +kernel)

theorem piece_198 : Span 198 2 := span (by decide +kernel)

theorem piece_200 : Span 200 2 := span (by decide +kernel)

theorem piece_202 : Span 202 2 := span (by decide +kernel)

theorem piece_204 : Span 204 2 := span (by decide +kernel)

theorem piece_206 : Span 206 2 := span (by decide +kernel)

theorem range_192 : Span 192 16 :=
  piece_192
    |>.append piece_194
    |>.append piece_196
    |>.append piece_198
    |>.append piece_200
    |>.append piece_202
    |>.append piece_204
    |>.append piece_206

end ConductorDescent.Solo
