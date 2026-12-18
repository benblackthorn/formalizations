module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 176 through 191
-/

public section

namespace ConductorDescent.Solo

theorem piece_176 : Span 176 2 := span (by decide +kernel)

theorem piece_178 : Span 178 2 := span (by decide +kernel)

theorem piece_180 : Span 180 2 := span (by decide +kernel)

theorem piece_182 : Span 182 2 := span (by decide +kernel)

theorem piece_184 : Span 184 2 := span (by decide +kernel)

theorem piece_186 : Span 186 2 := span (by decide +kernel)

theorem piece_188 : Span 188 2 := span (by decide +kernel)

theorem piece_190 : Span 190 2 := span (by decide +kernel)

theorem range_176 : Span 176 16 :=
  piece_176
    |>.append piece_178
    |>.append piece_180
    |>.append piece_182
    |>.append piece_184
    |>.append piece_186
    |>.append piece_188
    |>.append piece_190

end ConductorDescent.Solo
