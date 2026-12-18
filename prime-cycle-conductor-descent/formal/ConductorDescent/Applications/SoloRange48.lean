module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 48 through 63
-/

public section

namespace ConductorDescent.Solo

theorem piece_48 : Span 48 2 := span (by decide +kernel)

theorem piece_50 : Span 50 2 := span (by decide +kernel)

theorem piece_52 : Span 52 2 := span (by decide +kernel)

theorem piece_54 : Span 54 2 := span (by decide +kernel)

theorem piece_56 : Span 56 2 := span (by decide +kernel)

theorem piece_58 : Span 58 2 := span (by decide +kernel)

theorem piece_60 : Span 60 2 := span (by decide +kernel)

theorem piece_62 : Span 62 2 := span (by decide +kernel)

theorem range_48 : Span 48 16 :=
  piece_48
    |>.append piece_50
    |>.append piece_52
    |>.append piece_54
    |>.append piece_56
    |>.append piece_58
    |>.append piece_60
    |>.append piece_62

end ConductorDescent.Solo
