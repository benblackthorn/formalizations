module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 0 through 15
-/

public section

namespace ConductorDescent.Solo

theorem piece_0 : Span 0 2 := span (by decide +kernel)

theorem piece_2 : Span 2 2 := span (by decide +kernel)

theorem piece_4 : Span 4 2 := span (by decide +kernel)

theorem piece_6 : Span 6 2 := span (by decide +kernel)

theorem piece_8 : Span 8 2 := span (by decide +kernel)

theorem piece_10 : Span 10 2 := span (by decide +kernel)

theorem piece_12 : Span 12 2 := span (by decide +kernel)

theorem piece_14 : Span 14 2 := span (by decide +kernel)

theorem range_0 : Span 0 16 :=
  piece_0
    |>.append piece_2
    |>.append piece_4
    |>.append piece_6
    |>.append piece_8
    |>.append piece_10
    |>.append piece_12
    |>.append piece_14

end ConductorDescent.Solo
