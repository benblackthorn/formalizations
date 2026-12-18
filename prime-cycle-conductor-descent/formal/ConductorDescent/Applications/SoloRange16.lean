module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 16 through 31
-/

public section

namespace ConductorDescent.Solo

theorem piece_16 : Span 16 2 := span (by decide +kernel)

theorem piece_18 : Span 18 2 := span (by decide +kernel)

theorem piece_20 : Span 20 2 := span (by decide +kernel)

theorem piece_22 : Span 22 2 := span (by decide +kernel)

theorem piece_24 : Span 24 2 := span (by decide +kernel)

theorem piece_26 : Span 26 2 := span (by decide +kernel)

theorem piece_28 : Span 28 2 := span (by decide +kernel)

theorem piece_30 : Span 30 2 := span (by decide +kernel)

theorem range_16 : Span 16 16 :=
  piece_16
    |>.append piece_18
    |>.append piece_20
    |>.append piece_22
    |>.append piece_24
    |>.append piece_26
    |>.append piece_28
    |>.append piece_30

end ConductorDescent.Solo
