module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 32 through 47
-/

public section

namespace ConductorDescent.Solo

theorem piece_32 : Span 32 2 := span (by decide +kernel)

theorem piece_34 : Span 34 2 := span (by decide +kernel)

theorem piece_36 : Span 36 2 := span (by decide +kernel)

theorem piece_38 : Span 38 2 := span (by decide +kernel)

theorem piece_40 : Span 40 2 := span (by decide +kernel)

theorem piece_42 : Span 42 2 := span (by decide +kernel)

theorem piece_44 : Span 44 2 := span (by decide +kernel)

theorem piece_46 : Span 46 2 := span (by decide +kernel)

theorem range_32 : Span 32 16 :=
  piece_32
    |>.append piece_34
    |>.append piece_36
    |>.append piece_38
    |>.append piece_40
    |>.append piece_42
    |>.append piece_44
    |>.append piece_46

end ConductorDescent.Solo
