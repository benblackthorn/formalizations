module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 64 through 79
-/

public section

namespace ConductorDescent.Solo

theorem piece_64 : Span 64 2 := span (by decide +kernel)

theorem piece_66 : Span 66 2 := span (by decide +kernel)

theorem piece_68 : Span 68 2 := span (by decide +kernel)

theorem piece_70 : Span 70 2 := span (by decide +kernel)

theorem piece_72 : Span 72 2 := span (by decide +kernel)

theorem piece_74 : Span 74 2 := span (by decide +kernel)

theorem piece_76 : Span 76 2 := span (by decide +kernel)

theorem piece_78 : Span 78 2 := span (by decide +kernel)

theorem range_64 : Span 64 16 :=
  piece_64
    |>.append piece_66
    |>.append piece_68
    |>.append piece_70
    |>.append piece_72
    |>.append piece_74
    |>.append piece_76
    |>.append piece_78

end ConductorDescent.Solo
