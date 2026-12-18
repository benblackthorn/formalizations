module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 80 through 95
-/

public section

namespace ConductorDescent.Solo

theorem piece_80 : Span 80 2 := span (by decide +kernel)

theorem piece_82 : Span 82 2 := span (by decide +kernel)

theorem piece_84 : Span 84 2 := span (by decide +kernel)

theorem piece_86 : Span 86 2 := span (by decide +kernel)

theorem piece_88 : Span 88 2 := span (by decide +kernel)

theorem piece_90 : Span 90 2 := span (by decide +kernel)

theorem piece_92 : Span 92 2 := span (by decide +kernel)

theorem piece_94 : Span 94 2 := span (by decide +kernel)

theorem range_80 : Span 80 16 :=
  piece_80
    |>.append piece_82
    |>.append piece_84
    |>.append piece_86
    |>.append piece_88
    |>.append piece_90
    |>.append piece_92
    |>.append piece_94

end ConductorDescent.Solo
