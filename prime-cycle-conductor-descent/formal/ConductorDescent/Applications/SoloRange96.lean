module

public import ConductorDescent.Applications.SoloRoster

/-!
# One-row checks at mask indices 96 through 111
-/

public section

namespace ConductorDescent.Solo

theorem piece_96 : Span 96 2 := span (by decide +kernel)

theorem piece_98 : Span 98 2 := span (by decide +kernel)

theorem piece_100 : Span 100 2 := span (by decide +kernel)

theorem piece_102 : Span 102 2 := span (by decide +kernel)

theorem piece_104 : Span 104 2 := span (by decide +kernel)

theorem piece_106 : Span 106 2 := span (by decide +kernel)

theorem piece_108 : Span 108 2 := span (by decide +kernel)

theorem piece_110 : Span 110 2 := span (by decide +kernel)

theorem range_96 : Span 96 16 :=
  piece_96
    |>.append piece_98
    |>.append piece_100
    |>.append piece_102
    |>.append piece_104
    |>.append piece_106
    |>.append piece_108
    |>.append piece_110

end ConductorDescent.Solo
