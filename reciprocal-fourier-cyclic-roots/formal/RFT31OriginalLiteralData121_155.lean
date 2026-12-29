module

public import RFT31OriginalTernaryData
public import Mathlib.Data.Fin.VecNotation

public section

namespace RFT31.OriginalTernaryPremises.Row121

/-- Original classes.tsv data row 121, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 2, 1, 0, 1, 2, 1, 2,
    2, 1, 1, 2, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 1, 2, 0,
    2, 1, 2, 1, 1, 2, 2, 1
  ]

/-- Original classes.tsv data row 121, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 2, 1, 1, 2, 0, 2, 2, 0, 2, 1, 1, 1, 1, 0,
    0, 2, 1, 1, 0, 0, 2, 0, 1, 2, 2, 1, 0, 1, 1, 0, 1, 2,
    2, 2, 2, 0, 0, 1, 2, 2
  ]

/-- Ternary word pair 121 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row121

namespace RFT31.OriginalTernaryPremises.Row122

/-- Original classes.tsv data row 122, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 0, 1, 1, 2, 0, 2, 2, 0, 1, 2, 1, 1,
    1, 2, 2, 1, 0, 0, 0, 2, 0, 2, 0, 2, 2, 1, 0, 1, 1, 0,
    2, 1, 2, 2, 2, 1, 1, 2
  ]

/-- Original classes.tsv data row 122, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 1, 1, 2, 0, 2, 1, 0, 2, 1, 2, 2, 2, 0,
    0, 1, 2, 2, 0, 0, 2, 0, 2, 2, 2, 1, 0, 1, 2, 0, 1, 2,
    1, 1, 1, 0, 0, 2, 1, 1
  ]

/-- Ternary word pair 122 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row122

namespace RFT31.OriginalTernaryPremises.Row123

/-- Original classes.tsv data row 123, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 0, 1, 1, 2, 2, 2, 2, 0, 2, 1, 0, 2,
    2, 2, 1, 2, 0, 0, 0, 2, 0, 2, 0, 2, 2, 1, 1, 1, 1, 0,
    1, 2, 0, 1, 1, 1, 2, 1
  ]

/-- Original classes.tsv data row 123, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 2, 2, 2, 1, 0, 1, 2, 1, 1, 2, 0, 1, 2, 0,
    0, 2, 2, 1, 0, 0, 2, 0, 1, 1, 1, 2, 0, 2, 1, 2, 2, 1,
    0, 2, 1, 0, 0, 1, 1, 2
  ]

/-- Ternary word pair 123 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row123

namespace RFT31.OriginalTernaryPremises.Row124

/-- Original classes.tsv data row 124, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 1, 2, 0, 1, 1, 1, 1,
    1, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 0, 1, 2, 2, 1, 0,
    2, 2, 2, 2, 2, 1, 1, 1
  ]

/-- Original classes.tsv data row 124, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 2, 0, 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1,
    2, 1, 1, 2, 0, 0, 2, 1, 0, 2, 2, 1, 2, 0, 2, 1, 0, 1,
    0, 2, 0, 2, 1, 2, 2, 1
  ]

/-- Ternary word pair 124 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row124

namespace RFT31.OriginalTernaryPremises.Row125

/-- Original classes.tsv data row 125, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 1, 2, 1, 1,
    1, 2, 1, 1, 0, 0, 0, 2, 0, 2, 2, 0, 0, 1, 1, 2, 2, 0,
    2, 1, 2, 2, 2, 1, 2, 2
  ]

/-- Original classes.tsv data row 125, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 0, 2, 1, 1, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1,
    2, 1, 1, 2, 0, 0, 2, 2, 0, 1, 2, 2, 2, 0, 2, 1, 0, 1,
    0, 2, 0, 2, 1, 2, 2, 1
  ]

/-- Ternary word pair 125 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row125

namespace RFT31.OriginalTernaryPremises.Row126

/-- Original classes.tsv data row 126, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 2, 0, 1, 1, 0, 2, 2, 2,
    1, 1, 2, 1, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2, 1, 0, 2, 2,
    0, 1, 1, 1, 2, 2, 1, 2
  ]

/-- Original classes.tsv data row 126, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 1, 1, 1, 2, 0, 2, 1, 2, 1, 1, 0, 2,
    0, 1, 2, 1, 0, 0, 0, 2, 2, 0, 2, 2, 2, 1, 0, 1, 2, 1,
    2, 2, 0, 1, 0, 2, 1, 2
  ]

/-- Ternary word pair 126 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row126

namespace RFT31.OriginalTernaryPremises.Row127

/-- Original classes.tsv data row 127, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 2, 0, 1, 1, 2, 2, 0, 1,
    2, 1, 2, 1, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2, 1, 0, 2, 2,
    1, 1, 0, 2, 1, 2, 1, 2
  ]

/-- Original classes.tsv data row 127, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 2, 0, 2, 2, 1, 2, 0, 0, 2, 2, 2, 1, 1, 1,
    2, 0, 2, 2, 0, 0, 2, 0, 1, 0, 1, 1, 2, 1, 0, 0, 1, 1,
    1, 2, 2, 2, 1, 0, 1, 1
  ]

/-- Ternary word pair 127 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row127

namespace RFT31.OriginalTernaryPremises.Row128

/-- Original classes.tsv data row 128, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 2, 1, 1, 1, 0, 2, 1, 2,
    0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2, 1, 2, 2, 2,
    0, 1, 2, 1, 0, 1, 2, 2
  ]

/-- Original classes.tsv data row 128, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 0, 1, 2, 2, 2, 0, 2, 1, 1, 2, 0, 1, 0, 1,
    2, 2, 2, 1, 0, 0, 2, 0, 0, 2, 1, 1, 1, 0, 1, 2, 2, 1,
    0, 2, 0, 2, 1, 1, 1, 2
  ]

/-- Ternary word pair 128 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row128

namespace RFT31.OriginalTernaryPremises.Row129

/-- Original classes.tsv data row 129, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 2, 1, 2, 1, 2, 0, 1, 0,
    1, 1, 1, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2, 1, 2, 1, 2,
    1, 0, 2, 0, 2, 2, 2, 1
  ]

/-- Original classes.tsv data row 129, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 1, 2, 2, 1, 1, 2, 0, 0, 1, 1, 0, 2,
    0, 2, 1, 1, 0, 0, 2, 2, 0, 2, 2, 1, 1, 2, 2, 1, 0, 0,
    2, 2, 0, 1, 0, 1, 2, 2
  ]

/-- Ternary word pair 129 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row129

namespace RFT31.OriginalTernaryPremises.Row130

/-- Original classes.tsv data row 130, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 2, 2, 1, 2, 0, 2, 1, 1,
    0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2, 1, 1, 2, 1,
    0, 1, 2, 2, 0, 1, 1, 1
  ]

/-- Original classes.tsv data row 130, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 0, 1, 2, 1, 1, 1, 0, 2, 0, 2, 1, 2, 2, 0,
    1, 2, 1, 1, 0, 0, 2, 0, 0, 2, 1, 2, 2, 2, 0, 1, 0, 1,
    2, 1, 1, 0, 2, 1, 2, 2
  ]

/-- Ternary word pair 130 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row130

namespace RFT31.OriginalTernaryPremises.Row131

/-- Original classes.tsv data row 131, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 1, 2, 1, 0, 1, 1, 0, 2, 2, 1,
    1, 2, 1, 1, 0, 0, 0, 2, 0, 2, 2, 0, 2, 1, 2, 0, 2, 2,
    0, 1, 1, 2, 2, 1, 2, 2
  ]

/-- Original classes.tsv data row 131, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 1, 2, 2, 1, 0, 2, 2, 2, 1, 2, 0, 2,
    0, 2, 1, 1, 0, 0, 0, 2, 2, 0, 2, 1, 1, 2, 0, 1, 1, 1,
    2, 1, 0, 1, 0, 1, 2, 2
  ]

/-- Ternary word pair 131 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row131

namespace RFT31.OriginalTernaryPremises.Row132

/-- Original classes.tsv data row 132, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 1, 2, 1, 0, 1, 2, 0, 2, 2, 2,
    1, 1, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 1, 2, 0, 2, 1,
    0, 1, 1, 1, 2, 2, 1, 1
  ]

/-- Original classes.tsv data row 132, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 1, 1, 2, 2, 0, 2, 1, 1, 2, 1, 0, 1,
    0, 2, 1, 1, 0, 0, 0, 2, 2, 0, 2, 2, 1, 1, 0, 1, 2, 2,
    1, 2, 0, 2, 0, 1, 2, 2
  ]

/-- Ternary word pair 132 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row132

namespace RFT31.OriginalTernaryPremises.Row133

/-- Original classes.tsv data row 133, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 1, 2, 2, 0, 2, 1, 2, 1, 0, 2,
    2, 1, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 1, 1, 0, 1, 2,
    1, 2, 0, 1, 1, 2, 1, 1
  ]

/-- Original classes.tsv data row 133, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 2, 2, 0, 1, 2, 0, 2, 1, 1, 1, 1,
    0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 2, 1, 1, 0, 2, 1, 0, 1,
    2, 2, 2, 2, 0, 1, 2, 2
  ]

/-- Ternary word pair 133 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row133

namespace RFT31.OriginalTernaryPremises.Row134

/-- Original classes.tsv data row 134, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 1, 2, 2, 2, 1, 2, 0, 1, 2, 2,
    0, 1, 1, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 1, 1, 1, 2, 1,
    0, 2, 1, 1, 0, 2, 2, 1
  ]

/-- Original classes.tsv data row 134, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 0, 1, 1, 1, 2, 0, 2, 1, 1, 1, 0, 1, 0, 1,
    2, 2, 1, 2, 0, 0, 2, 0, 0, 2, 2, 2, 1, 0, 1, 2, 2, 2,
    0, 2, 0, 2, 1, 1, 2, 1
  ]

/-- Ternary word pair 134 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row134

namespace RFT31.OriginalTernaryPremises.Row135

/-- Original classes.tsv data row 135, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 2, 1, 1, 0, 2, 1, 0, 1, 2, 1,
    2, 2, 1, 1, 0, 0, 0, 2, 0, 2, 2, 0, 1, 2, 2, 0, 1, 2,
    0, 2, 1, 2, 1, 1, 2, 2
  ]

/-- Original classes.tsv data row 135, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 2, 2, 2, 1, 0, 2, 1, 2, 1, 1, 0, 1,
    0, 1, 1, 1, 0, 0, 0, 2, 2, 0, 1, 1, 1, 2, 0, 1, 2, 1,
    2, 2, 0, 2, 0, 2, 2, 2
  ]

/-- Ternary word pair 135 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row135

namespace RFT31.OriginalTernaryPremises.Row136

/-- Original classes.tsv data row 136, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1,
    0, 1, 2, 1, 0, 0, 0, 2, 0, 2, 2, 0, 1, 2, 2, 2, 2, 2,
    0, 1, 1, 2, 0, 2, 1, 2
  ]

/-- Original classes.tsv data row 136, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 0, 1, 2, 2, 1, 2, 0, 2, 0, 2, 1, 1, 2, 0,
    1, 1, 1, 2, 0, 0, 2, 0, 0, 2, 1, 1, 2, 1, 0, 1, 0, 1,
    2, 2, 1, 0, 2, 2, 2, 1
  ]

/-- Ternary word pair 136 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row136

namespace RFT31.OriginalTernaryPremises.Row137

/-- Original classes.tsv data row 137, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 2, 1, 2, 0, 2, 2, 0, 1, 1, 1,
    2, 2, 1, 2, 0, 0, 0, 2, 0, 2, 2, 0, 1, 2, 1, 0, 1, 1,
    0, 2, 2, 2, 1, 1, 2, 1
  ]

/-- Original classes.tsv data row 137, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 2, 0, 2, 2, 1, 2, 0, 2, 2, 2, 2, 1, 0, 2,
    0, 1, 1, 2, 0, 0, 0, 2, 1, 0, 1, 1, 2, 1, 0, 1, 1, 1,
    1, 2, 0, 1, 0, 2, 2, 1
  ]

/-- Ternary word pair 137 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row137

namespace RFT31.OriginalTernaryPremises.Row138

/-- Original classes.tsv data row 138, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 2, 1, 2, 0, 2, 2, 1, 2, 0, 2,
    2, 2, 1, 1, 0, 0, 0, 2, 0, 2, 2, 0, 1, 2, 1, 0, 1, 1,
    2, 1, 0, 1, 1, 1, 2, 2
  ]

/-- Original classes.tsv data row 138, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 0, 1, 1, 1, 2, 0, 0, 2, 1, 1, 2, 2, 2,
    1, 0, 2, 1, 0, 0, 2, 0, 2, 0, 2, 2, 2, 1, 0, 0, 1, 2,
    2, 1, 1, 1, 2, 0, 1, 2
  ]

/-- Ternary word pair 138 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row138

namespace RFT31.OriginalTernaryPremises.Row139

/-- Original classes.tsv data row 139, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 2, 2, 1, 0, 2, 1, 0, 1, 1, 2,
    1, 1, 1, 2, 0, 0, 0, 2, 0, 2, 2, 0, 1, 1, 2, 0, 1, 2,
    0, 2, 2, 1, 2, 2, 2, 1
  ]

/-- Original classes.tsv data row 139, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 1, 2, 2, 1, 0, 1, 1, 2, 2, 2, 0, 2,
    0, 2, 1, 2, 0, 0, 0, 2, 2, 0, 2, 1, 1, 2, 0, 2, 2, 1,
    1, 1, 0, 1, 0, 1, 2, 1
  ]

/-- Ternary word pair 139 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row139

namespace RFT31.OriginalTernaryPremises.Row140

/-- Original classes.tsv data row 140, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 2, 2, 1, 1, 1, 2, 1, 0, 2, 0,
    2, 2, 1, 2, 0, 0, 0, 2, 0, 2, 2, 0, 1, 1, 2, 2, 2, 1,
    2, 0, 1, 0, 1, 1, 2, 1
  ]

/-- Original classes.tsv data row 140, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 0, 2, 2, 1, 0, 0, 2, 1, 0, 1, 1, 2,
    1, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 1, 1, 2, 0, 0, 1, 2,
    0, 2, 2, 1, 2, 1, 1, 1
  ]

/-- Ternary word pair 140 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row140

namespace RFT31.OriginalTernaryPremises.Row141

/-- Original classes.tsv data row 141, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 2, 2, 2, 0, 2, 2, 2, 1, 0, 2,
    1, 2, 2, 1, 0, 0, 0, 2, 0, 2, 2, 0, 1, 1, 1, 0, 1, 1,
    1, 2, 0, 1, 2, 1, 1, 2
  ]

/-- Original classes.tsv data row 141, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 1, 2, 1, 2, 1, 1,
    1, 0, 2, 1, 0, 0, 2, 0, 2, 0, 1, 1, 2, 2, 0, 0, 2, 1,
    2, 1, 2, 2, 2, 0, 1, 2
  ]

/-- Ternary word pair 141 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row141

namespace RFT31.OriginalTernaryPremises.Row142

/-- Original classes.tsv data row 142, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 0, 2, 2, 2, 2, 2, 1, 0, 2, 1, 2,
    0, 1, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 1, 1, 1, 1, 1, 2,
    0, 1, 2, 1, 0, 2, 1, 1
  ]

/-- Original classes.tsv data row 142, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 0, 1, 1, 2, 2, 0, 1, 1, 2, 2, 0, 2, 0, 2,
    1, 2, 1, 2, 0, 0, 2, 0, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1,
    0, 1, 0, 1, 2, 1, 2, 1
  ]

/-- Ternary word pair 142 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row142

namespace RFT31.OriginalTernaryPremises.Row143

/-- Original classes.tsv data row 143, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 0, 2, 1,
    2, 0, 1, 2, 0, 0, 0, 2, 0, 2, 2, 2, 1, 0, 1, 2, 2, 2,
    2, 0, 1, 2, 1, 0, 2, 1
  ]

/-- Original classes.tsv data row 143, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 2, 2, 1, 1, 2, 1, 1, 0, 1, 0, 1, 2, 0, 0,
    2, 2, 2, 1, 0, 0, 2, 0, 1, 1, 2, 2, 1, 2, 2, 0, 2, 0,
    2, 1, 0, 0, 1, 1, 1, 2
  ]

/-- Ternary word pair 143 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row143

namespace RFT31.OriginalTernaryPremises.Row144

/-- Original classes.tsv data row 144, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 0, 2, 1, 2, 1, 1, 1,
    2, 1, 1, 1, 0, 0, 0, 2, 0, 2, 2, 1, 0, 0, 2, 0, 1, 2,
    1, 2, 2, 2, 1, 2, 2, 2
  ]

/-- Original classes.tsv data row 144, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 2, 0, 1, 2, 0, 2, 2, 0, 2, 0, 1, 1, 2, 0,
    2, 2, 2, 1, 0, 0, 2, 2, 1, 0, 2, 1, 0, 1, 1, 0, 1, 0,
    2, 2, 1, 0, 1, 1, 1, 2
  ]

/-- Ternary word pair 144 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row144

namespace RFT31.OriginalTernaryPremises.Row145

/-- Original classes.tsv data row 145, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 2, 0, 1, 1, 1, 2, 1, 1, 0, 1, 2, 0, 2,
    2, 2, 1, 2, 0, 0, 0, 2, 0, 1, 0, 2, 2, 2, 1, 2, 2, 0,
    2, 1, 0, 1, 1, 1, 2, 1
  ]

/-- Original classes.tsv data row 145, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 2, 2, 2, 0, 1, 2, 1, 1, 2, 0, 2, 2, 0,
    0, 2, 2, 1, 0, 0, 2, 0, 2, 1, 1, 1, 0, 2, 1, 2, 2, 1,
    0, 1, 1, 0, 0, 1, 1, 2
  ]

/-- Ternary word pair 145 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row145

namespace RFT31.OriginalTernaryPremises.Row146

/-- Original classes.tsv data row 146, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 2, 0, 2, 1, 1, 0, 1, 1, 0, 1, 2, 1, 2,
    2, 2, 1, 1, 0, 0, 0, 2, 0, 1, 0, 1, 2, 2, 0, 2, 2, 0,
    2, 1, 2, 1, 1, 1, 2, 2
  ]

/-- Original classes.tsv data row 146, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 2, 1, 1, 0, 1, 1, 0, 1, 1, 2, 2, 1, 0,
    0, 2, 1, 1, 0, 0, 2, 0, 2, 1, 2, 2, 0, 2, 2, 0, 2, 2,
    1, 1, 2, 0, 0, 1, 2, 2
  ]

/-- Ternary word pair 146 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row146

namespace RFT31.OriginalTernaryPremises.Row147

/-- Original classes.tsv data row 147, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 2, 0, 2, 1, 2, 0, 2, 2, 0, 2, 2, 1, 1,
    2, 1, 1, 1, 0, 0, 0, 2, 0, 1, 0, 1, 2, 1, 0, 1, 1, 0,
    1, 1, 2, 2, 1, 2, 2, 2
  ]

/-- Original classes.tsv data row 147, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 1, 1, 1, 0,
    0, 1, 1, 2, 0, 0, 2, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 1,
    2, 2, 2, 0, 0, 2, 2, 1
  ]

/-- Ternary word pair 147 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row147

namespace RFT31.OriginalTernaryPremises.Row148

/-- Original classes.tsv data row 148, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 2, 0, 2, 1, 2, 1, 1, 1, 0, 2, 2, 0, 2,
    2, 1, 2, 2, 0, 0, 0, 2, 0, 1, 0, 1, 2, 1, 2, 2, 2, 0,
    1, 1, 0, 1, 1, 2, 1, 1
  ]

/-- Original classes.tsv data row 148, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 2, 2, 2, 1, 0, 2, 2, 2, 2, 1, 0, 2, 1, 0,
    0, 2, 1, 2, 0, 0, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 2,
    0, 1, 2, 0, 0, 1, 2, 1
  ]

/-- Ternary word pair 148 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row148

namespace RFT31.OriginalTernaryPremises.Row149

/-- Original classes.tsv data row 149, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 2, 1, 0, 1, 1, 2, 0, 2, 1, 1, 1, 0, 1,
    1, 1, 1, 2, 0, 0, 0, 2, 0, 1, 2, 0, 2, 2, 1, 0, 1, 2,
    2, 2, 0, 2, 2, 2, 2, 1
  ]

/-- Original classes.tsv data row 149, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 0, 2, 2, 1, 2, 0, 0, 1, 1, 2, 1, 1, 2,
    2, 0, 2, 1, 0, 0, 2, 0, 2, 0, 1, 1, 2, 1, 0, 0, 2, 2,
    1, 2, 2, 1, 1, 0, 1, 2
  ]

/-- Ternary word pair 149 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row149

namespace RFT31.OriginalTernaryPremises.Row150

/-- Original classes.tsv data row 150, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 0, 2, 2, 2,
    2, 1, 2, 2, 0, 0, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2,
    0, 1, 1, 1, 1, 2, 1, 1
  ]

/-- Original classes.tsv data row 150, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 2, 0, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 0, 1,
    0, 2, 1, 2, 0, 0, 0, 2, 1, 0, 1, 1, 1, 1, 0, 2, 2, 2,
    1, 1, 0, 2, 0, 1, 2, 1
  ]

/-- Ternary word pair 150 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row150

namespace RFT31.OriginalTernaryPremises.Row151

/-- Original classes.tsv data row 151, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 0, 2, 1, 2, 1, 1, 1, 0, 1, 1, 0, 2, 1, 1,
    0, 2, 2, 1, 0, 0, 0, 2, 0, 1, 2, 1, 2, 2, 2, 0, 2, 2,
    0, 1, 2, 2, 0, 1, 1, 2
  ]

/-- Original classes.tsv data row 151, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 1, 0, 1, 2, 0, 2, 2, 2, 1, 1, 0, 1,
    2, 2, 1, 2, 0, 0, 0, 2, 2, 0, 2, 0, 2, 1, 0, 1, 1, 1,
    2, 2, 0, 2, 1, 1, 2, 1
  ]

/-- Ternary word pair 151 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row151

namespace RFT31.OriginalTernaryPremises.Row152

/-- Original classes.tsv data row 152, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 2, 2, 0, 1, 0, 2, 2,
    1, 2, 2, 1, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 1, 1, 0,
    2, 0, 1, 1, 2, 1, 1, 2
  ]

/-- Original classes.tsv data row 152, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 1, 2, 0, 1, 2, 1, 2, 1, 2, 0, 2, 2, 0,
    2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 0, 2, 1, 2, 1, 2, 1,
    0, 1, 1, 0, 1, 0, 2, 2
  ]

/-- Ternary word pair 152 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row152

namespace RFT31.OriginalTernaryPremises.Row153

/-- Original classes.tsv data row 153, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 0, 1, 1, 2, 1, 1, 2, 0, 1, 0, 1, 2,
    1, 1, 1, 1, 0, 0, 0, 2, 2, 0, 0, 2, 2, 1, 2, 2, 1, 0,
    2, 0, 2, 1, 2, 2, 2, 2
  ]

/-- Original classes.tsv data row 153, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 2, 2, 0, 2, 2, 1, 1, 1, 2, 0, 2, 1, 0,
    2, 0, 2, 1, 0, 0, 2, 0, 2, 1, 1, 0, 1, 1, 2, 2, 2, 1,
    0, 1, 2, 0, 1, 0, 1, 2
  ]

/-- Ternary word pair 153 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row153

namespace RFT31.OriginalTernaryPremises.Row154

/-- Original classes.tsv data row 154, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 0, 1, 2, 1, 2, 1, 1, 0, 2, 0, 1, 2,
    2, 2, 2, 1, 0, 0, 0, 2, 2, 0, 0, 2, 1, 2, 1, 2, 2, 0,
    1, 0, 2, 1, 1, 1, 1, 2
  ]

/-- Original classes.tsv data row 154, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 2, 1, 0, 2, 1, 1, 2, 2, 2, 0, 2, 2, 0,
    2, 0, 1, 1, 0, 0, 2, 0, 2, 1, 2, 0, 1, 2, 2, 1, 1, 1,
    0, 1, 1, 0, 1, 0, 2, 2
  ]

/-- Ternary word pair 154 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row154

namespace RFT31.OriginalTernaryPremises.Row155

/-- Original classes.tsv data row 155, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 0, 2, 2, 1, 1, 2, 2, 0, 2, 0, 2, 1,
    1, 2, 1, 2, 0, 0, 0, 2, 2, 0, 0, 1, 1, 2, 2, 1, 1, 0,
    1, 0, 1, 2, 2, 1, 2, 1
  ]

/-- Original classes.tsv data row 155, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 2, 2, 0, 1, 2, 1, 1, 1, 2, 0, 2, 2, 0,
    2, 0, 2, 2, 0, 0, 2, 0, 2, 1, 1, 0, 2, 1, 2, 2, 2, 1,
    0, 1, 1, 0, 1, 0, 1, 1
  ]

/-- Ternary word pair 155 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row155
