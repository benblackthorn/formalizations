module

public import RFT31OriginalTernaryData
public import Mathlib.Data.Fin.VecNotation

public section

namespace RFT31.OriginalTernaryPremises.Row081

/-- Original classes.tsv data row 81, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 1, 1, 1,
    0, 2, 1, 0, 1, 1, 1, 2, 1, 1, 0, 2, 2, 2, 1, 1, 2
  ]

/-- Original classes.tsv data row 81, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 1, 0, 1, 2, 1, 1, 0, 2, 1, 0, 2, 0, 2, 0, 2, 2,
    1, 1, 1, 2, 0, 1, 2, 2, 0, 2, 1, 0, 0, 1, 2, 1, 2
  ]

/-- Ternary word pair 81 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row081

namespace RFT31.OriginalTernaryPremises.Row082

/-- Original classes.tsv data row 82, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 1, 1, 2, 0, 2, 2, 1, 1, 2, 1, 0, 1,
    1, 1, 0, 1, 2, 0, 2, 0, 2, 2, 2, 1, 0, 0, 2, 2, 2
  ]

/-- Original classes.tsv data row 82, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 1, 0, 2, 1, 2, 2, 0, 1, 2, 1, 2, 0, 2, 0, 2, 2,
    0, 1, 1, 1, 0, 2, 1, 2, 2, 1, 1, 0, 0, 1, 1, 0, 2
  ]

/-- Ternary word pair 82 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row082

namespace RFT31.OriginalTernaryPremises.Row083

/-- Original classes.tsv data row 83, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 1, 2, 2, 0, 2, 2, 1, 2, 2, 1, 0, 2,
    2, 2, 0, 1, 1, 0, 1, 0, 2, 2, 1, 2, 0, 0, 1, 1, 1
  ]

/-- Original classes.tsv data row 83, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 1, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 2, 0, 2, 1, 2,
    0, 1, 1, 0, 2, 0, 2, 2, 2, 1, 0, 1, 2, 1, 1, 0, 2
  ]

/-- Ternary word pair 83 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row083

namespace RFT31.OriginalTernaryPremises.Row084

export RFT31.OriginalTernaryPremises.Row083 (shoreA)

/-- Original classes.tsv data row 84, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 1, 1, 2, 1, 0, 1, 2, 2,
    2, 0, 2, 0, 1, 1, 0, 2, 1, 2, 0, 2, 2, 2, 1, 2, 1
  ]

/-- Ternary word pair 84 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row084

namespace RFT31.OriginalTernaryPremises.Row085

/-- Original classes.tsv data row 85, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 0, 1,
    2, 1, 0, 1, 2, 0, 2, 0, 2, 1, 1, 1, 0, 0, 1, 1, 2
  ]

/-- Original classes.tsv data row 85, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 1, 0, 1, 1, 2, 2, 0, 1, 2, 1, 1, 0, 2, 0, 2, 1,
    0, 2, 1, 1, 0, 2, 2, 2, 2, 2, 1, 0, 0, 1, 2, 0, 1
  ]

/-- Ternary word pair 85 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row085

namespace RFT31.OriginalTernaryPremises.Row086

/-- Original classes.tsv data row 86, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 2, 1, 2, 0, 1, 1, 1, 1, 2, 2, 0, 2,
    2, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 1, 0, 0, 2, 2, 1
  ]

/-- Original classes.tsv data row 86, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 2, 2, 2, 1, 0, 1, 1, 2,
    2, 0, 2, 0, 2, 2, 0, 1, 2, 1, 0, 1, 2, 1, 1, 1, 2
  ]

/-- Ternary word pair 86 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row086

namespace RFT31.OriginalTernaryPremises.Row087

/-- Original classes.tsv data row 87, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 1, 1, 2, 0, 0, 1, 1, 1, 1, 0, 2, 0, 2, 2, 0,
    2, 2, 1, 0, 2, 2, 2, 2, 1, 1, 0, 1, 1, 2, 0, 1, 2
  ]

/-- Original classes.tsv data row 87, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 1, 2, 1, 0, 1, 2, 2,
    0, 2, 2, 0, 1, 0, 1, 2, 1, 2, 0, 2, 2, 2, 1, 0, 1
  ]

/-- Ternary word pair 87 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row087

namespace RFT31.OriginalTernaryPremises.Row088

/-- Original classes.tsv data row 88, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 1, 1, 2, 0, 0, 2, 2, 2, 0, 0, 1, 0, 1, 2, 1,
    2, 1, 2, 0, 1, 1, 2, 1, 1, 2, 0, 2, 1, 0, 2, 2, 1
  ]

/-- Original classes.tsv data row 88, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 1, 0, 2, 0, 2, 2, 0, 2, 2, 1, 1, 0, 1, 0, 2, 1,
    1, 1, 1, 1, 0, 1, 2, 0, 2, 2, 2, 0, 0, 1, 2, 2, 1
  ]

/-- Ternary word pair 88 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row088

namespace RFT31.OriginalTernaryPremises.Row089

/-- Original classes.tsv data row 89, shore A, in time order. -/
@[expose] def shoreA : Fin 38 → Fin 3 := ![
    0, 0, 0, 0, 0, 1, 2, 1, 0, 2, 1, 1, 0, 1, 2, 0, 1, 1,
    2, 2, 2, 1, 2, 1, 0, 2, 1, 2, 0, 0, 1, 1, 0, 2, 2, 2,
    1, 2
  ]

/-- Original classes.tsv data row 89, shore B, in time order. -/
@[expose] def shoreB : Fin 38 → Fin 3 := ![
    0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 2, 2, 1, 2, 1, 0, 2, 1,
    0, 0, 2, 0, 2, 0, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 1, 2,
    1, 2
  ]

/-- Ternary word pair 89 of the original list, with 38 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 37 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row089

namespace RFT31.OriginalTernaryPremises.Row090

/-- Original classes.tsv data row 90, shore A, in time order. -/
@[expose] def shoreA : Fin 38 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 2, 1, 1, 0, 1, 2, 0,
    0, 1, 2, 2, 1, 1, 2, 1, 2, 1, 2, 2, 0, 2, 1, 1, 0, 2,
    1, 2
  ]

/-- Original classes.tsv data row 90, shore B, in time order. -/
@[expose] def shoreB : Fin 38 → Fin 3 := ![
    0, 0, 0, 1, 1, 1, 0, 2, 0, 0, 2, 1, 1, 2, 0, 2, 2, 2,
    2, 1, 2, 0, 1, 0, 0, 1, 1, 2, 0, 2, 1, 2, 2, 1, 0, 1,
    2, 1
  ]

/-- Ternary word pair 90 of the original list, with 38 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 37 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row090

namespace RFT31.OriginalTernaryPremises.Row091

/-- Original classes.tsv data row 91, shore A, in time order. -/
@[expose] def shoreA : Fin 38 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 2, 0, 1, 1, 2, 2, 1, 0, 1, 0, 0, 2,
    2, 2, 0, 1, 2, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 0, 2, 1,
    2, 1
  ]

/-- Original classes.tsv data row 91, shore B, in time order. -/
@[expose] def shoreB : Fin 38 → Fin 3 := ![
    0, 0, 1, 0, 0, 2, 0, 1, 1, 1, 0, 2, 1, 1, 0, 1, 2, 2,
    1, 2, 0, 1, 0, 2, 0, 0, 1, 2, 2, 2, 1, 2, 2, 1, 2, 0,
    2, 1
  ]

/-- Ternary word pair 91 of the original list, with 38 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 37 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row091

namespace RFT31.OriginalTernaryPremises.Row092

/-- Original classes.tsv data row 92, shore A, in time order. -/
@[expose] def shoreA : Fin 38 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 2, 1, 2, 2, 2, 0, 1, 2, 2, 0, 0, 1,
    0, 0, 2, 2, 1, 1, 1, 1, 2, 2, 1, 0, 1, 2, 1, 1, 0, 2,
    1, 2
  ]

/-- Original classes.tsv data row 92, shore B, in time order. -/
@[expose] def shoreB : Fin 38 → Fin 3 := ![
    0, 0, 0, 0, 2, 1, 1, 0, 1, 2, 0, 1, 2, 1, 1, 2, 2, 0,
    1, 0, 2, 2, 1, 2, 2, 0, 0, 2, 0, 2, 1, 2, 1, 2, 1, 0,
    1, 1
  ]

/-- Ternary word pair 92 of the original list, with 38 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 37 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row092

namespace RFT31.OriginalTernaryPremises.Row093

/-- Original classes.tsv data row 93, shore A, in time order. -/
@[expose] def shoreA : Fin 38 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 2, 2, 0, 1, 0, 0, 2, 0, 1, 2, 2, 1,
    1, 2, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 2, 1, 2, 1, 2, 1,
    2, 2
  ]

/-- Original classes.tsv data row 93, shore B, in time order. -/
@[expose] def shoreB : Fin 38 → Fin 3 := ![
    0, 0, 0, 1, 2, 0, 2, 2, 1, 0, 1, 2, 2, 2, 2, 0, 0, 2,
    1, 0, 1, 1, 0, 1, 0, 2, 1, 1, 0, 2, 1, 2, 1, 2, 0, 1,
    1, 2
  ]

/-- Ternary word pair 93 of the original list, with 38 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 37 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row093

namespace RFT31.OriginalTernaryPremises.Row094

/-- Original classes.tsv data row 94, shore A, in time order. -/
@[expose] def shoreA : Fin 41 → Fin 3 := ![
    0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 1, 0, 2, 2, 2, 1, 0,
    1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1, 0, 1, 2, 2, 2, 0,
    1, 1, 2, 2, 1
  ]

/-- Original classes.tsv data row 94, shore B, in time order. -/
@[expose] def shoreB : Fin 41 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 2, 0, 2, 2, 0, 1, 2, 1, 0, 0, 2, 2,
    1, 2, 1, 1, 1, 1, 2, 1, 2, 2, 0, 0, 1, 2, 1, 0, 2, 2,
    0, 2, 1, 0, 1
  ]

/-- Ternary word pair 94 of the original list, with 41 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 40 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row094

namespace RFT31.OriginalTernaryPremises.Row095

/-- Original classes.tsv data row 95, shore A, in time order. -/
@[expose] def shoreA : Fin 41 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 0, 0, 1, 2, 0, 2, 1, 2, 2, 0, 1, 2,
    1, 2, 2, 1, 0, 1, 2, 2, 1, 2, 1, 0, 2, 2, 1, 2, 0, 2,
    1, 0, 0, 1, 1
  ]

/-- Original classes.tsv data row 95, shore B, in time order. -/
@[expose] def shoreB : Fin 41 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 0,
    0, 1, 2, 1, 0, 1, 2, 1, 0, 0, 2, 0, 2, 2, 1, 1, 1, 1,
    2, 2, 0, 2, 1
  ]

/-- Ternary word pair 95 of the original list, with 41 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 40 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row095

namespace RFT31.OriginalTernaryPremises.Row096

/-- Original classes.tsv data row 96, shore A, in time order. -/
@[expose] def shoreA : Fin 41 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 2, 1, 2, 0, 2, 1, 1, 2, 1, 0, 2, 2,
    0, 1, 2, 1, 1, 2, 0, 2, 1, 2, 1, 1, 0, 0, 0, 0, 1, 2,
    2, 0, 2, 2, 1
  ]

/-- Original classes.tsv data row 96, shore B, in time order. -/
@[expose] def shoreB : Fin 41 → Fin 3 := ![
    0, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 1, 0, 2, 2, 1,
    1, 1, 2, 2, 1, 2, 0, 2, 0, 2, 0, 2, 1, 2, 2, 1, 1, 1,
    2, 2, 0, 1, 1
  ]

/-- Ternary word pair 96 of the original list, with 41 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 40 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row096

namespace RFT31.OriginalTernaryPremises.Row097

/-- Original classes.tsv data row 97, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 2, 2, 2, 1, 0, 2, 1, 1,
    2, 1, 2, 1, 0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 1, 1, 1, 2,
    0, 1, 2, 2, 1, 2, 1, 2
  ]

/-- Original classes.tsv data row 97, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 2, 2, 0, 1, 0, 1, 1, 2, 0, 1, 1, 0, 1, 1,
    0, 1, 2, 1, 0, 0, 2, 2, 1, 1, 0, 2, 0, 2, 2, 1, 0, 2,
    2, 0, 2, 2, 0, 2, 1, 2
  ]

/-- Ternary word pair 97 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row097

namespace RFT31.OriginalTernaryPremises.Row098

/-- Original classes.tsv data row 98, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 2, 1, 2, 0, 1, 1, 1, 1, 0, 2, 1, 2,
    2, 2, 1, 2, 0, 0, 0, 0, 2, 0, 1, 2, 1, 0, 2, 2, 2, 2,
    0, 1, 2, 1, 1, 1, 2, 1
  ]

/-- Original classes.tsv data row 98, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 1, 2, 0, 2, 0, 2, 2, 1, 0, 2, 2, 0, 1, 2,
    0, 2, 2, 1, 0, 0, 2, 2, 2, 1, 0, 1, 0, 1, 1, 2, 0, 1,
    1, 0, 2, 1, 0, 1, 1, 2
  ]

/-- Ternary word pair 98 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row098

namespace RFT31.OriginalTernaryPremises.Row099

/-- Original classes.tsv data row 99, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 2, 1, 2, 0, 2, 2, 2, 1, 0, 2, 1, 1,
    1, 2, 2, 1, 0, 0, 0, 0, 2, 0, 1, 2, 1, 0, 1, 1, 1, 2,
    0, 1, 2, 2, 2, 1, 1, 2
  ]

/-- Original classes.tsv data row 99, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 2, 0, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 2, 0,
    2, 2, 1, 2, 0, 0, 2, 2, 1, 0, 1, 2, 0, 2, 2, 0, 1, 1,
    1, 0, 1, 0, 1, 1, 2, 1
  ]

/-- Ternary word pair 99 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row099

namespace RFT31.OriginalTernaryPremises.Row100

/-- Original classes.tsv data row 100, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 0, 1, 1, 2, 0, 2, 1, 1, 1, 2, 1, 0,
    1, 2, 2, 1, 0, 0, 0, 0, 2, 2, 0, 2, 2, 1, 0, 1, 2, 2,
    2, 1, 2, 0, 2, 1, 1, 2
  ]

/-- Original classes.tsv data row 100, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 2, 0, 2, 1, 1, 2, 2, 0, 2, 0, 1, 0, 1, 1, 0,
    1, 1, 1, 2, 0, 0, 2, 1, 0, 1, 2, 2, 1, 1, 0, 1, 0, 2,
    0, 2, 2, 0, 2, 2, 2, 1
  ]

/-- Ternary word pair 100 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row100

namespace RFT31.OriginalTernaryPremises.Row101

/-- Original classes.tsv data row 101, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 0, 1, 2, 0, 2, 1, 1, 0, 1, 2, 1, 1,
    2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 1, 0, 1, 2, 2, 0,
    2, 1, 2, 2, 1, 1, 1, 1
  ]

/-- Original classes.tsv data row 101, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 2, 0, 2, 0, 2, 2, 2, 1, 2, 0, 1, 0, 2, 1,
    0, 2, 2, 1, 0, 0, 2, 2, 1, 0, 1, 0, 1, 1, 1, 2, 1, 0,
    2, 0, 1, 2, 0, 1, 1, 2
  ]

/-- Ternary word pair 101 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row101

namespace RFT31.OriginalTernaryPremises.Row102

/-- Original classes.tsv data row 102, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 1, 0, 1, 1, 2, 2, 0, 2,
    1, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 1, 2, 2, 0, 2, 2,
    1, 1, 0, 1, 2, 1, 2, 1
  ]

/-- Original classes.tsv data row 102, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 0, 2, 2, 0, 2, 2, 2, 1, 1, 2, 0, 1, 0, 2,
    0, 2, 2, 1, 0, 0, 2, 2, 0, 1, 1, 0, 1, 1, 1, 2, 2, 1,
    0, 2, 0, 1, 0, 1, 1, 2
  ]

/-- Ternary word pair 102 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row102

namespace RFT31.OriginalTernaryPremises.Row103

/-- Original classes.tsv data row 103, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 0, 1, 2, 2, 1, 0, 2, 1, 2, 1, 0, 1,
    2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 1, 1, 2, 0, 1, 2,
    1, 2, 0, 2, 1, 1, 1, 1
  ]

/-- Original classes.tsv data row 103, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 1, 0, 1, 0, 2, 0, 1, 2, 2, 1, 1, 1, 0, 2,
    1, 0, 1, 2, 0, 0, 2, 2, 2, 0, 2, 0, 1, 0, 2, 1, 1, 2,
    2, 2, 0, 1, 2, 0, 2, 1
  ]

/-- Ternary word pair 103 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row103

namespace RFT31.OriginalTernaryPremises.Row104

/-- Original classes.tsv data row 104, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 2, 2, 2, 1, 0,
    2, 1, 2, 2, 0, 0, 0, 0, 2, 2, 0, 1, 2, 1, 0, 1, 2, 1,
    1, 1, 2, 0, 1, 2, 1, 1
  ]

/-- Original classes.tsv data row 104, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 1, 1, 2, 2, 0, 2, 0, 2, 0, 1, 2, 0,
    2, 2, 1, 1, 0, 0, 2, 2, 0, 2, 2, 2, 1, 1, 0, 1, 0, 1,
    0, 2, 1, 0, 1, 1, 2, 2
  ]

/-- Ternary word pair 104 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row104

namespace RFT31.OriginalTernaryPremises.Row105

/-- Original classes.tsv data row 105, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 0, 2, 2, 1, 1, 0, 1, 1, 1, 2, 0, 1,
    2, 1, 2, 2, 0, 0, 0, 0, 2, 2, 0, 1, 1, 2, 2, 0, 2, 2,
    2, 1, 0, 2, 1, 2, 1, 1
  ]

/-- Original classes.tsv data row 105, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 1, 0, 2, 1, 1, 2, 1, 2, 0, 2, 0, 2,
    0, 2, 1, 1, 0, 0, 2, 2, 0, 2, 2, 0, 1, 2, 2, 1, 2, 1,
    0, 1, 0, 1, 0, 1, 2, 2
  ]

/-- Ternary word pair 105 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row105

namespace RFT31.OriginalTernaryPremises.Row106

/-- Original classes.tsv data row 106, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 0, 2, 2, 1, 2, 0, 1, 1, 2, 1, 0, 1,
    1, 1, 1, 2, 0, 0, 0, 0, 2, 2, 0, 1, 1, 2, 1, 0, 2, 2,
    1, 2, 0, 2, 2, 2, 2, 1
  ]

/-- Original classes.tsv data row 106, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 1, 0, 2, 2, 1, 2, 1, 2, 0, 1, 0, 2,
    0, 2, 2, 1, 0, 0, 2, 2, 0, 2, 2, 0, 1, 1, 2, 1, 2, 1,
    0, 2, 0, 1, 0, 1, 1, 2
  ]

/-- Ternary word pair 106 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row106

namespace RFT31.OriginalTernaryPremises.Row107

/-- Original classes.tsv data row 107, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 2, 2, 0, 1, 1, 1, 2,
    2, 1, 2, 1, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 1, 1, 0,
    2, 2, 2, 1, 1, 2, 1, 2
  ]

/-- Original classes.tsv data row 107, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 2, 0, 1, 2, 2, 2, 0, 2, 2, 0, 1, 2, 2, 1, 0,
    1, 0, 1, 2, 0, 0, 2, 1, 0, 2, 1, 1, 1, 0, 1, 1, 0, 2,
    1, 1, 2, 0, 2, 0, 2, 1
  ]

/-- Ternary word pair 107 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row107

namespace RFT31.OriginalTernaryPremises.Row108

/-- Original classes.tsv data row 108, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 2, 2, 1, 0, 1, 2, 1, 1,
    1, 1, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 1, 1, 2, 0,
    2, 1, 2, 2, 2, 2, 1, 1
  ]

/-- Original classes.tsv data row 108, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 2, 0, 1, 0, 1, 2, 1, 1, 0, 2, 1, 0, 2, 1, 1,
    1, 0, 1, 2, 0, 0, 2, 1, 0, 2, 0, 2, 1, 2, 2, 0, 1, 2,
    0, 1, 2, 2, 2, 0, 2, 1
  ]

/-- Ternary word pair 108 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row108

namespace RFT31.OriginalTernaryPremises.Row109

/-- Original classes.tsv data row 109, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 2, 2, 1, 1, 2,
    0, 2, 1, 1, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 1,
    1, 2, 2, 1, 0, 1, 2, 2
  ]

/-- Original classes.tsv data row 109, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 2, 0, 2, 2, 2, 1, 1, 0, 1, 0, 2, 0, 2, 1, 0,
    2, 1, 2, 1, 0, 0, 2, 1, 0, 1, 1, 1, 2, 2, 0, 2, 0, 1,
    0, 1, 2, 0, 1, 2, 1, 2
  ]

/-- Ternary word pair 109 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row109

namespace RFT31.OriginalTernaryPremises.Row110

/-- Original classes.tsv data row 110, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 2, 1, 0, 2, 2, 2,
    1, 2, 2, 1, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 1, 2,
    0, 1, 1, 1, 2, 1, 1, 2
  ]

/-- Original classes.tsv data row 110, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 1, 2, 2, 0, 1, 2, 1, 2, 0, 1, 1, 2, 0,
    2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 2, 1, 2, 1, 0,
    2, 2, 1, 0, 1, 0, 2, 2
  ]

/-- Ternary word pair 110 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row110

namespace RFT31.OriginalTernaryPremises.Row111

/-- Original classes.tsv data row 111, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 0, 2, 0, 1, 1, 0, 1, 2, 1, 2, 2,
    2, 1, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 1, 0, 2, 2, 0, 2,
    1, 2, 1, 1, 1, 2, 1, 1
  ]

/-- Original classes.tsv data row 111, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 1, 0, 2, 0, 1, 2, 1, 0, 2, 2, 0, 1, 2, 1,
    1, 0, 1, 2, 0, 0, 2, 2, 2, 0, 1, 0, 2, 1, 2, 0, 1, 1,
    0, 2, 1, 2, 2, 0, 2, 1
  ]

/-- Ternary word pair 111 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row111

namespace RFT31.OriginalTernaryPremises.Row112

/-- Original classes.tsv data row 112, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 0, 2, 2, 1, 2, 1, 2, 1, 0, 2, 1,
    0, 2, 2, 1, 0, 0, 0, 0, 2, 2, 2, 0, 1, 1, 2, 1, 2, 1,
    2, 0, 1, 2, 0, 1, 1, 2
  ]

/-- Original classes.tsv data row 112, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 1, 1, 1, 2, 0, 2, 0, 1, 0, 2, 1, 0,
    1, 1, 2, 2, 0, 0, 2, 2, 0, 2, 2, 2, 2, 1, 0, 1, 0, 2,
    0, 1, 2, 0, 2, 2, 1, 1
  ]

/-- Ternary word pair 112 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row112

namespace RFT31.OriginalTernaryPremises.Row113

/-- Original classes.tsv data row 113, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 2, 1, 0, 2, 1, 2, 2, 0,
    1, 2, 1, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 1, 2, 0, 1,
    2, 1, 1, 0, 2, 1, 2, 1
  ]

/-- Original classes.tsv data row 113, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 2, 0, 1, 1, 2, 0, 1, 1, 0, 1, 2, 2, 2, 1,
    1, 0, 1, 1, 0, 0, 2, 0, 1, 0, 2, 2, 1, 0, 2, 2, 0, 2,
    1, 1, 1, 2, 2, 0, 2, 2
  ]

/-- Ternary word pair 113 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row113

namespace RFT31.OriginalTernaryPremises.Row114

/-- Original classes.tsv data row 114, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 1, 2, 1, 0,
    1, 2, 1, 1, 0, 0, 0, 0, 2, 2, 2, 2, 0, 1, 1, 2, 2, 0,
    2, 1, 2, 0, 2, 1, 2, 2
  ]

/-- Original classes.tsv data row 114, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 2, 0, 2, 1, 1, 0, 1, 1, 0, 1, 2, 1, 1, 2,
    2, 0, 1, 2, 0, 0, 2, 0, 1, 0, 1, 2, 2, 0, 2, 2, 0, 2,
    1, 2, 2, 1, 1, 0, 2, 1
  ]

/-- Ternary word pair 114 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row114

namespace RFT31.OriginalTernaryPremises.Row115

/-- Original classes.tsv data row 115, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 1, 0, 2, 2, 1, 2, 0, 2, 2, 1, 0,
    2, 2, 1, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 1, 1, 2, 1, 0,
    1, 1, 2, 0, 1, 1, 2, 1
  ]

/-- Original classes.tsv data row 115, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 0, 2, 1, 1, 0, 1, 1, 0, 2, 2, 1, 2, 1,
    2, 0, 1, 1, 0, 0, 2, 0, 2, 0, 1, 2, 2, 0, 2, 2, 0, 1,
    1, 2, 1, 2, 1, 0, 2, 2
  ]

/-- Ternary word pair 115 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row115

namespace RFT31.OriginalTernaryPremises.Row116

/-- Original classes.tsv data row 116, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 1, 0, 1, 2, 2, 0, 2,
    0, 2, 2, 1, 0, 0, 0, 0, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2,
    1, 1, 0, 1, 0, 1, 1, 2
  ]

/-- Original classes.tsv data row 116, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 2, 0, 1, 1, 2, 1, 0, 2, 2, 0, 1, 1, 2, 1, 0,
    1, 0, 1, 2, 0, 0, 2, 1, 0, 2, 2, 1, 2, 0, 1, 1, 0, 2,
    2, 1, 2, 0, 2, 0, 2, 1
  ]

/-- Ternary word pair 116 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row116

namespace RFT31.OriginalTernaryPremises.Row117

/-- Original classes.tsv data row 117, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 1, 2, 1, 2, 0,
    1, 2, 2, 1, 0, 0, 0, 0, 2, 2, 2, 1, 0, 2, 2, 2, 0, 2,
    1, 2, 1, 0, 2, 1, 1, 2
  ]

/-- Original classes.tsv data row 117, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 0, 1, 0, 2, 1, 1, 0, 1, 2, 0, 2, 2, 2, 2, 1,
    1, 0, 2, 1, 0, 0, 2, 0, 2, 0, 1, 2, 2, 0, 2, 1, 0, 1,
    1, 1, 1, 2, 2, 0, 1, 2
  ]

/-- Ternary word pair 117 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row117

namespace RFT31.OriginalTernaryPremises.Row118

/-- Original classes.tsv data row 118, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 2, 0, 2, 2, 1, 0, 1,
    0, 1, 2, 2, 0, 0, 0, 0, 2, 2, 2, 1, 2, 2, 2, 1, 0, 1,
    1, 2, 0, 2, 0, 2, 1, 1
  ]

/-- Original classes.tsv data row 118, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 2, 0, 1, 0, 1, 2, 2, 1, 0, 2, 1, 0, 1, 1, 1,
    1, 0, 2, 1, 0, 0, 2, 1, 0, 2, 0, 2, 1, 1, 2, 0, 1, 2,
    0, 2, 2, 2, 2, 0, 1, 2
  ]

/-- Ternary word pair 118 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row118

namespace RFT31.OriginalTernaryPremises.Row119

/-- Original classes.tsv data row 119, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 1, 2, 0, 2, 2, 2, 2, 1,
    2, 1, 1, 2, 0, 0, 0, 0, 2, 2, 1, 0, 2, 0, 2, 1, 0, 1,
    1, 1, 1, 2, 1, 2, 2, 1
  ]

/-- Original classes.tsv data row 119, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 2, 0, 2, 2, 2, 1, 0, 2, 2, 0, 2, 2, 1, 0, 1,
    0, 2, 2, 1, 0, 0, 2, 1, 0, 1, 1, 1, 2, 0, 1, 1, 0, 1,
    1, 2, 0, 2, 0, 1, 1, 2
  ]

/-- Ternary word pair 119 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row119

namespace RFT31.OriginalTernaryPremises.Row120

/-- Original classes.tsv data row 120, shore A, in time order. -/
@[expose] def shoreA : Fin 44 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 2, 0, 2, 0, 1, 1, 1, 0, 1, 1, 2, 1,
    2, 1, 2, 2, 0, 0, 0, 0, 2, 2, 1, 0, 1, 0, 2, 2, 2, 0,
    2, 2, 1, 2, 1, 2, 1, 1
  ]

/-- Original classes.tsv data row 120, shore B, in time order. -/
@[expose] def shoreB : Fin 44 → Fin 3 := ![
    0, 0, 1, 1, 0, 2, 0, 2, 1, 1, 1, 0, 1, 2, 0, 1, 2, 2,
    1, 0, 2, 2, 0, 0, 2, 2, 0, 1, 0, 1, 2, 2, 2, 0, 2, 1,
    0, 2, 1, 1, 2, 0, 1, 1
  ]

/-- Ternary word pair 120 of the original list, with 44 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 43 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row120
