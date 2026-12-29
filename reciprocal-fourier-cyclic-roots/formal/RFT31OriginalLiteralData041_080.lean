module

public import RFT31OriginalTernaryData
public import Mathlib.Data.Fin.VecNotation

public section

namespace RFT31.OriginalTernaryPremises.Row041

/-- Original classes.tsv data row 41, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 0, 1, 2, 0, 1, 1, 1, 0, 2, 2, 2, 1,
    0, 2, 2, 1, 2, 1, 2, 1
  ]

/-- Original classes.tsv data row 41, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 1, 2, 1, 2, 2, 0, 1, 2, 2, 2, 0, 1,
    1, 1, 0, 2, 1, 0, 2, 1
  ]

/-- Ternary word pair 41 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row041

namespace RFT31.OriginalTernaryPremises.Row042

/-- Original classes.tsv data row 42, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 2, 1,
    1, 2, 1, 2, 2, 1, 2, 1
  ]

/-- Original classes.tsv data row 42, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 0, 0,
    2, 1, 0, 0, 2, 1, 2, 1
  ]

/-- Ternary word pair 42 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row042

namespace RFT31.OriginalTernaryPremises.Row043

/-- Original classes.tsv data row 43, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 2, 0, 0,
    2, 1, 0, 0, 2, 1, 1, 2
  ]

/-- Original classes.tsv data row 43, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 1, 2, 0, 0, 2, 1, 2, 1,
    2, 1, 1, 2, 2, 1, 2, 1
  ]

/-- Ternary word pair 43 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row043

namespace RFT31.OriginalTernaryPremises.Row044

/-- Original classes.tsv data row 44, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 1, 0, 0, 1, 2, 2, 2, 0, 0, 1, 1, 2, 1, 2, 1,
    2, 2, 2, 1, 2, 0, 1, 1
  ]

/-- Original classes.tsv data row 44, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 2, 1, 0, 2, 1, 1, 1, 2, 0, 1, 2, 0, 2, 2, 1,
    2, 1, 0, 0, 2, 1, 2, 1
  ]

/-- Ternary word pair 44 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row044

namespace RFT31.OriginalTernaryPremises.Row045

/-- Original classes.tsv data row 45, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 2, 0, 2, 1,
    2, 2, 0, 1, 2, 0, 1, 2
  ]

/-- Original classes.tsv data row 45, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 0, 1, 0, 1, 2,
    1, 1, 0, 2, 1, 0, 2, 1
  ]

/-- Ternary word pair 45 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row045

namespace RFT31.OriginalTernaryPremises.Row046

/-- Original classes.tsv data row 46, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 2, 1, 2, 2, 1, 2, 2, 0, 2, 1, 2, 0,
    1, 1, 0, 0, 2, 2, 1, 1
  ]

/-- Original classes.tsv data row 46, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 1, 1, 2, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 2,
    1, 2, 2, 1, 2, 1, 0, 1
  ]

/-- Ternary word pair 46 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row046

namespace RFT31.OriginalTernaryPremises.Row047

/-- Original classes.tsv data row 47, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 0, 1, 2, 2, 1, 0, 1, 0, 1, 2, 1, 2,
    0, 1, 2, 2, 1, 2, 2, 2
  ]

/-- Original classes.tsv data row 47, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 2, 2, 0, 0, 2, 1, 1, 2, 0, 2, 0, 2, 1, 2, 1,
    0, 2, 1, 1, 2, 1, 1, 1
  ]

/-- Ternary word pair 47 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row047

namespace RFT31.OriginalTernaryPremises.Row048

/-- Original classes.tsv data row 48, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 1, 1, 2, 1, 1, 2, 0, 1, 0, 1, 2, 1, 0, 0, 1,
    2, 2, 0, 2, 2, 2, 1, 2
  ]

/-- Original classes.tsv data row 48, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 2, 1, 2, 2, 2, 0, 2, 2, 1, 0, 0, 1, 2, 1, 0,
    1, 0, 2, 1, 1, 2, 1, 1
  ]

/-- Ternary word pair 48 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row048

namespace RFT31.OriginalTernaryPremises.Row049

/-- Original classes.tsv data row 49, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 1, 1, 1, 1, 2, 0, 1, 2, 1, 0, 0, 2, 0, 2,
    2, 2, 2, 1, 0, 2, 1, 2
  ]

/-- Original classes.tsv data row 49, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 2, 0, 1, 0, 1, 1, 2, 2, 2, 1, 0, 0, 2, 1, 0,
    2, 0, 2, 2, 1, 1, 1, 2
  ]

/-- Ternary word pair 49 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row049

namespace RFT31.OriginalTernaryPremises.Row050

/-- Original classes.tsv data row 50, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 1, 1, 1, 2, 1, 0, 1, 1, 2, 0, 0, 2, 0, 2,
    2, 2, 1, 2, 0, 2, 2, 1
  ]

/-- Original classes.tsv data row 50, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 1, 2, 2, 2, 1, 0, 2, 1, 1, 0, 0, 2, 0, 2,
    1, 1, 1, 2, 0, 1, 2, 2
  ]

/-- Ternary word pair 50 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row050

namespace RFT31.OriginalTernaryPremises.Row051

/-- Original classes.tsv data row 51, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 1, 1, 1, 2, 1, 0, 2, 1, 1, 0, 0, 2, 0, 2,
    2, 2, 1, 2, 0, 1, 2, 2
  ]

/-- Original classes.tsv data row 51, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 1, 0, 2, 0, 1, 1, 1, 2, 1, 2, 0, 0, 2, 2, 0,
    1, 0, 2, 2, 2, 1, 2, 1
  ]

/-- Ternary word pair 51 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row051

namespace RFT31.OriginalTernaryPremises.Row052

/-- Original classes.tsv data row 52, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 1, 2, 1, 0, 0, 2, 0, 2,
    2, 1, 2, 2, 0, 2, 1, 2
  ]

/-- Original classes.tsv data row 52, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 2, 2, 1, 2, 2, 0, 1, 1, 1, 0, 0, 2, 0, 1,
    1, 2, 1, 1, 0, 2, 2, 2
  ]

/-- Ternary word pair 52 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row052

namespace RFT31.OriginalTernaryPremises.Row053

export RFT31.OriginalTernaryPremises.Row052 (shoreA)

/-- Original classes.tsv data row 53, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 0, 2, 2, 1, 1, 1, 2, 0, 0, 2, 2, 0,
    2, 0, 1, 1, 2, 2, 2, 1
  ]

/-- Ternary word pair 53 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row053

namespace RFT31.OriginalTernaryPremises.Row054

/-- Original classes.tsv data row 54, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 1, 2, 1, 1, 1, 0, 1, 1, 2, 0, 0, 2, 0, 2,
    1, 2, 2, 2, 0, 2, 2, 1
  ]

/-- Original classes.tsv data row 54, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 1, 0, 2, 0, 2, 1, 2, 2, 1, 1, 0, 0, 2, 2, 0,
    1, 0, 1, 2, 1, 1, 2, 2
  ]

/-- Ternary word pair 54 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row054

namespace RFT31.OriginalTernaryPremises.Row055

/-- Original classes.tsv data row 55, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 1, 2, 1, 1, 2, 0, 1, 1, 1, 0, 0, 2, 0, 2,
    1, 2, 2, 1, 0, 2, 2, 2
  ]

/-- Original classes.tsv data row 55, shore B, in time order. -/
@[expose] def shoreB := @RFT31.OriginalTernaryPremises.Row055.shoreA

/-- Ternary word pair 55 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row055

namespace RFT31.OriginalTernaryPremises.Row056

export RFT31.OriginalTernaryPremises.Row055 (shoreA)

/-- Original classes.tsv data row 56, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 2, 2, 1, 2, 1, 0, 2, 2, 2, 0, 0, 2, 0, 1,
    1, 2, 1, 2, 0, 1, 1, 1
  ]

/-- Ternary word pair 56 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row056

namespace RFT31.OriginalTernaryPremises.Row057

export RFT31.OriginalTernaryPremises.Row055 (shoreA)

/-- Original classes.tsv data row 57, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 0, 2, 1, 2, 2, 2, 1, 0, 0, 2, 2, 0,
    2, 0, 1, 2, 1, 1, 1, 2
  ]

/-- Ternary word pair 57 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row057

namespace RFT31.OriginalTernaryPremises.Row058

export RFT31.OriginalTernaryPremises.Row055 (shoreA)

/-- Original classes.tsv data row 58, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 2, 0, 2, 0, 2, 2, 2, 1, 1, 2, 0, 0, 2, 1, 0,
    1, 0, 1, 1, 1, 2, 2, 1
  ]

/-- Ternary word pair 58 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row058

namespace RFT31.OriginalTernaryPremises.Row059

/-- Original classes.tsv data row 59, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 2, 2, 1, 1, 2, 0, 2, 1, 2, 0, 0, 2, 0, 1,
    1, 2, 2, 1, 0, 1, 2, 1
  ]

/-- Original classes.tsv data row 59, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 1, 0, 1, 0, 2, 2, 2, 2, 1, 2, 0, 0, 2, 2, 0,
    2, 0, 1, 1, 1, 1, 2, 1
  ]

/-- Ternary word pair 59 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row059

namespace RFT31.OriginalTernaryPremises.Row060

/-- Original classes.tsv data row 60, shore A, in time order. -/
@[expose] def shoreA := @RFT31.OriginalTernaryPremises.Row056.shoreB

export RFT31.OriginalTernaryPremises.Row056 (shoreB)

/-- Ternary word pair 60 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row060

namespace RFT31.OriginalTernaryPremises.Row061

open RFT31.OriginalTernaryPremises.Row056 renaming shoreB → shoreA

export RFT31.OriginalTernaryPremises.Row058 (shoreB)

/-- Ternary word pair 61 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row061

namespace RFT31.OriginalTernaryPremises.Row062

/-- Original classes.tsv data row 62, shore A, in time order. -/
@[expose] def shoreA : Fin 29 → Fin 3 := ![
    0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 2, 2, 1, 2, 0, 2, 1, 1,
    2, 0, 2, 1, 2, 2, 2, 1, 1, 0, 1
  ]

/-- Original classes.tsv data row 62, shore B, in time order. -/
@[expose] def shoreB : Fin 29 → Fin 3 := ![
    0, 0, 1, 1, 2, 2, 1, 0, 2, 0, 2, 1, 0, 1, 2, 0, 2, 0,
    1, 2, 2, 1, 1, 0, 0, 1, 2, 2, 1
  ]

/-- Ternary word pair 62 of the original list, with 29 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 28 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row062

namespace RFT31.OriginalTernaryPremises.Row063

/-- Original classes.tsv data row 63, shore A, in time order. -/
@[expose] def shoreA : Fin 29 → Fin 3 := ![
    0, 0, 0, 0, 0, 1, 1, 2, 0, 2, 1, 1, 2, 0, 2, 2, 2, 1,
    2, 0, 1, 0, 2, 2, 1, 1, 1, 1, 2
  ]

/-- Original classes.tsv data row 63, shore B, in time order. -/
@[expose] def shoreB : Fin 29 → Fin 3 := ![
    0, 0, 2, 0, 2, 2, 0, 1, 2, 2, 0, 1, 0, 1, 0, 2, 1, 0,
    2, 1, 0, 1, 2, 1, 1, 1, 2, 2, 1
  ]

/-- Ternary word pair 63 of the original list, with 29 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 28 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row063

namespace RFT31.OriginalTernaryPremises.Row064

/-- Original classes.tsv data row 64, shore A, in time order. -/
@[expose] def shoreA : Fin 29 → Fin 3 := ![
    0, 0, 0, 0, 0, 1, 2, 0, 1, 2, 2, 1, 1, 1, 0, 2, 2, 2,
    2, 0, 1, 1, 1, 2, 2, 1, 0, 2, 1
  ]

/-- Original classes.tsv data row 64, shore B, in time order. -/
@[expose] def shoreB : Fin 29 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 2, 1, 2, 1, 2, 0, 2, 0, 1, 2, 2, 1,
    0, 2, 0, 2, 1, 2, 1, 2, 0, 1, 1
  ]

/-- Ternary word pair 64 of the original list, with 29 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 28 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row064

namespace RFT31.OriginalTernaryPremises.Row065

/-- Original classes.tsv data row 65, shore A, in time order. -/
@[expose] def shoreA : Fin 29 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 1, 2, 1, 2, 0, 2, 2, 1, 1, 2, 0, 2,
    1, 1, 2, 2, 0, 2, 1, 2, 1, 0, 1
  ]

/-- Original classes.tsv data row 65, shore B, in time order. -/
@[expose] def shoreB : Fin 29 → Fin 3 := ![
    0, 0, 0, 1, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 1, 0, 0,
    0, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1
  ]

/-- Ternary word pair 65 of the original list, with 29 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 28 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row065

namespace RFT31.OriginalTernaryPremises.Row066

/-- Original classes.tsv data row 66, shore A, in time order. -/
@[expose] def shoreA : Fin 29 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 2, 2, 0, 2, 2, 2, 1, 2, 0, 1, 2, 1,
    0, 0, 1, 1, 0, 2, 1, 2, 1, 2, 1
  ]

/-- Original classes.tsv data row 66, shore B, in time order. -/
@[expose] def shoreB : Fin 29 → Fin 3 := ![
    0, 0, 1, 0, 2, 2, 1, 0, 1, 1, 0, 1, 0, 0, 1, 2, 1, 1,
    0, 2, 2, 2, 0, 1, 2, 2, 2, 1, 2
  ]

/-- Ternary word pair 66 of the original list, with 29 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 28 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row066

namespace RFT31.OriginalTernaryPremises.Row067

/-- Original classes.tsv data row 67, shore A, in time order. -/
@[expose] def shoreA : Fin 32 → Fin 3 := ![
    0, 0, 0, 0, 0, 1, 1, 1, 0, 2, 2, 2, 1, 2, 1, 1, 2, 0,
    2, 0, 2, 2, 1, 2, 2, 0, 1, 1, 1, 0, 2, 1
  ]

/-- Original classes.tsv data row 67, shore B, in time order. -/
@[expose] def shoreB : Fin 32 → Fin 3 := ![
    0, 0, 1, 1, 2, 2, 0, 1, 0, 0, 2, 2, 0, 1, 2, 1, 0, 1,
    2, 1, 2, 0, 1, 2, 2, 2, 1, 0, 2, 1, 0, 1
  ]

/-- Ternary word pair 67 of the original list, with 32 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 31 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row067

namespace RFT31.OriginalTernaryPremises.Row068

/-- Original classes.tsv data row 68, shore A, in time order. -/
@[expose] def shoreA : Fin 32 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 0, 2, 2, 2, 1, 2, 1, 1, 2, 0, 1, 2,
    1, 2, 1, 2, 0, 0, 1, 1, 2, 1, 0, 2, 2, 1
  ]

/-- Original classes.tsv data row 68, shore B, in time order. -/
@[expose] def shoreB : Fin 32 → Fin 3 := ![
    0, 0, 0, 1, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 2, 1, 0, 0,
    1, 1, 2, 2, 1, 2, 0, 2, 2, 2, 2, 1, 0, 1
  ]

/-- Ternary word pair 68 of the original list, with 32 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 31 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row068

namespace RFT31.OriginalTernaryPremises.Row069

/-- Original classes.tsv data row 69, shore A, in time order. -/
@[expose] def shoreA : Fin 32 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 1, 2, 0, 1, 1, 2, 2, 0, 2, 1, 1, 1,
    2, 1, 0, 2, 2, 1, 1, 0, 1, 2, 2, 0, 2, 2
  ]

/-- Original classes.tsv data row 69, shore B, in time order. -/
@[expose] def shoreB : Fin 32 → Fin 3 := ![
    0, 0, 0, 2, 0, 1, 2, 2, 0, 2, 1, 1, 2, 1, 2, 1, 2, 0,
    1, 1, 1, 0, 0, 0, 2, 1, 0, 2, 2, 1, 2, 1
  ]

/-- Ternary word pair 69 of the original list, with 32 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 31 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row069

namespace RFT31.OriginalTernaryPremises.Row070

/-- Original classes.tsv data row 70, shore A, in time order. -/
@[expose] def shoreA : Fin 32 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 2, 2, 1, 1, 2, 1, 2, 1, 0, 1, 1, 0,
    2, 2, 1, 2, 0, 1, 0, 2, 1, 2, 2, 2, 0, 1
  ]

/-- Original classes.tsv data row 70, shore B, in time order. -/
@[expose] def shoreB : Fin 32 → Fin 3 := ![
    0, 0, 0, 2, 1, 2, 0, 0, 2, 0, 1, 1, 2, 2, 1, 0, 2, 2,
    1, 2, 1, 2, 2, 0, 1, 2, 0, 0, 1, 1, 1, 1
  ]

/-- Ternary word pair 70 of the original list, with 32 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 31 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row070

namespace RFT31.OriginalTernaryPremises.Row071

/-- Original classes.tsv data row 71, shore A, in time order. -/
@[expose] def shoreA : Fin 32 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 2, 2, 1, 2, 2, 2, 2, 0, 1, 1, 1, 2,
    0, 1, 2, 0, 1, 1, 2, 1, 0, 2, 0, 2, 1, 1
  ]

/-- Original classes.tsv data row 71, shore B, in time order. -/
@[expose] def shoreB : Fin 32 → Fin 3 := ![
    0, 0, 0, 1, 0, 1, 2, 2, 1, 1, 2, 1, 0, 1, 0, 2, 2, 1,
    1, 2, 2, 0, 2, 1, 1, 0, 2, 2, 0, 2, 0, 1
  ]

/-- Ternary word pair 71 of the original list, with 32 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 31 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row071

namespace RFT31.OriginalTernaryPremises.Row072

/-- Original classes.tsv data row 72, shore A, in time order. -/
@[expose] def shoreA : Fin 32 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 0, 2, 2, 0, 2, 1, 1, 2, 1, 2, 1, 2,
    2, 1, 2, 0, 1, 1, 0, 0, 2, 2, 0, 2, 1, 1
  ]

/-- Original classes.tsv data row 72, shore B, in time order. -/
@[expose] def shoreB : Fin 32 → Fin 3 := ![
    0, 0, 0, 2, 0, 0, 1, 2, 0, 2, 1, 2, 1, 2, 0, 2, 0, 0,
    1, 1, 2, 1, 0, 1, 2, 2, 1, 1, 1, 2, 2, 1
  ]

/-- Ternary word pair 72 of the original list, with 32 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 31 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row072

namespace RFT31.OriginalTernaryPremises.Row073

/-- Original classes.tsv data row 73, shore A, in time order. -/
@[expose] def shoreA : Fin 32 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 2, 0, 1, 1,
    0, 2, 2, 1, 2, 2, 1, 2, 1, 2, 0, 1, 1, 2
  ]

/-- Original classes.tsv data row 73, shore B, in time order. -/
@[expose] def shoreB : Fin 32 → Fin 3 := ![
    0, 0, 1, 2, 2, 1, 0, 2, 1, 1, 2, 2, 1, 1, 0, 2, 0, 2,
    0, 2, 2, 0, 2, 0, 1, 1, 1, 0, 2, 0, 1, 1
  ]

/-- Ternary word pair 73 of the original list, with 32 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 31 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row073

namespace RFT31.OriginalTernaryPremises.Row074

/-- Original classes.tsv data row 74, shore A, in time order. -/
@[expose] def shoreA : Fin 32 → Fin 3 := ![
    0, 0, 0, 1, 0, 0, 2, 1, 2, 0, 1, 2, 2, 1, 2, 1, 2, 1,
    1, 1, 2, 2, 0, 0, 1, 2, 0, 1, 2, 1, 0, 2
  ]

/-- Original classes.tsv data row 74, shore B, in time order. -/
@[expose] def shoreB : Fin 32 → Fin 3 := ![
    0, 0, 0, 1, 2, 1, 2, 2, 1, 2, 2, 2, 1, 0, 0, 1, 0, 2,
    0, 2, 1, 1, 2, 2, 1, 0, 0, 0, 2, 1, 1, 1
  ]

/-- Ternary word pair 74 of the original list, with 32 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 31 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row074

namespace RFT31.OriginalTernaryPremises.Row075

/-- Original classes.tsv data row 75, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 1, 2, 2, 1, 2, 1, 1,
    2, 0, 2, 1, 2, 0, 0, 2, 1, 1, 0, 2, 2, 0, 1, 1, 2
  ]

/-- Original classes.tsv data row 75, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 0, 1, 2, 1, 2, 2, 2, 1, 0, 0, 1, 2, 2, 0, 2, 1,
    0, 2, 2, 1, 2, 1, 1, 0, 0, 1, 2, 1, 2, 1, 0, 0, 1
  ]

/-- Ternary word pair 75 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row075

namespace RFT31.OriginalTernaryPremises.Row076

/-- Original classes.tsv data row 76, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 1, 0, 2, 2, 0, 1, 2, 1, 0, 2, 1, 2,
    0, 2, 2, 1, 1, 2, 0, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1
  ]

/-- Original classes.tsv data row 76, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 2, 1, 2, 0, 2, 0, 0, 1,
    2, 2, 1, 0, 2, 1, 2, 2, 0, 1, 2, 1, 0, 0, 2, 2, 1
  ]

/-- Ternary word pair 76 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row076

namespace RFT31.OriginalTernaryPremises.Row077

/-- Original classes.tsv data row 77, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 2, 2, 0, 2, 1, 2, 1, 1,
    0, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0, 0, 0, 2, 1, 2
  ]

/-- Original classes.tsv data row 77, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 0, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2, 2, 1, 1, 0, 1,
    2, 2, 1, 0, 0, 1, 1, 2, 0, 2, 2, 0, 2, 1, 0, 1, 1
  ]

/-- Ternary word pair 77 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row077

namespace RFT31.OriginalTernaryPremises.Row078

/-- Original classes.tsv data row 78, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 1, 0, 2, 2, 1, 2,
    1, 1, 2, 2, 0, 2, 1, 1, 1, 0, 2, 0, 0, 1, 2, 0, 2
  ]

/-- Original classes.tsv data row 78, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 0, 2, 2, 0, 2, 2, 2, 1, 0, 1, 1, 1, 0, 2, 2, 1,
    0, 1, 2, 0, 2, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 1, 1
  ]

/-- Ternary word pair 78 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row078

namespace RFT31.OriginalTernaryPremises.Row079

/-- Original classes.tsv data row 79, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 1, 2, 1, 2, 1, 2, 1, 0, 0, 0, 2, 2,
    0, 2, 1, 1, 2, 0, 1, 2, 2, 1, 2, 1, 0, 1, 1, 2, 2
  ]

/-- Original classes.tsv data row 79, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 0, 1, 2, 0, 2, 2, 1,
    1, 0, 2, 2, 2, 1, 0, 2, 2, 1, 2, 2, 0, 1, 1, 0, 1
  ]

/-- Ternary word pair 79 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row079

namespace RFT31.OriginalTernaryPremises.Row080

/-- Original classes.tsv data row 80, shore A, in time order. -/
@[expose] def shoreA : Fin 35 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 2, 1, 1, 2, 0, 1, 0, 0, 0, 2, 1, 0,
    1, 0, 2, 2, 1, 2, 2, 2, 1, 1, 2, 2, 0, 1, 2, 1, 2
  ]

/-- Original classes.tsv data row 80, shore B, in time order. -/
@[expose] def shoreB : Fin 35 → Fin 3 := ![
    0, 0, 1, 0, 2, 2, 2, 0, 1, 1, 2, 1, 1, 1, 1, 0, 2, 2,
    1, 2, 0, 1, 0, 2, 2, 0, 0, 2, 0, 1, 0, 2, 1, 2, 1
  ]

/-- Ternary word pair 80 of the original list, with 35 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 34 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row080
