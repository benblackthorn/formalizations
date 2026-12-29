module

public import RFT31OriginalTernaryData
public import Mathlib.Data.Fin.VecNotation

public section

namespace RFT31.OriginalTernaryPremises.Row001

/-- Original classes.tsv data row 1, shore A. -/
@[expose] def shoreA : Fin 2 → Fin 3 := ![1, 2]

/-- Original classes.tsv data row 1, shore B. -/
@[expose] def shoreB := @RFT31.OriginalTernaryPremises.Row001.shoreA

/-- Both physical shores are retained even though their words are equal. -/
@[expose] def row : Row :=
  boundedLiteral 1 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row001

namespace RFT31.OriginalTernaryPremises.Row002

/-- Original classes.tsv data row 2, shore A. -/
@[expose] def shoreA : Fin 5 → Fin 3 := ![0, 1, 2, 2, 1]

/-- Original classes.tsv data row 2, shore B. -/
@[expose] def shoreB := @RFT31.OriginalTernaryPremises.Row002.shoreA

/-- Original ternary words in the source's time order. -/
@[expose] def row : Row :=
  boundedLiteral 4 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row002

namespace RFT31.OriginalTernaryPremises.Row003

/-- Original classes.tsv data row 3, shore A. -/
@[expose] def shoreA : Fin 8 → Fin 3 := ![0, 1, 1, 1, 0, 2, 2, 2]

/-- Original classes.tsv data row 3, shore B. -/
@[expose] def shoreB : Fin 8 → Fin 3 := ![0, 1, 2, 1, 0, 2, 1, 2]

/-- The unequal shores in the original physical order. -/
@[expose] def row : Row :=
  boundedLiteral 7 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row003

namespace RFT31.OriginalTernaryPremises.Row004

/-- Original classes.tsv data row 4, shore A. -/
@[expose] def shoreA : Fin 8 → Fin 3 := ![0, 1, 1, 2, 0, 2, 2, 1]

/-- Original classes.tsv data row 4, shore B. -/
@[expose] def shoreB := @RFT31.OriginalTernaryPremises.Row004.shoreA

/-- Both original shores are retained, in the source's time order. -/
@[expose] def row : Row :=
  boundedLiteral 7 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row004

namespace RFT31.OriginalTernaryPremises.Row005

/-- Original classes.tsv data row 5, shore A, in time order. -/
@[expose] def shoreA : Fin 11 → Fin 3 := ![0, 0, 0, 1, 2, 1, 2, 2, 1, 1, 2]

/-- Original classes.tsv data row 5, shore B, in time order. -/
@[expose] def shoreB : Fin 11 → Fin 3 := ![0, 0, 2, 1, 0, 1, 2, 2, 1, 2, 1]

/-- Ternary word pair 5 of the original list, with 11 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 10 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row005

namespace RFT31.OriginalTernaryPremises.Row006

/-- Original classes.tsv data row 6, shore A, in time order. -/
@[expose] def shoreA : Fin 11 → Fin 3 := ![0, 0, 1, 0, 2, 2, 1, 1, 2, 1, 2]

/-- Original classes.tsv data row 6, shore B, in time order. -/
@[expose] def shoreB : Fin 11 → Fin 3 := ![0, 0, 2, 0, 1, 1, 2, 2, 1, 2, 1]

/-- Ternary word pair 6 of the original list, with 11 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 10 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row006

namespace RFT31.OriginalTernaryPremises.Row007

/-- Original classes.tsv data row 7, shore A, in time order. -/
@[expose] def shoreA : Fin 14 → Fin 3 := ![0, 0, 1, 0, 0, 2, 2, 1, 1, 2, 1, 1, 2, 2]

/-- Original classes.tsv data row 7, shore B, in time order. -/
@[expose] def shoreB : Fin 14 → Fin 3 := ![0, 1, 0, 1, 2, 1, 1, 0, 2, 0, 2, 1, 2, 2]

/-- Ternary word pair 7 of the original list, with 14 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 13 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row007

namespace RFT31.OriginalTernaryPremises.Row008

/-- Original classes.tsv data row 8, shore A, in time order. -/
@[expose] def shoreA : Fin 14 → Fin 3 := ![0, 0, 1, 0, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1]

/-- Original classes.tsv data row 8, shore B, in time order. -/
@[expose] def shoreB : Fin 14 → Fin 3 := ![0, 0, 1, 2, 1, 1, 2, 1, 2, 0, 2, 0, 2, 1]

/-- Ternary word pair 8 of the original list, with 14 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 13 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row008

namespace RFT31.OriginalTernaryPremises.Row009

/-- Original classes.tsv data row 9, shore A, in time order. -/
@[expose] def shoreA : Fin 17 → Fin 3 := ![0, 0, 0, 0, 1, 2, 1, 2, 0, 2, 1, 1, 2, 2, 1, 1, 2]

/-- Original classes.tsv data row 9, shore B, in time order. -/
@[expose] def shoreB : Fin 17 → Fin 3 := ![0, 0, 1, 2, 2, 1, 2, 0, 2, 0, 2, 1, 0, 2, 1, 1, 1]

/-- Ternary word pair 9 of the original list, with 17 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 16 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row009

namespace RFT31.OriginalTernaryPremises.Row010

/-- Original classes.tsv data row 10, shore A, in time order. -/
@[expose] def shoreA : Fin 17 → Fin 3 := ![0, 0, 0, 1, 0, 1, 1, 2, 2, 1, 2, 0, 2, 2, 1, 1, 2]

/-- Original classes.tsv data row 10, shore B, in time order. -/
@[expose] def shoreB : Fin 17 → Fin 3 := ![0, 1, 0, 2, 1, 0, 2, 0, 1, 0, 2, 2, 2, 1, 1, 1, 2]

/-- Ternary word pair 10 of the original list, with 17 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 16 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row010

namespace RFT31.OriginalTernaryPremises.Row011

/-- Original classes.tsv data row 11, shore A, in time order. -/
@[expose] def shoreA : Fin 17 → Fin 3 := ![0, 0, 0, 1, 1, 0, 2, 2, 1, 2, 2, 1, 2, 2, 0, 1, 1]

/-- Original classes.tsv data row 11, shore B, in time order. -/
@[expose] def shoreB : Fin 17 → Fin 3 := ![0, 0, 1, 2, 1, 2, 2, 0, 1, 0, 1, 0, 2, 2, 1, 2, 1]

/-- Ternary word pair 11 of the original list, with 17 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 16 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row011

namespace RFT31.OriginalTernaryPremises.Row012

/-- Original classes.tsv data row 12, shore A, in time order. -/
@[expose] def shoreA : Fin 17 → Fin 3 := ![0, 0, 0, 1, 2, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 2, 1]

/-- Original classes.tsv data row 12, shore B, in time order. -/
@[expose] def shoreB : Fin 17 → Fin 3 := ![0, 0, 1, 2, 1, 1, 2, 0, 2, 0, 2, 0, 2, 1, 1, 2, 1]

/-- Ternary word pair 12 of the original list, with 17 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 16 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row012

namespace RFT31.OriginalTernaryPremises.Row013

/-- Original classes.tsv data row 13, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 0, 1, 0, 1, 2, 2, 1, 1, 2, 2, 2, 0, 2, 1, 1,
    2, 1
  ]

/-- Original classes.tsv data row 13, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 1, 2, 2, 1, 0, 1, 0, 2, 0, 1, 2, 2, 1, 2, 0, 2,
    1, 1
  ]

/-- Ternary word pair 13 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row013

namespace RFT31.OriginalTernaryPremises.Row014

/-- Original classes.tsv data row 14, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 2, 2, 0, 1, 2, 2, 1, 0, 2, 2, 1,
    2, 1
  ]

/-- Original classes.tsv data row 14, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 2, 0, 2, 0, 1, 2, 2, 0, 1, 0, 2, 1, 2, 1, 1, 2,
    1, 1
  ]

/-- Ternary word pair 14 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row014

namespace RFT31.OriginalTernaryPremises.Row015

/-- Original classes.tsv data row 15, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 0, 0, 1, 2, 1, 2, 1, 2, 2, 2, 0, 1, 1, 2,
    2, 1
  ]

/-- Original classes.tsv data row 15, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 1, 2, 1, 2, 0, 1, 1, 0, 2, 1, 0, 2, 0, 2, 2, 2,
    1, 1
  ]

/-- Ternary word pair 15 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row015

namespace RFT31.OriginalTernaryPremises.Row016

/-- Original classes.tsv data row 16, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 0, 0, 1, 2, 2, 1, 0, 2, 1, 2, 1, 2, 1, 1,
    2, 2
  ]

/-- Original classes.tsv data row 16, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 2, 2, 1, 1, 2, 0, 2, 0, 2, 0, 1, 2, 2, 1, 0, 1,
    1, 1
  ]

/-- Ternary word pair 16 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row016

namespace RFT31.OriginalTernaryPremises.Row017

/-- Original classes.tsv data row 17, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 0, 0, 2, 1, 1, 2, 0, 1, 2, 2, 1, 2, 1, 2,
    1, 2
  ]

/-- Original classes.tsv data row 17, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 0, 2, 1, 0, 2,
    1, 2
  ]

/-- Ternary word pair 17 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row017

namespace RFT31.OriginalTernaryPremises.Row018

/-- Original classes.tsv data row 18, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 0, 0, 2, 2, 1, 2, 1, 2, 0, 1, 1, 2, 1, 2,
    2, 1
  ]

/-- Original classes.tsv data row 18, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 1, 1, 1, 0, 2, 1, 2, 1, 1, 0, 2, 0, 2, 2, 0, 1,
    2, 2
  ]

/-- Ternary word pair 18 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row018

namespace RFT31.OriginalTernaryPremises.Row019

/-- Original classes.tsv data row 19, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 1, 0, 1, 2, 2, 2, 1, 1, 1, 2, 0, 1, 0, 2,
    2, 2
  ]

/-- Original classes.tsv data row 19, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 1, 2, 0, 1, 0, 2, 2, 1, 2, 2, 1, 0, 2, 1, 2, 1,
    0, 1
  ]

/-- Ternary word pair 19 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row019

namespace RFT31.OriginalTernaryPremises.Row020

/-- Original classes.tsv data row 20, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 2, 1, 1, 2, 2, 1,
    2, 2
  ]

/-- Original classes.tsv data row 20, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 1, 0, 1, 2, 0, 2, 2, 1, 0, 2, 1, 2, 1, 0, 2, 0, 1,
    1, 2
  ]

/-- Ternary word pair 20 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row020

namespace RFT31.OriginalTernaryPremises.Row021

/-- Original classes.tsv data row 21, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 1, 1, 0, 2, 0, 1, 2, 1, 0, 2, 2, 2, 1, 2,
    2, 1
  ]

/-- Original classes.tsv data row 21, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 1, 0, 2, 1, 2, 2, 2, 1, 1, 2, 0, 0, 1, 2, 1, 2,
    0, 1
  ]

/-- Ternary word pair 21 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row021

namespace RFT31.OriginalTernaryPremises.Row022

/-- Original classes.tsv data row 22, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 1, 1, 2, 0, 1, 0, 2, 1, 0, 2, 2, 2, 2, 2,
    1, 1
  ]

/-- Original classes.tsv data row 22, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 1, 0, 1, 2, 2, 1, 2, 0, 1, 1, 2, 1, 0, 2, 2, 0, 1,
    0, 2
  ]

/-- Ternary word pair 22 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row022

namespace RFT31.OriginalTernaryPremises.Row023

/-- Original classes.tsv data row 23, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 1, 2, 0, 0, 2, 2, 1, 1, 2, 1, 2, 1, 2, 0,
    1, 2
  ]

/-- Original classes.tsv data row 23, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 1, 0, 1, 1, 1, 0, 1, 0, 2, 2, 2, 1, 0, 2, 1, 0, 2,
    2, 2
  ]

/-- Ternary word pair 23 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row023

namespace RFT31.OriginalTernaryPremises.Row024

/-- Original classes.tsv data row 24, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 1, 2, 0, 2, 1, 1, 0, 2, 0, 1, 2, 2, 1, 2,
    2, 1
  ]

/-- Original classes.tsv data row 24, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 1, 0, 2, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 1, 0, 1,
    0, 2
  ]

/-- Ternary word pair 24 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row024

namespace RFT31.OriginalTernaryPremises.Row025

/-- Original classes.tsv data row 25, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 0, 1, 2, 1, 2, 1, 0, 0, 0, 1, 2, 2, 1, 2, 1, 2,
    2, 1
  ]

/-- Original classes.tsv data row 25, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 1, 0, 0, 1, 2, 0, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0,
    2, 1
  ]

/-- Ternary word pair 25 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row025

namespace RFT31.OriginalTernaryPremises.Row026

/-- Original classes.tsv data row 26, shore A, in time order. -/
@[expose] def shoreA : Fin 20 → Fin 3 := ![
    0, 0, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 2, 0, 2, 2, 1, 1,
    2, 2
  ]

/-- Original classes.tsv data row 26, shore B, in time order. -/
@[expose] def shoreB : Fin 20 → Fin 3 := ![
    0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 2, 2, 1, 2, 1, 1, 2, 2,
    2, 1
  ]

/-- Ternary word pair 26 of the original list, with 20 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 19 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row026

namespace RFT31.OriginalTernaryPremises.Row027

/-- Original classes.tsv data row 27, shore A, in time order. -/
@[expose] def shoreA : Fin 23 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 2, 0, 2, 1, 0, 2, 1, 1, 0, 1, 2, 2,
    2, 1, 2, 1, 2
  ]

/-- Original classes.tsv data row 27, shore B, in time order. -/
@[expose] def shoreB : Fin 23 → Fin 3 := ![
    0, 0, 1, 1, 2, 0, 0, 2, 2, 2, 1, 0, 2, 0, 2, 0, 1, 2,
    1, 1, 2, 1, 1
  ]

/-- Ternary word pair 27 of the original list, with 23 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 22 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row027

namespace RFT31.OriginalTernaryPremises.Row028

/-- Original classes.tsv data row 28, shore A, in time order. -/
@[expose] def shoreA : Fin 23 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 2, 0, 1, 0, 2, 2, 1, 0, 1, 2, 1, 1,
    2, 1, 2, 2, 1
  ]

/-- Original classes.tsv data row 28, shore B, in time order. -/
@[expose] def shoreB : Fin 23 → Fin 3 := ![
    0, 0, 1, 0, 0, 2, 0, 2, 1, 2, 1, 1, 1, 2, 2, 1, 2, 0,
    0, 1, 2, 2, 1
  ]

/-- Ternary word pair 28 of the original list, with 23 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 22 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row028

namespace RFT31.OriginalTernaryPremises.Row029

/-- Original classes.tsv data row 29, shore A, in time order. -/
@[expose] def shoreA : Fin 23 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 2, 0, 1, 2, 2, 1, 1, 0, 1, 2, 1, 0,
    2, 1, 2, 2, 1
  ]

/-- Original classes.tsv data row 29, shore B, in time order. -/
@[expose] def shoreB : Fin 23 → Fin 3 := ![
    0, 0, 1, 0, 1, 1, 1, 0, 2, 2, 1, 2, 0, 2, 0, 2, 2, 0,
    2, 1, 1, 1, 2
  ]

/-- Ternary word pair 29 of the original list, with 23 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 22 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row029

namespace RFT31.OriginalTernaryPremises.Row030

/-- Original classes.tsv data row 30, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 2, 2, 1, 0, 1, 1, 2, 0,
    2, 2, 0, 1, 2, 2, 2, 1
  ]

/-- Original classes.tsv data row 30, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 1, 2, 0, 2, 2, 1, 0, 2, 2, 0, 2, 1, 1, 1, 2,
    0, 2, 1, 2, 1, 0, 1, 1
  ]

/-- Ternary word pair 30 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row030

namespace RFT31.OriginalTernaryPremises.Row031

/-- Original classes.tsv data row 31, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 2, 0, 1, 2, 2, 2, 0, 1,
    2, 1, 0, 1, 2, 0, 2, 1
  ]

/-- Original classes.tsv data row 31, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 2, 2, 1,
    0, 2, 1, 2, 2, 1, 1, 1
  ]

/-- Ternary word pair 31 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row031

namespace RFT31.OriginalTernaryPremises.Row032

/-- Original classes.tsv data row 32, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 2, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 2,
    2, 1, 2, 0, 2, 1, 2, 1
  ]

/-- Original classes.tsv data row 32, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 1, 0, 0, 1, 2, 2, 2, 2, 1, 2, 1, 2, 0, 2, 1, 0,
    0, 1, 1, 0, 1, 2, 2, 1
  ]

/-- Ternary word pair 32 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row032

namespace RFT31.OriginalTernaryPremises.Row033

/-- Original classes.tsv data row 33, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 2, 1, 1, 2, 0, 2, 2, 1, 2, 2, 1, 0,
    1, 2, 1, 0, 0, 2, 1, 2
  ]

/-- Original classes.tsv data row 33, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 2, 1, 2, 0, 0, 1, 2, 1, 0, 1, 2, 2, 1, 2,
    2, 0, 2, 1, 1, 2, 1, 1
  ]

/-- Ternary word pair 33 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row033

namespace RFT31.OriginalTernaryPremises.Row034

/-- Original classes.tsv data row 34, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 1, 2, 2, 1, 0, 0, 2, 2, 0, 2, 1, 2, 1,
    2, 1, 1, 2, 0, 1, 2, 1
  ]

/-- Original classes.tsv data row 34, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 1, 0, 2, 1, 1, 2, 1, 2, 1, 2, 0, 2,
    2, 0, 0, 1, 2, 2, 1, 1
  ]

/-- Ternary word pair 34 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row034

namespace RFT31.OriginalTernaryPremises.Row035

/-- Original classes.tsv data row 35, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 0, 0, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1,
    0, 0, 1, 2, 2, 1, 1, 2
  ]

/-- Original classes.tsv data row 35, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 0, 0,
    2, 1, 0, 0, 2, 1, 2, 1
  ]

/-- Ternary word pair 35 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row035

namespace RFT31.OriginalTernaryPremises.Row036

export RFT31.OriginalTernaryPremises.Row035 (shoreA)

/-- Original classes.tsv data row 36, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 2, 1, 2, 1, 1, 2, 1, 2,
    0, 0, 2, 1, 1, 2, 2, 1
  ]

/-- Ternary word pair 36 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row036

namespace RFT31.OriginalTernaryPremises.Row037

/-- Original classes.tsv data row 37, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 0, 0, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2,
    0, 0, 2, 1, 1, 2, 2, 1
  ]

/-- Original classes.tsv data row 37, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 2, 1, 1, 2, 0, 0, 2, 1, 2, 1, 2, 1,
    2, 1, 1, 2, 0, 0, 2, 1
  ]

/-- Ternary word pair 37 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row037

namespace RFT31.OriginalTernaryPremises.Row038

export RFT31.OriginalTernaryPremises.Row037 (shoreA)

/-- Original classes.tsv data row 38, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 1, 2, 0, 0, 2, 1, 2, 1,
    2, 1, 1, 2, 2, 1, 2, 1
  ]

/-- Ternary word pair 38 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row038

namespace RFT31.OriginalTernaryPremises.Row039

/-- Original classes.tsv data row 39, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 0, 0, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1,
    0, 0, 2, 1, 2, 1, 2, 1
  ]

/-- Original classes.tsv data row 39, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 1, 2, 1, 2, 2, 1, 1, 2, 2, 1, 0, 0,
    1, 2, 0, 0, 1, 2, 2, 1
  ]

/-- Ternary word pair 39 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row039

namespace RFT31.OriginalTernaryPremises.Row040

/-- Original classes.tsv data row 40, shore A, in time order. -/
@[expose] def shoreA : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 0, 1, 1, 1, 2, 0, 1, 0, 2, 1, 2, 2,
    0, 1, 2, 1, 2, 2, 2, 1
  ]

/-- Original classes.tsv data row 40, shore B, in time order. -/
@[expose] def shoreB : Fin 26 → Fin 3 := ![
    0, 0, 0, 0, 1, 2, 2, 2, 1, 2, 1, 0, 2, 2, 1, 2, 0, 1,
    0, 2, 1, 1, 1, 0, 2, 1
  ]

/-- Ternary word pair 40 of the original list, with 26 positions per word. -/
@[expose] def row : Row :=
  boundedLiteral 25 (fun
    | false => shoreA
    | true => shoreB)

end RFT31.OriginalTernaryPremises.Row040
