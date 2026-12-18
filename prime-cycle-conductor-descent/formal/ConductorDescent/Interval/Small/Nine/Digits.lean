module

public import Mathlib.Data.Nat.Notation

/-!
# Nonnegative digits for the trace test

The common offset is 2³⁰. Only the vanishing sums on the three
prime cycles matter. These are checked as integer identities.
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

/-- Trace weight at an exponent modulo 105, shifted upwards by 2³⁰. -/
@[expose]
def digit (n : ℕ) : ℕ :=
  if n < 52 then
    if n < 26 then
      if n < 13 then
        if n < 6 then
          if n < 3 then
            if n < 1 then
              1522969784
            else if n < 2 then
              474101244
            else 655001822
          else if n < 4 then
            793798300
          else if n < 5 then
            788944099
          else 1079450183
        else if n < 9 then
          if n < 7 then
            888941960
          else if n < 8 then
            977154210
          else 518851218
        else if n < 11 then
          if n < 10 then
            1099610939
          else 586969260
        else if n < 12 then
          620308596
        else 837312973
      else if n < 19 then
        if n < 16 then
          if n < 14 then
            1154028643
          else if n < 15 then
            1269008528
          else 973263095
        else if n < 17 then
          1240898191
        else if n < 18 then
          929681017
        else 503528187
      else if n < 22 then
        if n < 20 then
          1090213606
        else if n < 21 then
          877879989
        else 1337635674
      else if n < 24 then
        if n < 23 then
          932391464
        else 943030757
      else if n < 25 then
        1248407020
      else 657042039
    else if n < 39 then
      if n < 32 then
        if n < 29 then
          if n < 27 then
            966256793
          else if n < 28 then
            1335670770
          else 981233440
        else if n < 30 then
          1044630493
        else if n < 31 then
          885422524
        else 1109828000
      else if n < 35 then
        if n < 33 then
          690851776
        else if n < 34 then
          1300218578
        else 1008429428
      else if n < 37 then
        if n < 36 then
          484761683
        else 935943285
      else if n < 38 then
        1416257756
      else 1251949297
    else if n < 45 then
      if n < 42 then
        if n < 40 then
          820757812
        else if n < 41 then
          1010787326
        else 1252872269
      else if n < 43 then
        690666249
      else if n < 44 then
        1426818489
      else 1191825107
    else if n < 48 then
      if n < 46 then
        1039349955
      else if n < 47 then
        1229575194
      else 890032618
    else if n < 50 then
      if n < 49 then
        1369941805
      else 1156020095
    else if n < 51 then
      850450013
    else 981800194
  else if n < 78 then
    if n < 65 then
      if n < 58 then
        if n < 55 then
          if n < 53 then
            1091523430
          else if n < 54 then
            1397604891
          else 1186792453
        else if n < 56 then
          1894909173
        else if n < 57 then
          842782428
        else 1145237555
      else if n < 61 then
        if n < 59 then
          1026285146
        else if n < 60 then
          567907897
        else 1515763137
      else if n < 63 then
        if n < 62 then
          1341571526
        else 1653624069
      else if n < 64 then
        1021240564
      else 1137885559
    else if n < 71 then
      if n < 68 then
        if n < 66 then
          1580324347
        else if n < 67 then
          1087132820
        else 1373055394
      else if n < 69 then
        1488750113
      else if n < 70 then
        1325718275
      else 1213494005
    else if n < 74 then
      if n < 72 then
        1811180943
      else if n < 73 then
        1149965894
      else 1175477875
    else if n < 76 then
      if n < 75 then
        1611523561
      else 1130987963
    else if n < 77 then
      1079411243
    else 1553405013
  else if n < 91 then
    if n < 84 then
      if n < 81 then
        if n < 79 then
          1275555765
        else if n < 80 then
          929789426
        else 1594906257
      else if n < 82 then
        1371341682
      else if n < 83 then
        1493879881
      else 697255024
    else if n < 87 then
      if n < 85 then
        796196849
      else if n < 86 then
        1397512364
      else 998527087
    else if n < 89 then
      if n < 88 then
        1200021025
      else 1320092394
    else if n < 90 then
      944219413
    else 448436310
  else if n < 98 then
    if n < 94 then
      if n < 92 then
        1040807370
      else if n < 93 then
        1143596453
      else 1251909569
    else if n < 96 then
      if n < 95 then
        1404910555
      else 1048420296
    else if n < 97 then
      913397153
    else 231930633
  else if n < 101 then
    if n < 99 then
      1218751468
    else if n < 100 then
      1038709420
    else 755478601
  else if n < 103 then
    if n < 102 then
      1024264652
    else 1157318302
  else if n < 104 then
    432256781
  else 887077769

/-- Shifted weight of the exponent difference, or just the offset for distinct cosets. -/
@[expose]
def amount (x y : ℕ) : ℕ :=
  if x / 105 = y / 105 then digit ((x % 105 + 105 - y % 105) % 105) else 1073741824

end ConductorDescent.Interval.Small.NineSites
