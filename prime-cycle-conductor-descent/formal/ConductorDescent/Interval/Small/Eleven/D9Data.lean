module

public import ConductorDescent.Interval.Small.Eleven.Join

/-!
# Integral test data for the alphabet of order 9
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites.D9

open scoped Fin.CommRing

/-- Row x of the integral test grid, packed as 9 bytes with bias 128. -/
@[expose]
def cBits (x : ℕ) : ℕ :=
  if x = 0 then 0x86807d7a7a7d808686 else
  if x = 1 then 0x8683807d7a7a7d8386 else
  if x = 2 then 0x868683807d7a7a7d83 else
  if x = 3 then 0x838586837f7a7a7c80 else
  if x = 4 then 0x80838686837d7a7a7d else
  if x = 5 then 0x7d80848686817d7a7b else
  if x = 6 then 0x7a7d81868684807d7b else
  if x = 7 then 0x7a7a7d83868683807d else
  if x = 8 then 0x7c7a7a7f8386858380 else
  if x = 9 then 0x7d7a7a7d8083868683 else
  0x837d7a7a7d80838686

/-- Integer coefficient at site x and exponent i for the alphabet of order 9. -/
@[expose]
def c (x i : ℕ) : ℤ :=
  Int.ofNat ((cBits x >>> (8*i)) &&& 255) - 128

/-- Correlations at time shift x, packed as 9 fields of 20 bits with bias 2¹⁹. -/
@[expose]
def rBits (x : ℕ) : ℕ :=
  if x = 0 then 0x805b2801327fc317f91c7f91c7fc3180132805b28079e else
  if x = 1 then 0x80762804fe8004e7fb897f8d47f9617fd158022e80651 else
  if x = 2 then 0x806b48071a8044a7ff7f7fad57f88c7f9cd7fe118032a else
  if x = 3 then 0x803f6806f6806d28039c7fe8f7fa217f86e7fa7b7ff0d else
  if x = 4 then 0x7ffe5804a48073e8068a802ac7fd937f9917f8b07fb2f else
  if x = 5 then 0x7fbe3800ba805588078680609801b07fc977f93d7f8f8 else
  if x = 6 then 0x7f93d7fc97801b0806098078680558800ba7fbe37f8f8 else
  if x = 7 then 0x7f8b07f9917fd93802ac8068a8073e804a47ffe57fb2f else
  if x = 8 then 0x7fa7b7f86e7fa217fe8f8039c806d2806f6803f67ff0d else
  if x = 9 then 0x7fe117f9cd7f88c7fad57ff7f8044a8071a806b48032a else
  0x8022e7fd157f9617f8d47fb898004e804fe8076280651

/-- Grid correlation at time shift x and exponent shift i modulo 9. -/
@[expose]
def r (x i : ℕ) : ℤ :=
  Int.ofNat ((rBits x >>> (20*i)) &&& 1048575) - 524288

/-- Ordered entry pairs with line values summing to z, using 9 for a missing exponent. -/
@[expose]
def pairs (z : ℤ) : List (ℕ × ℕ) :=
  if z < 306 then
    if z < -975 then
      if z < -1950 then
        if z < -2739 then
          if z = -3528 then [(4, 4), (4, 5), (5, 4), (5, 5)] else []
        else
          if z = -2739 then [(3, 4), (3, 5), (4, 3), (4, 6), (5, 3), (5, 6), (6, 4), (6, 5)] else []
      else
        if z < -1764 then
          if z = -1950 then [(3, 3), (3, 6), (6, 3), (6, 6)] else []
        else
          if z < -1458 then
            if z = -1764 then [(4, 9), (5, 9), (9, 4), (9, 5)] else []
          else
            if z = -1458 then [(2, 4), (2, 5), (4, 2), (4, 7),
               (5, 2), (5, 7), (7, 4), (7, 5)] else []
    else
      if z < -306 then
        if z < -669 then
          if z = -975 then [(3, 9), (6, 9), (9, 3), (9, 6)] else []
        else
          if z = -669 then [(2, 3), (2, 6), (3, 2), (3, 7), (6, 2), (6, 7), (7, 3), (7, 6)] else []
      else
        if z < 0 then
          if z = -306 then [(1, 4), (1, 5), (4, 1), (4, 8), (5, 1), (5, 8), (8, 4), (8, 5)] else []
        else
          if z < 186 then
            if z = 0 then [(9, 9)] else []
          else
            if z = 186 then [(0, 4), (0, 5), (4, 0), (5, 0)] else []
  else
    if z < 1764 then
      if z < 612 then
        if z < 483 then
          if z = 306 then [(2, 9), (7, 9), (9, 2), (9, 7)] else []
        else
          if z = 483 then [(1, 3), (1, 6), (3, 1), (3, 8), (6, 1), (6, 8), (8, 3), (8, 6)] else []
      else
        if z < 975 then
          if z = 612 then [(2, 2), (2, 7), (7, 2), (7, 7)] else []
        else
          if z < 1458 then
            if z = 975 then [(0, 3), (0, 6), (3, 0), (6, 0)] else []
          else
            if z = 1458 then [(1, 9), (8, 9), (9, 1), (9, 8)] else []
    else
      if z < 2916 then
        if z < 1950 then
          if z = 1764 then [(1, 2), (1, 7), (2, 1), (2, 8), (7, 1), (7, 8), (8, 2), (8, 7)] else []
        else
          if z < 2256 then
            if z = 1950 then [(0, 9), (9, 0)] else []
          else
            if z = 2256 then [(0, 2), (0, 7), (2, 0), (7, 0)] else []
      else
        if z < 3408 then
          if z = 2916 then [(1, 1), (1, 8), (8, 1), (8, 8)] else []
        else
          if z < 3900 then
            if z = 3408 then [(0, 1), (0, 8), (1, 0), (8, 0)] else []
          else
            if z = 3900 then [(0, 0)] else []

/-- Time and exponent multipliers for the positivity test at alphabet order 9. -/
@[expose]
def trials : Trials 9 :=
  [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1)]

end ConductorDescent.Interval.Small.ElevenSites.D9
