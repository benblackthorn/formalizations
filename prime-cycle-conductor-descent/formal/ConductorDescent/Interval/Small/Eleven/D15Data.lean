module

public import ConductorDescent.Interval.Small.Eleven.Join

/-!
# Integral test data for the alphabet of order 15
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites.D15

open scoped Fin.CommRing

/-- Row x of the integral test grid, packed as 15 bytes with bias 128. -/
@[expose]
def cBits (x : ℕ) : ℕ :=
  if x = 0 then 0x9e8f8f80716262626271808f8f9e9e else
  if x = 1 then 0x9e9e9e8f8071716262627171808f9e else
  if x = 2 then 0x94999e9e8f857b716262676c71808f else
  if x = 3 then 0x8f8f9e9e9e8f8f8071626262627180 else
  if x = 4 then 0x71808f9e9e9e9e8f80717162626271 else
  if x = 5 then 0x64707f91939da09d8e877f70646166 else
  if x = 6 then 0x6164707f878e9da09d93917f706466 else
  if x = 7 then 0x6262627171808f9e9e9e9e8f807171 else
  if x = 8 then 0x716262626271808f8f9e9e9e8f8f80 else
  if x = 9 then 0x80716c676262717b858f9e9e99948f else
  0x8f8071716262627171808f9e9e9e9e

/-- Integer coefficient at site x and exponent i for the alphabet of order 15. -/
@[expose]
def c (x i : ℕ) : ℤ :=
  Int.ofNat ((cBits x >>> (8*i)) &&& 255) - 128

/-- Correlations at time shift x, packed as 15 fields of 20 bits with bias 2¹⁹. -/
@[expose]
def rBits (x : ℕ) : ℕ :=
  if x = 0 then 0x919f48cdc885eb07e3b376109702596d3886d38870259761097e3b385eb08cdc8919f493dee else
  if x = 1 then 0x931be9275f8f0e18900680cf378eae725096e1896c5696eb9d73f947b39882d968aa9190770 else
  if x = 2 then 0x8e808923cc9356090cf28b34c83a027bfd77484f6f06b6c8de6ddf671c5d78251802a3883d6 else
  if x = 3 then 0x8529e8c4e09165293bd291cc48d67486b3a7ee2176ae170ac96d6ee6cfe66fb8d7594d7d873 else
  if x = 4 then 0x7a73b821fc8a2e49018592e5892ad48f95189a1a816da79aed72df16e4b36c3026e7a1736bb else
  if x = 5 then 0x71393776037f817877888df3e92048938e4912388bc16846507cc25751196f5b16cc626da72 else
  if x = 6 then 0x6cc626f5b1751197cc25846508bc1691238938e4920488df3e877887f81777603713936da72 else
  if x = 7 then 0x6e7a16c3026e4b372df179aed816da89a1a8f95192ad492e58901858a2e4821fc7a73b736bb else
  if x = 8 then 0x7594d6fb8d6cfe66d6ee70ac976ae17ee2186b3a8d67491cc493bd2916528c4e08529e7d873 else
  if x = 9 then 0x802a37825171c5d6ddf66c8de6f06b7484f7bfd783a028b34c90cf293560923cc8e808883d6 else
  0x8aa9182d967b39873f946eb9d6c5696e1897250978eae80cf3890068f0e19275f931be90770

/-- Grid correlation at time shift x and exponent shift i modulo 15. -/
@[expose]
def r (x i : ℕ) : ℤ :=
  Int.ofNat ((rBits x >>> (20*i)) &&& 1048575) - 524288

/-- Ordered entry pairs with line values summing to z, using 15 for a missing exponent. -/
@[expose]
def pairs (z : ℤ) : List (ℕ × ℕ) :=
  if z < 11985 then
    if z < -47940 then
      if z < -84165 then
        if z < -129870 then
          if z < -141855 then
            if z = -153840 then [(7, 7), (7, 8), (8, 7), (8, 8)] else []
          else
            if z = -141855 then [(6, 7), (6, 8), (7, 6), (7, 9),
               (8, 6), (8, 9), (9, 7), (9, 8)] else []
        else
          if z < -117615 then
            if z = -129870 then [(6, 6), (6, 9), (9, 6), (9, 9)] else []
          else
            if z < -105630 then
              if z = -117615 then [(5, 7), (5, 8), (7, 5), (7, 10),
                 (8, 5), (8, 10), (10, 7), (10, 8)] else []
            else
              if z = -105630 then [(5, 6), (5, 9), (6, 5), (6, 10),
                 (9, 5), (9, 10), (10, 6), (10, 9)] else []
      else
        if z < -72180 then
          if z < -81390 then
            if z = -84165 then [(4, 7), (4, 8), (7, 4), (7, 11),
               (8, 4), (8, 11), (11, 7), (11, 8)] else []
          else
            if z < -76920 then
              if z = -81390 then [(5, 5), (5, 10), (10, 5), (10, 10)] else []
            else
              if z = -76920 then [(7, 15), (8, 15), (15, 7), (15, 8)] else []
        else
          if z < -64935 then
            if z = -72180 then [(4, 6), (4, 9), (6, 4), (6, 11),
               (9, 4), (9, 11), (11, 6), (11, 9)] else []
          else
            if z < -52680 then
              if z = -64935 then [(6, 15), (9, 15), (15, 6), (15, 9)] else []
            else
              if z = -52680 then [(3, 7), (3, 8), (7, 3), (7, 12),
                 (8, 3), (8, 12), (12, 7), (12, 8)] else []
    else
      if z < -12255 then
        if z < -24240 then
          if z < -40695 then
            if z = -47940 then [(4, 5), (4, 10), (5, 4), (5, 11),
               (10, 4), (10, 11), (11, 5), (11, 10)] else []
          else
            if z = -40695 then [(3, 6), (3, 9), (5, 15), (6, 3),
               (6, 12), (9, 3), (9, 12), (10, 15),
               (12, 6), (12, 9), (15, 5), (15, 10)] else []
        else
          if z < -16455 then
            if z = -24240 then [(2, 7), (2, 8), (7, 2), (7, 13),
               (8, 2), (8, 13), (13, 7), (13, 8)] else []
          else
            if z < -14490 then
              if z = -16455 then [(3, 5), (3, 10), (5, 3), (5, 12),
                 (10, 3), (10, 12), (12, 5), (12, 10)] else []
            else
              if z = -14490 then [(4, 4), (4, 11), (11, 4), (11, 11)] else []
      else
        if z < 0 then
          if z < -7245 then
            if z = -12255 then [(2, 6), (2, 9), (6, 2), (6, 13),
               (9, 2), (9, 13), (13, 6), (13, 9)] else []
          else
            if z < -4740 then
              if z = -7245 then [(4, 15), (11, 15), (15, 4), (15, 11)] else []
            else
              if z = -4740 then [(1, 7), (1, 8), (7, 1), (7, 14),
                 (8, 1), (8, 14), (14, 7), (14, 8)] else []
        else
          if z < 4470 then
            if z = 0 then [(15, 15)] else []
          else
            if z < 7245 then
              if z = 4470 then [(0, 7), (0, 8), (7, 0), (8, 0)] else []
            else
              if z = 7245 then [(1, 6), (1, 9), (6, 1), (6, 14),
                 (9, 1), (9, 14), (14, 6), (14, 9)] else []
  else
    if z < 74145 then
      if z < 40695 then
        if z < 16995 then
          if z < 16455 then
            if z = 11985 then [(2, 5), (2, 10), (5, 2), (5, 13),
               (10, 2), (10, 13), (13, 5), (13, 10)] else []
          else
            if z = 16455 then [(0, 6), (0, 9), (6, 0), (9, 0)] else []
        else
          if z < 24240 then
            if z = 16995 then [(3, 4), (3, 11), (4, 3), (4, 12),
               (11, 3), (11, 12), (12, 4), (12, 11)] else []
          else
            if z < 31485 then
              if z = 24240 then [(3, 15), (12, 15), (15, 3), (15, 12)] else []
            else
              if z = 31485 then [(1, 5), (1, 10), (5, 1), (5, 14),
                 (10, 1), (10, 14), (14, 5), (14, 10)] else []
      else
        if z < 52680 then
          if z < 45435 then
            if z = 40695 then [(0, 5), (0, 10), (5, 0), (10, 0)] else []
          else
            if z < 48480 then
              if z = 45435 then [(2, 4), (2, 11), (4, 2), (4, 13),
                 (11, 2), (11, 13), (13, 4), (13, 11)] else []
            else
              if z = 48480 then [(3, 3), (3, 12), (12, 3), (12, 12)] else []
        else
          if z < 64935 then
            if z = 52680 then [(2, 15), (13, 15), (15, 2), (15, 13)] else []
          else
            if z < 72180 then
              if z = 64935 then [(1, 4), (1, 11), (4, 1), (4, 14),
                 (11, 1), (11, 14), (14, 4), (14, 11)] else []
            else
              if z = 72180 then [(1, 15), (14, 15), (15, 1), (15, 14)] else []
    else
      if z < 105630 then
        if z < 81390 then
          if z < 76920 then
            if z = 74145 then [(0, 4), (0, 11), (4, 0), (11, 0)] else []
          else
            if z = 76920 then [(2, 3), (2, 12), (3, 2), (3, 13),
               (12, 2), (12, 13), (13, 3), (13, 12)] else []
        else
          if z < 96420 then
            if z = 81390 then [(0, 15), (15, 0)] else []
          else
            if z < 105360 then
              if z = 96420 then [(1, 3), (1, 12), (3, 1), (3, 14),
                 (12, 1), (12, 14), (14, 3), (14, 12)] else []
            else
              if z = 105360 then [(2, 2), (2, 13), (13, 2), (13, 13)] else []
      else
        if z < 144360 then
          if z < 124860 then
            if z = 105630 then [(0, 3), (0, 12), (3, 0), (12, 0)] else []
          else
            if z < 134070 then
              if z = 124860 then [(1, 2), (1, 13), (2, 1), (2, 14),
                 (13, 1), (13, 14), (14, 2), (14, 13)] else []
            else
              if z = 134070 then [(0, 2), (0, 13), (2, 0), (13, 0)] else []
        else
          if z < 153570 then
            if z = 144360 then [(1, 1), (1, 14), (14, 1), (14, 14)] else []
          else
            if z < 162780 then
              if z = 153570 then [(0, 1), (0, 14), (1, 0), (14, 0)] else []
            else
              if z = 162780 then [(0, 0)] else []

/-- Time and exponent multipliers for the positivity test at alphabet order 15. -/
@[expose]
def trials : Trials 15 :=
  [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1),
     (9, 1), (10, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2),
     (7, 2), (8, 2), (9, 2), (10, 2)]

end ConductorDescent.Interval.Small.ElevenSites.D15
