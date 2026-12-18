module

public import ConductorDescent.Interval.Small.Eleven.Join

/-!
# Integral test data for the alphabet of order 21
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites.D21

open scoped Fin.CommRing

/-- Row x of the integral test grid, packed as 21 bytes with bias 128. -/
@[expose]
def cBits (x : ℕ) : ℕ :=
  if x = 0 then 0xa2a997947f7b6a6358555558636a7b7f9497a9a2ac else
  if x = 1 then 0xa4aba8ab9693817a695757545757626c817e9696a8 else
  if x = 2 then 0x98a7aaada7aa9892806e685659535659686b837d95 else
  if x = 3 then 0x7d9598a7aaada7aa9892806e685659535659686b83 else
  if x = 4 then 0x6b837d9598a7aaada7aa9892806e68565953565968 else
  if x = 5 then 0x57696c8185969da8ababa89d9685816c69575e545e else
  if x = 6 then 0x545e57696c8185969da8ababa89d9685816c69575e else
  if x = 7 then 0x5956535956686e809298aaa7adaaa798957d836b68 else
  if x = 8 then 0x6b685956535956686e809298aaa7adaaa798957d83 else
  if x = 9 then 0x7d836b685956535956686e809298aaa7adaaa79895 else
  0x96967e816c625757545757697a819396aba8aba4a8

/-- Integer coefficient at site x and exponent i for the alphabet of order 21. -/
@[expose]
def c (x i : ℕ) : ℤ :=
  Int.ofNat ((cBits x >>> (8*i)) &&& 255) - 128

/-- Correlations at time shift x, packed as 21 fields of 20 bits with bias 2¹⁹. -/
@[expose]
def rBits (x : ℕ) : ℕ :=
  if x = 0 then (0xb2b89ad03ca0ece93edb83903743e764976590904f6c14b2574b257 <<< 200) +
    0x4f6c15909064976743e78390393edba0ecead03cb2b89b6d14 else
  if x = 1 then (0xb31efb68fab24a5abfaa9fe12926bd823d972c4763a8857ed84f181 <<< 200) +
    0x4ab734b8bd4fe235a1ca65c7e75c8384ed59567ba2086ade04 else
  if x = 2 then (0xa3229ae9aab3840b64cbb1debaae709ed4190ec980fc07149262bc4 <<< 200) +
    0x56d0b4eb994a4b94bf0e506965b32e66f717750a865f796e06 else
  if x = 3 then (0x87e7e98513a440baf4fcb3e13b5e8fb1770a9c259dcaf8f7147fa96 <<< 200) +
    0x6fd1c61af355ac04e55d49e3e4c4e15106e5c4d16867e78dd0 else
  if x = 4 then (0x69dca7a6188974499a13a556fafdaeb4425b57d5b1134a8a199ccc5 <<< 200) +
    0x8df9e7e63e6e52860a61548b44dea3499284caf351c145d6b3 else
  if x = 5 then (0x527e45e8416b5407bc3e8afb69acf1a66fdb060cb4a61b5145b0bca <<< 200) +
    0xa78379be2b8c7d47d2106cd5e5f97b537f84d813494e44d12f else
  if x = 6 then (0x494e44d813537f85f97b6cd5e7d2108c7d49be2ba7837b0bcab5145 <<< 200) +
    0xb4a61b060ca66fd9acf18afb67bc3e6b5405e841527e44d12f else
  if x = 7 then (0x51c144caf3499284dea3548b460a616e5287e63e8df9e9ccc5a8a19 <<< 200) +
    0xb1134b57d5b4425afdaea556f99a13897447a61869dca5d6b3 else
  if x = 8 then (0x6867e5c4d15106e4c4e149e3e4e55d55ac061af36fd1c7fa968f714 <<< 200) +
    0x9dcafa9c25b1770b5e8fb3e13af4fca440b9851387e7e78dd0 else
  if x = 9 then (0x865f77750a66f715b32e506964bf0e4a4b94eb9956d0b62bc471492 <<< 200) +
    0x80fc090ec99ed41aae70b1debb64cbb3840ae9aaa322996e06 else
  (0xa20869567b84ed575c8365c7e5a1ca4fe234b8bd4ab734f18157ed8 <<< 200) +
    0x63a8872c47823d9926bd9fe12abfaab24a5b68fab31efade04

/-- Grid correlation at time shift x and exponent shift i modulo 21. -/
@[expose]
def r (x i : ℕ) : ℤ :=
  Int.ofNat ((rBits x >>> (20*i)) &&& 1048575) - 524288

/-- Ordered entry pairs with line values summing to z, using 21 for a missing exponent. -/
@[expose]
def pairs (z : ℤ) : List (ℕ × ℕ) :=
  if z < 22596 then
    if z < -145005 then
      if z < -264642 then
        if z < -358575 then
          if z < -397950 then
            if z < -415464 then
              if z = -432978 then [(10, 10), (10, 11), (11, 10), (11, 11)] else []
            else
              if z = -415464 then [(9, 10), (9, 11), (10, 9), (10, 12),
                 (11, 9), (11, 12), (12, 10), (12, 11)] else []
          else
            if z < -376089 then
              if z = -397950 then [(9, 9), (9, 12), (12, 9), (12, 12)] else []
            else
              if z = -376089 then [(8, 10), (8, 11), (10, 8), (10, 13),
                 (11, 8), (11, 13), (13, 10), (13, 11)] else []
        else
          if z < -319200 then
            if z < -328755 then
              if z = -358575 then [(8, 9), (8, 12), (9, 8), (9, 13),
                 (12, 8), (12, 13), (13, 9), (13, 12)] else []
            else
              if z = -328755 then [(7, 10), (7, 11), (10, 7), (10, 14),
                 (11, 7), (11, 14), (14, 10), (14, 11)] else []
          else
            if z < -311241 then
              if z = -319200 then [(8, 8), (8, 13), (13, 8), (13, 13)] else []
            else
              if z < -271866 then
                if z = -311241 then [(7, 9), (7, 12), (9, 7), (9, 14),
                   (12, 7), (12, 14), (14, 9), (14, 12)] else []
              else
                if z = -271866 then [(7, 8), (7, 13), (8, 7), (8, 14),
                   (13, 7), (13, 14), (14, 8), (14, 13)] else []
      else
        if z < -201894 then
          if z < -224532 then
            if z < -247128 then
              if z = -264642 then [(6, 10), (6, 11), (10, 6), (10, 15),
                 (11, 6), (11, 15), (15, 10), (15, 11)] else []
            else
              if z = -247128 then [(6, 9), (6, 12), (9, 6), (9, 15),
                 (12, 6), (12, 15), (15, 9), (15, 12)] else []
          else
            if z < -216489 then
              if z = -224532 then [(7, 7), (7, 14), (14, 7), (14, 14)] else []
            else
              if z < -207753 then
                if z = -216489 then [(10, 21), (11, 21), (21, 10), (21, 11)] else []
              else
                if z = -207753 then [(6, 8), (6, 13), (8, 6), (8, 15),
                   (13, 6), (13, 15), (15, 8), (15, 13)] else []
        else
          if z < -184380 then
            if z < -198975 then
              if z = -201894 then [(5, 10), (5, 11), (10, 5), (10, 16),
                 (11, 5), (11, 16), (16, 10), (16, 11)] else []
            else
              if z = -198975 then [(9, 21), (12, 21), (21, 9), (21, 12)] else []
          else
            if z < -160419 then
              if z = -184380 then [(5, 9), (5, 12), (9, 5), (9, 16),
                 (12, 5), (12, 16), (16, 9), (16, 12)] else []
            else
              if z < -159600 then
                if z = -160419 then [(6, 7), (6, 14), (7, 6), (7, 15),
                   (14, 6), (14, 15), (15, 7), (15, 14)] else []
              else
                if z = -159600 then [(8, 21), (13, 21), (21, 8), (21, 13)] else []
    else
      if z < -33558 then
        if z < -96306 then
          if z < -117348 then
            if z < -134862 then
              if z = -145005 then [(5, 8), (5, 13), (8, 5), (8, 16),
                 (13, 5), (13, 16), (16, 8), (16, 13)] else []
            else
              if z = -134862 then [(4, 10), (4, 11), (10, 4), (10, 17),
                 (11, 4), (11, 17), (17, 10), (17, 11)] else []
          else
            if z < -112266 then
              if z = -117348 then [(4, 9), (4, 12), (9, 4), (9, 17),
                 (12, 4), (12, 17), (17, 9), (17, 12)] else []
            else
              if z < -97671 then
                if z = -112266 then [(7, 21), (14, 21), (21, 7), (21, 14)] else []
              else
                if z = -97671 then [(5, 7), (5, 14), (7, 5), (7, 16),
                   (14, 5), (14, 16), (16, 7), (16, 14)] else []
        else
          if z < -77973 then
            if z < -81627 then
              if z = -96306 then [(6, 6), (6, 15), (15, 6), (15, 15)] else []
            else
              if z = -81627 then [(3, 10), (3, 11), (10, 3), (10, 18),
                 (11, 3), (11, 18), (18, 10), (18, 11)] else []
          else
            if z < -64113 then
              if z = -77973 then [(4, 8), (4, 13), (8, 4), (8, 17),
                 (13, 4), (13, 17), (17, 8), (17, 13)] else []
            else
              if z < -48153 then
                if z = -64113 then [(3, 9), (3, 12), (9, 3), (9, 18),
                   (12, 3), (12, 18), (18, 9), (18, 12)] else []
              else
                if z = -48153 then [(6, 21), (15, 21), (21, 6), (21, 15)] else []
      else
        if z < -8736 then
          if z < -30639 then
            if z < -32109 then
              if z = -33558 then [(5, 6), (5, 15), (6, 5), (6, 16),
                 (15, 5), (15, 16), (16, 6), (16, 15)] else []
            else
              if z = -32109 then [(2, 10), (2, 11), (10, 2), (10, 19),
                 (11, 2), (11, 19), (19, 10), (19, 11)] else []
          else
            if z < -24738 then
              if z = -30639 then [(4, 7), (4, 14), (7, 4), (7, 17),
                 (14, 4), (14, 17), (17, 7), (17, 14)] else []
            else
              if z < -14595 then
                if z = -24738 then [(3, 8), (3, 13), (8, 3), (8, 18),
                   (13, 3), (13, 18), (18, 8), (18, 13)] else []
              else
                if z = -14595 then [(2, 9), (2, 12), (9, 2), (9, 19),
                   (12, 2), (12, 19), (19, 9), (19, 12)] else []
        else
          if z < 8043 then
            if z < 0 then
              if z = -8736 then [(1, 10), (1, 11), (10, 1), (10, 20),
                 (11, 1), (11, 20), (20, 10), (20, 11)] else []
            else
              if z = 0 then [(21, 21)] else []
          else
            if z < 8778 then
              if z = 8043 then [(0, 10), (0, 11), (10, 0), (11, 0)] else []
            else
              if z < 14595 then
                if z = 8778 then [(1, 9), (1, 12), (9, 1), (9, 20),
                   (12, 1), (12, 20), (20, 9), (20, 12)] else []
              else
                if z = 14595 then [(5, 21), (16, 21), (21, 5), (21, 16)] else []
  else
    if z < 184380 then
      if z < 86709 then
        if z < 33474 then
          if z < 25557 then
            if z < 24780 then
              if z = 22596 then [(3, 7), (3, 14), (7, 3), (7, 18),
                 (14, 3), (14, 18), (18, 7), (18, 14)] else []
            else
              if z = 24780 then [(2, 8), (2, 13), (8, 2), (8, 19),
                 (13, 2), (13, 19), (19, 8), (19, 13)] else []
          else
            if z < 29190 then
              if z = 25557 then [(0, 9), (0, 12), (9, 0), (12, 0)] else []
            else
              if z = 29190 then [(5, 5), (5, 16), (16, 5), (16, 16)] else []
        else
          if z < 64932 then
            if z < 48153 then
              if z = 33474 then [(4, 6), (4, 15), (6, 4), (6, 17),
                 (15, 4), (15, 17), (17, 6), (17, 15)] else []
            else
              if z = 48153 then [(1, 8), (1, 13), (8, 1), (8, 20),
                 (13, 1), (13, 20), (20, 8), (20, 13)] else []
          else
            if z < 72114 then
              if z = 64932 then [(0, 8), (0, 13), (8, 0), (13, 0)] else []
            else
              if z < 81627 then
                if z = 72114 then [(2, 7), (2, 14), (7, 2), (7, 19),
                   (14, 2), (14, 19), (19, 7), (19, 14)] else []
              else
                if z = 81627 then [(4, 21), (17, 21), (21, 4), (21, 17)] else []
      else
        if z < 136227 then
          if z < 96222 then
            if z < 95487 then
              if z = 86709 then [(3, 6), (3, 15), (6, 3), (6, 18),
                 (15, 3), (15, 18), (18, 6), (18, 15)] else []
            else
              if z = 95487 then [(1, 7), (1, 14), (7, 1), (7, 20),
                 (14, 1), (14, 20), (20, 7), (20, 14)] else []
          else
            if z < 112266 then
              if z = 96222 then [(4, 5), (4, 16), (5, 4), (5, 17),
                 (16, 4), (16, 17), (17, 5), (17, 16)] else []
            else
              if z < 134862 then
                if z = 112266 then [(0, 7), (0, 14), (7, 0), (14, 0)] else []
              else
                if z = 134862 then [(3, 21), (18, 21), (21, 3), (21, 18)] else []
        else
          if z < 159600 then
            if z < 149457 then
              if z = 136227 then [(2, 6), (2, 15), (6, 2), (6, 19),
                 (15, 2), (15, 19), (19, 6), (19, 15)] else []
            else
              if z = 149457 then [(3, 5), (3, 16), (5, 3), (5, 18),
                 (16, 3), (16, 18), (18, 5), (18, 16)] else []
          else
            if z < 163254 then
              if z = 159600 then [(1, 6), (1, 15), (6, 1), (6, 20),
                 (15, 1), (15, 20), (20, 6), (20, 15)] else []
            else
              if z < 176379 then
                if z = 163254 then [(4, 4), (4, 17), (17, 4), (17, 17)] else []
              else
                if z = 176379 then [(0, 6), (0, 15), (6, 0), (15, 0)] else []
    else
      if z < 306159 then
        if z < 224532 then
          if z < 207753 then
            if z < 198975 then
              if z = 184380 then [(2, 21), (19, 21), (21, 2), (21, 19)] else []
            else
              if z = 198975 then [(2, 5), (2, 16), (5, 2), (5, 19),
                 (16, 2), (16, 19), (19, 5), (19, 16)] else []
          else
            if z < 216489 then
              if z = 207753 then [(1, 21), (20, 21), (21, 1), (21, 20)] else []
            else
              if z < 222348 then
                if z = 216489 then [(3, 4), (3, 17), (4, 3), (4, 18),
                   (17, 3), (17, 18), (18, 4), (18, 17)] else []
              else
                if z = 222348 then [(1, 5), (1, 16), (5, 1), (5, 20),
                   (16, 1), (16, 20), (20, 5), (20, 16)] else []
        else
          if z < 266007 then
            if z < 239127 then
              if z = 224532 then [(0, 21), (21, 0)] else []
            else
              if z = 239127 then [(0, 5), (0, 16), (5, 0), (16, 0)] else []
          else
            if z < 269724 then
              if z = 266007 then [(2, 4), (2, 17), (4, 2), (4, 19),
                 (17, 2), (17, 19), (19, 4), (19, 17)] else []
            else
              if z < 289380 then
                if z = 269724 then [(3, 3), (3, 18), (18, 3), (18, 18)] else []
              else
                if z = 289380 then [(1, 4), (1, 17), (4, 1), (4, 20),
                   (17, 1), (17, 20), (20, 4), (20, 17)] else []
      else
        if z < 392133 then
          if z < 342615 then
            if z < 319242 then
              if z = 306159 then [(0, 4), (0, 17), (4, 0), (17, 0)] else []
            else
              if z = 319242 then [(2, 3), (2, 18), (3, 2), (3, 19),
                 (18, 2), (18, 19), (19, 3), (19, 18)] else []
          else
            if z < 359394 then
              if z = 342615 then [(1, 3), (1, 18), (3, 1), (3, 20),
                 (18, 1), (18, 20), (20, 3), (20, 18)] else []
            else
              if z < 368760 then
                if z = 359394 then [(0, 3), (0, 18), (3, 0), (18, 0)] else []
              else
                if z = 368760 then [(2, 2), (2, 19), (19, 2), (19, 19)] else []
        else
          if z < 415506 then
            if z < 408912 then
              if z = 392133 then [(1, 2), (1, 19), (2, 1), (2, 20),
                 (19, 1), (19, 20), (20, 2), (20, 19)] else []
            else
              if z = 408912 then [(0, 2), (0, 19), (2, 0), (19, 0)] else []
          else
            if z < 432285 then
              if z = 415506 then [(1, 1), (1, 20), (20, 1), (20, 20)] else []
            else
              if z < 449064 then
                if z = 432285 then [(0, 1), (0, 20), (1, 0), (20, 0)] else []
              else
                if z = 449064 then [(0, 0)] else []

/-- Time and exponent multipliers for the positivity test at alphabet order 21. -/
@[expose]
def trials : Trials 21 :=
  [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1)]

end ConductorDescent.Interval.Small.ElevenSites.D21
