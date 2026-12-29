module

import Cyc22ReverseEndpoint
public import Cyc22ReverseOverlapChart
public import Cyc22ReverseSizes

/-! Read the actual reverse filter and keep its two parity orders through recentering. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem read_original (hp : (U, V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1))
    (hu : doubles U = 1) :
    ∃ (R S C D : Keys) (y : F), Original U V R S C D y ∧
      ∃ A B : Signal, ChannelsAt q R S C D A B := by
  obtain ⟨active, row, cases'⟩ := reverse_split hp
  have col : majority V = 7 := by
    rcases cases' with ⟨d, _⟩ | ⟨_, c⟩
    · omega
    · exact c
  obtain ⟨su, sv, _, rank⟩ := shape_and_rank active
  have positive : 0 < loss q (sites (U, V)) := by
    rw [loss_sites]
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)
    omega
  obtain ⟨R, S, r, f, s, i⟩ := order_bands U (b := 4) row su
  obtain ⟨C, D, c, a, b, _⟩ := order_bands V (b := 3) col sv
  obtain ⟨y, e⟩ := Finset.card_eq_one.mp (i.trans hu)
  exact ⟨R, S, C, D, y, ⟨r, c, f, s, a, b, e⟩, ordered_signals r c positive⟩

theorem enter (hp : (U, V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1))
    (hu : doubles U = 1) :
    ∃ (R S C D : Keys) (y : F) (A B : Signal), Original U V R S C D y ∧
      ChannelsAt q R S C D A B ∧
      Chart (moved y R) (moved y S) (moved (centre C) C) (moved (centre C) D) ∧
      ChannelsAt q (moved y R) (moved y S) (moved (centre C) C) (moved (centre C) D)
        (adjust q y (centre C) A) (adjust q y (centre C) B) := by
  obtain ⟨R, S, C, D, y, o, A, B, g⟩ := read_original hp hu
  exact ⟨R, S, C, D, y, A, B, o, g, o.chart, adjust_channels g y (centre C)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
