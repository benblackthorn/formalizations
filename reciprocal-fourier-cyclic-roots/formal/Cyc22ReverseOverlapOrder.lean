module

public import Cyc22ReverseParityOrder
public import Cyc22TwelveEightMinority

/-! Retain the actual parity orders and the shared key of the five-row and four-row bands. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- A physical shore read in an explicitly ordered pair of different parities. -/
abbrev Bands (U : Shore) (R S : Keys) : Prop :=
  ∃ i j : Fin 2, i ≠ j ∧ R = keys U i ∧ S = keys U j

/-- Both original key lists, before either translation, with their actual shared address. -/
structure Original (U V : Shore) (R S C D : Keys) (y : F) : Prop where
  rows : Bands U R S
  cols : Bands V C D
  five : R.card = 5
  four : S.card = 4
  seven : C.card = 7
  three : D.card = 3
  shared : R ∩ S = {y}

theorem order_bands (U : Shore) {a b : ℕ} (hm : majority U = a)
    (hs : U.card = a + b) :
    ∃ R S : Keys, Bands U R S ∧ R.card = a ∧ S.card = b ∧ (R ∩ S).card = doubles U := by
  have sum := key_total U
  have maj := key_majority U
  have h : ((keys U 0).card = a ∧ (keys U 1).card = b) ∨
      ((keys U 1).card = a ∧ (keys U 0).card = b) := by omega
  rcases h with ⟨e, f⟩ | ⟨e, f⟩
  · exact ⟨keys U 0, keys U 1, ⟨0, 1, by decide, rfl, rfl⟩, e, f, key_inter U⟩
  · exact ⟨keys U 1, keys U 0, ⟨1, 0, by decide, rfl, rfl⟩,
      e, f, by rw [Finset.inter_comm, key_inter U]⟩

theorem ordered_signals {q : C22ProjectiveRoot} {U V : Shore} {R S C D : Keys}
    (hr : Bands U R S) (hc : Bands V C D) (p : 0 < loss q (sites (U, V))) :
    ∃ A B : Signal, ChannelsAt q R S C D A B := by
  obtain ⟨i, j, ij, rfl, rfl⟩ := hr
  obtain ⟨u, v, uv, rfl, rfl⟩ := hc
  exact (Mirror.physical_order (q := q) (U := U) (V := V) ij uv).mp p

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
