module

import Cyc22SixPowerOrient
public import Cyc22IntegralModulate
public import Cyc22IntegralDual
public import Cyc22CenteredBalanced

/-! Ordered eight-site lift from the physical centered bin at arbitrary parameter. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter AdjFold.EvenCenter.Upper Polynomial

/-- This is only a choice of the larger *row parity*, never an exchange of shores. -/
@[expose] def firstKeys (p : Masks) (U V : Keys) : Prop :=
  (U = keys p.1 0 ∧ V = keys p.1 1) ∨ (U = keys p.1 1 ∧ V = keys p.1 0)

/-- Allocation of six and three row keys with tracked column sites. -/
structure Layout (p : Masks) (U V : Keys) (Q : Quad) (d : F) : Prop where
  first : firstKeys p U V
  large : U.card = 6
  small : V.card = 3
  original : Tracks Q (keys p.2 0) (keys p.2 1) d

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
  renaming exchange_rows → reverse_parity

theorem oriented_channels (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    ∃ (U V : Keys) (A B : Signal), firstKeys p U V ∧ U.card = 6 ∧ V.card = 3 ∧
      ChannelsAt q U V (keys p.2 0) (keys p.2 1) A B := by
  obtain ⟨A, B, h⟩ := physical_channels (rank_defect q hp)
  rw [centered, Finset.mem_filter] at hp
  obtain ⟨hs, _, _, hm, _⟩ := (mem_oneSites q _).mp hp.1
  have hu := (mem_shape.mp hs).1
  have ht := key_total p.1
  have he := (key_majority p.1).trans hm
  by_cases hc : (keys p.1 0).card = 6
  · exact ⟨keys p.1 0, keys p.1 1, A, B, Or.inl ⟨rfl, rfl⟩, hc, by omega, h⟩
  · exact ⟨keys p.1 1, keys p.1 0, B, A, Or.inr ⟨rfl, rfl⟩,
      by omega, by omega, reverse_parity h⟩

theorem physical_table (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    ∃ (U V : Keys) (Q : Quad) (d : F),
      Layout p U V Q d ∧ ∀ (u : IntegralDual U) (v : IntegralDual V),
        (ordered u v Q).dependent q := by
  obtain ⟨U, V, A, B, ho, hu, hv, hw⟩ := oriented_channels q hp
  obtain ⟨hc, hd⟩ := balanced_only q hp
  rw [centered, Finset.mem_filter] at hp
  have hi := (key_inter p.2).trans (((mem_oneSites q p).mp hp.1).2.2.2.2)
  obtain ⟨Q, d, r⟩ := tracked hc hd hi
  exact ⟨U, V, Q, d, ⟨ho, hu, hv, r⟩, oriented_dependence hw r hu hv⟩

/-- Solvability of every substituted row system modulo the tenth power with a unit coefficient. -/
@[expose] def AllRows (T : Table (Fin 6) Side) : Prop :=
  ∀ t : F[X], X ∣ t → ∃ (b : F[X]) (v : Fin 6 → F[X]), b.coeff 0 ≠ 0 ∧
    ∀ s, X ^ 10 ∣ b * atInt t (T.high s) + ∑ i, atInt t (T.body s i) * v i

theorem physical_lift (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    ∃ (U V : Keys) (Q : Quad) (d : F) (u : IntegralDual U) (v : IntegralDual V),
      Layout p U V Q d ∧ AllRows (ordered u v Q) := by
  obtain ⟨U, V, Q, d, l, dep⟩ := physical_table q hp
  obtain ⟨u⟩ := integral_dual U
  obtain ⟨v⟩ := integral_dual V
  exact ⟨U, V, Q, d, u, v, l,
    fun _ ht => Table.lift_rows (ordered_pivot u v Q l.large l.small) (dep u v) ht⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
