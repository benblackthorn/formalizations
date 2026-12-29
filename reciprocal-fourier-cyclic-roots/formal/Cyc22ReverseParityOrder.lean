module

import Cyc22SixPowerOrient
public import Cyc22PaleyDependence
public import Cyc22SquareNullity
public import Cyc22SquareKeys

/-! Order both physical parity pairs before changing any residue coordinates. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
  renaming exchange_rows → row_swap

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Existence of a nontrivial supported channel pair with the stated transform zeros. -/
abbrev FaultAt (q : C22ProjectiveRoot) (M N C D : Keys) : Prop :=
  ∃ A B : Signal, ChannelsAt q M N C D A B

theorem reverse_rows {q : C22ProjectiveRoot} {M N C D : Keys}
    (h : FaultAt q M N C D) : FaultAt q N M C D := by
  obtain ⟨A,B,h⟩ := h
  exact ⟨B,A,row_swap h⟩

theorem reverse_columns {q : C22ProjectiveRoot} {M N C D : Keys}
    (h : FaultAt q M N C D) : FaultAt q M N D C := by
  obtain ⟨A,B,h⟩ := h
  refine ⟨A,-B,h.left,?_,?_,?_,?_⟩
  · intro x hx
    exact h.right x (by simpa using hx)
  · rw [← sub_eq_add_neg]
    exact h.minus
  · rw [sub_neg_eq_add]
    exact h.plus
  · rintro ⟨ha,hb⟩
    exact h.nontrivial ⟨ha,neg_eq_zero.mp hb⟩

theorem parity_pair {s t : Fin 2} (h : s ≠ t) :
    (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by omega

theorem physical_order {q : C22ProjectiveRoot} {U V : Shore}
    {s t u v : Fin 2} (hr : s ≠ t) (hc : u ≠ v) :
    0 < loss q (sites (U,V)) ↔
    FaultAt q (keys U s) (keys U t) (keys V u) (keys V v) := by
  have a : 0 < loss q (sites (U,V)) ↔
      FaultAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) := by
    constructor
    · intro h
      simp only [loss_sites] at h
      change (0 : ℤ) < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at h
      exact physical_channels (q := q) (U := U) (V := V) (by omega)
    · rintro ⟨A,B,h⟩
      exact positive_of_channels h
  rw [a]
  rcases parity_pair hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases parity_pair hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact ⟨reverse_columns, reverse_columns⟩
  · exact ⟨reverse_rows, reverse_rows⟩
  · exact ⟨fun h => reverse_rows (reverse_columns h),
      fun h => reverse_columns (reverse_rows h)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
