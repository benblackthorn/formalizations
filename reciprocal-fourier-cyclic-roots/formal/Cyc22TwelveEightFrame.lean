module

public import Cyc22TwelvePartition
public import Cyc22PlaneSplit
public import Cyc22SquareKeys

/-! The physical ordered majority-eight row split and the single missing column residue. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- X is the actual majority support, not translated; t is the lone minority key. -/
structure Frame (U V : Shore) (X : Keys) (t h : F) : Prop where
  rows : Plane.Oriented U X {t}
  size : X.card = 8
  holes : (Xᶜ).card = 3
  long : V.card = 10
  separate : Disjoint (keys V 0) (keys V 1)
  used : keys V 0 ∪ keys V 1 = ({h} : Keys)ᶜ
  fits : Fits (U, V)

theorem split_rows {U : Shore} (hu : U.card = 9) (hm : majority U = 8) :
    ∃ X : Keys, ∃ t : F, Plane.Oriented U X {t} ∧ X.card = 8 := by
  have sum := key_total U
  have maj := key_majority U
  have cases' : ((keys U 0).card = 8 ∧ (keys U 1).card = 1) ∨
      ((keys U 1).card = 8 ∧ (keys U 0).card = 1) := by omega
  rcases cases' with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hy
    exact ⟨keys U 0, t, Or.inl ⟨rfl, ht⟩, hx⟩
  · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hy
    exact ⟨keys U 1, t, Or.inr ⟨ht, rfl⟩, hx⟩

theorem row_signals {q : C22ProjectiveRoot} {U V : Shore} {X : Keys} {t : F}
    (o : Plane.Oriented U X {t}) (r : (c22OrderedFourierMinor q U V).rank < U.card) :
    ∃ A B : Signal, ChannelsAt q X {t} (keys V 0) (keys V 1) A B := by
  obtain ⟨A, B, g⟩ := physical_channels r
  rcases o with ⟨e, f⟩ | ⟨e, f⟩
  · rw [e, f] at g
    exact ⟨A, B, g⟩
  · rw [e, f] at g
    exact ⟨_, _, g.swap⟩

theorem read_frame {q : C22ProjectiveRoot} {U V : Shore}
    (m : (U, V) ∈ branch q 8 0) :
    ∃ (X : Keys) (t h : F), Frame U V X t h ∧
      ∃ A B : Signal, ChannelsAt q X {t} (keys V 0) (keys V 1) A B := by
  obtain ⟨p, hm, hd⟩ := mem_branch.mp m
  obtain ⟨hu, hv, fit, rank, _⟩ := mem_active.mp p
  obtain ⟨X, t, o, sx⟩ := split_rows (U := U) hu hm
  obtain ⟨h, hh⟩ := Plane.one_hole (V := V) hv hd
  have dis : Disjoint (keys V 0) (keys V 1) := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp ((key_inter V).trans hd))
  refine ⟨X, t, h, ⟨o, sx, ?_, hv, dis, ?_, fit⟩, row_signals o rank⟩
  · rw [Finset.card_compl, ZMod.card, sx]
  · rw [← hh, compl_compl]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
