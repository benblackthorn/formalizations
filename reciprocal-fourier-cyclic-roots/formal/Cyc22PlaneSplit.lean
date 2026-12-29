module

public import Cyc22PlaneCarrier
public import Cyc22CapChannels
import Cyc22CenteredStrictCut
import Cyc22CenteredMiddle

/-! Prime cut and the two ordered signs, before any Paley specialization. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem width {q : C22ProjectiveRoot} {U V : Shore} (m : Member q U V) :
    ((keys V 0).card = 5 ∧ (keys V 1).card = 5) ∨
    (doubles U = 0 ∧
      (((keys V 0).card = 8 ∧ (keys V 1).card = 2) ∨
       ((keys V 1).card = 8 ∧ (keys V 0).card = 2))) := by
  obtain ⟨hu, hv, _, _, hf, hr⟩ := details m
  have h := EvenCenter.Upper.strict_physical q (U, V) hf hr
  change majority V + doubles U < U.card at h
  have cap := EvenCenter.Upper.no_middle (original_fault m)
  have hs := key_total V
  have hm := key_majority V
  omega

/-- X is the long row band, with the parity still recoverable. -/
abbrev Oriented (U : Shore) (X Y : Keys) : Prop :=
  (keys U 0 = X ∧ keys U 1 = Y) ∨ (keys U 0 = Y ∧ keys U 1 = X)

theorem original_signs {q : C22ProjectiveRoot} {U V : Shore} (m : Member q U V) :
    ∃ X Y : Keys, Oriented U X Y ∧ X.card = 6 ∧ Y.card = 3 ∧
    (X ∩ Y).card = doubles U ∧
    ∃ A B : Signal, ChannelsAt q X Y (keys V 0) (keys V 1) A B := by
  obtain ⟨hu, _, hm, _, _, hr⟩ := details m
  obtain ⟨A, B, g⟩ := physical_channels hr
  rcases ordered_rows hu hm with ⟨x, y⟩ | ⟨x, y⟩
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, x, y, key_inter U, A, B, g⟩
  · exact ⟨keys U 1, keys U 0, Or.inr ⟨rfl, rfl⟩, x, y,
      (congrArg Finset.card (Finset.inter_comm _ _)).trans (key_inter U), _, _, g.swap⟩

theorem recover_signs {q : C22ProjectiveRoot} {U V : Shore} {X Y : Keys}
    {A B : Signal} (o : Oriented U X Y)
    (g : ChannelsAt q X Y (keys V 0) (keys V 1) A B) : 0 < loss q (sites (U, V)) := by
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact positive_of_channels g
  · exact positive_of_channels g.swap

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
