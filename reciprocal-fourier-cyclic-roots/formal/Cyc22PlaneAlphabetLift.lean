module

public import Cyc22PlaneFiberMatching

/-! Exact two-way transport of every five-subset, with the original complex hyperplane condition. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Abstract five-ticket sets, still defined by genuine complex affine dependence. -/
@[expose] noncomputable def ticketPlanes (v : Ticket → Point) : Finset (Finset Ticket) := by
  classical
  exact (Finset.univ.powersetCard 5).filter (InPlane v)

theorem ticket_mem {v : Ticket → Point} {s : Finset Ticket} :
    s ∈ ticketPlanes v ↔ s.card = 5 ∧ InPlane v s := by
  classical
  simp [ticketPlanes]

theorem lift_planes (Y : Keys) (f : F → Point) (g : Ticket → Point)
    (v : ∀ S, Coplanar Y S ↔ InPlane f S)
    (m : ∀ e, mass Finset.univ f e = mass Finset.univ g e) :
    (incidences Y).card = (ticketPlanes g).card := by
  obtain ⟨π, eq⟩ := matching f g m
  have h (S : Keys) : S ∈ incidences Y ↔ S.image π ∈ ticketPlanes g := by
    rw [mem_incidences, ticket_mem, Finset.card_image_of_injOn π.injective.injOn,
      v, image_plane eq]
  apply Finset.card_bij (fun S _ => S.image π)
  · exact fun S hS => (h S).mp hS
  · exact fun _ _ _ _ n => Finset.image_injective π.injective n
  · intro T hT
    have n : (T.image π.symm).image π = T := by
      rw [Finset.image_image]
      simp only [Function.comp_def, π.apply_symm_apply, Finset.image_id']
    exact ⟨T.image π.symm, (h _).mpr (by rw [n]; exact hT), n⟩

theorem cycle_lift (a b c : F) (h : CycleView a b c) (m : a + c = 2 * b) :
    (incidences {a, b, c}).card = (ticketPlanes cycleCloud).card :=
  lift_planes _ _ _ (triple_iff (cycle_sep h)) (cycle_mass h m)

theorem source_lift (a b c : F) (h : SourceView a b c) :
    (incidences {a, b, c}).card = (ticketPlanes sourceCloud).card := by
  rcases source_skew h with m | m
  · exact lift_planes _ _ _ (triple_iff (source_sep h)) (source_mass h m)
  · exact lift_planes _ (fun i => reflect (viewAt a b c i)) _
      (fun S => (triple_iff (source_sep h) S).trans (flipped_iff _ _)) (opposite_mass h m)

theorem actual_by_tickets (q : C22ProjectiveRoot) :
    ((majorSix q).filter fun p => doubles p.2 = 0).card =
      (55 * (ticketPlanes cycleCloud).card + 110 * (ticketPlanes sourceCloud).card) * 44 := by
  rw [ordered_lift, weighted_fibres _ _ cycle_lift source_lift]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
