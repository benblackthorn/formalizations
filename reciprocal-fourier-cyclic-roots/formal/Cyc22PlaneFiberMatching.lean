module

public import Cyc22PlaneTiedLabels
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Bijections are made separately on each point fibre, not on the set of distinct vertices. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem matching (f : F → Point) (g : Ticket → Point)
    (h : ∀ e, mass Finset.univ f e = mass Finset.univ g e) :
    ∃ π : F ≃ Ticket, ∀ x, g (π x) = f x := by
  have n (p : Point) :
      Fintype.card { x : F // f x = p } = Fintype.card { x : Ticket // g x = p } := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h p
  let E : ∀ p : Point, {x // f x = p} ≃ {x // g x = p} :=
    fun p => Fintype.equivOfCardEq (n p)
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

theorem flipped {f : F → Point} {S : Keys} (p : InPlane f S) :
    InPlane (fun x => reflect (f x)) S := by
  obtain ⟨r, s, t, u, hn, hp⟩ := p
  refine ⟨-t, -s, -r, u, ?_, ?_⟩
  · rintro ⟨e, a, b⟩
    exact hn ⟨neg_eq_zero.mp b, neg_eq_zero.mp a, neg_eq_zero.mp e⟩
  · intro x hx
    simp only [reflect, Int.cast_neg, neg_mul_neg]
    calc
      _ = u + (r * (f x).first + (s * (f x).second + t * (f x).third)) := by ring
      _ = 0 := hp x hx

theorem flipped_iff (f : F → Point) (S : Keys) :
    InPlane f S ↔ InPlane (fun x => reflect (f x)) S := by
  refine ⟨flipped, fun p => ?_⟩
  simpa only [reflect_twice] using flipped p

theorem image_plane {f : F → Point} {g : Ticket → Point} {π : F ≃ Ticket}
    (e : ∀ x, g (π x) = f x) (S : Keys) :
    InPlane f S ↔ InPlane g (S.image π) := by
  constructor
  · rintro ⟨r, s, t, u, hn, p⟩
    refine ⟨r, s, t, u, hn, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [e]
    exact p x hx
  · rintro ⟨r, s, t, u, hn, p⟩
    refine ⟨r, s, t, u, hn, ?_⟩
    intro x hx
    have t₁ := p (π x) (Finset.mem_image_of_mem _ hx)
    rw [e] at t₁
    exact t₁

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
