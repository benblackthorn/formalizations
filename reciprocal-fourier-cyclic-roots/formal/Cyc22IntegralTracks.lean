module

public import Cyc22IntegralStock

/-! Removing the common key, with both directions of the literal column readback. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

/-- Column sets with one common residue and two tracked groups of sites. -/
structure Tracks (Q : Quad) (C D : Keys) (d : F) : Prop where
  common : C ∩ D = {d}
  left : ∀ t, t ∈ C ↔ t = d ∨ ∃ i, Q.plus i + d = t
  right : ∀ t, t ∈ D ↔ t = d ∨ ∃ i, Q.minus i + d = t

private theorem four_other {C : Keys} {d : F} (hc : C.card = 5) (hd : d ∈ C) :
    ∃ p : Fin 4 → F, Function.Injective p ∧ (∀ i, p i ≠ 0) ∧
      ∀ t, t ∈ C ↔ t = d ∨ ∃ i, p i + d = t := by
  have he : Fintype.card ↥(C.erase d) = 4 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hd, hc]
  let e : Fin 4 ≃ ↥(C.erase d) := (Fintype.equivFinOfCardEq he).symm
  refine ⟨fun i => (e i).val - d, ?_, ?_, ?_⟩
  · intro i j h
    apply e.injective
    apply Subtype.ext
    simpa only [sub_add_cancel] using congrArg (fun z : F => z + d) h
  · intro i
    exact sub_ne_zero.mpr (Finset.mem_erase.mp (e i).property).1
  · intro t
    simp only [sub_add_cancel]
    constructor
    · intro ht
      by_cases h : t = d
      · exact Or.inl h
      obtain ⟨i, hi⟩ := e.surjective ⟨t, Finset.mem_erase.mpr ⟨h, ht⟩⟩
      exact Or.inr ⟨i, congrArg Subtype.val hi⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact hd
      · exact (Finset.mem_erase.mp (e i).property).2

theorem tracked {C D : Keys} (hc : C.card = 5) (hd : D.card = 5)
    (hi : (C ∩ D).card = 1) : ∃ (Q : Quad) (d : F), Tracks Q C D d := by
  obtain ⟨d, he⟩ := Finset.card_eq_one.mp hi
  have h : d ∈ C ∩ D := by rw [he, Finset.mem_singleton]
  obtain ⟨p, hp, hpn, hl⟩ := four_other hc (Finset.mem_inter.mp h).1
  obtain ⟨m, hm, hmn, hr⟩ := four_other hd (Finset.mem_inter.mp h).2
  exact ⟨⟨p, m, hp, hm, hpn, hmn⟩, d, he, hl, hr⟩

variable {Q : Quad} {C D : Keys} {d : F}

theorem Tracks.intersection (h : Tracks Q C D d) : d ∈ C ∧ d ∈ D :=
  Finset.mem_inter.mp (by rw [h.common, Finset.mem_singleton])

theorem Tracks.disjoint (h : Tracks Q C D d) (i j : Fin 4) :
    Q.plus i ≠ Q.minus j := by
  intro e
  have hl := (h.left (Q.plus i + d)).mpr (Or.inr ⟨i, rfl⟩)
  have hr := (h.right (Q.plus i + d)).mpr (Or.inr ⟨j, by rw [e]⟩)
  have he := Finset.mem_inter.mpr ⟨hl, hr⟩
  rw [h.common, Finset.mem_singleton] at he
  exact Q.pnz i (add_right_cancel (he.trans (zero_add d).symm))

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
