module

public import Cyc22TwelveEightPoint

/-! The actual same-q relation lies inside the original two Fits inequalities. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {U : Shore} {t : F} {δ : Bool} {X : Keys}

theorem minority_inter (p : Xᶜ ⊆ Plane.paint t (Plane.mark δ)) :
    X ∩ ({t} : Keys) = {t} := by
  have ht : t ∈ X := by
    by_contra n
    have bad := Plane.color.mp (p (Finset.mem_compl.mpr n))
    rw [sub_self, zero_pow (by decide : 5 ≠ 0)] at bad
    exact (Plane.sign_ne (Plane.mark_sign δ)).1 bad.symm
  ext x
  simp only [Finset.mem_inter, Finset.mem_singleton]
  exact ⟨And.right, fun e => ⟨e.symm ▸ ht, e⟩⟩

theorem row_data (o : Plane.Oriented U X {t}) (hc : (Xᶜ).card = 3)
    (p : Xᶜ ⊆ Plane.paint t (Plane.mark δ)) :
    U.card = 9 ∧ majority U = 8 ∧ doubles U = 1 := by
  rw [Finset.card_compl, ZMod.card] at hc
  have sz : X.card = 8 := by omega
  rw [← key_total U, ← key_majority U, ← key_inter U]
  rcases o with ⟨e, f⟩ | ⟨e, f⟩
  · rw [e, f, minority_inter p, sz, Finset.card_singleton]
    decide
  · rw [e, f, Finset.inter_comm, minority_inter p, sz, Finset.card_singleton]
    decide

theorem positive (q : C22ProjectiveRoot) (o : Plane.Oriented U X {t})
    (hc : (Xᶜ).card = 3) (p : Xᶜ ⊆ Plane.paint t (Plane.mark δ)) (h : F) (ε : Bool) :
    (U, Plane.columns h ε) ∈ branch q 8 0 := by
  obtain ⟨sz, a, u⟩ := row_data o hc p
  obtain ⟨sv, b, v⟩ := Plane.columns_size h ε
  have fit : Fits (U, Plane.columns h ε) := by
    change majority U + doubles (Plane.columns h ε) ≤ (Plane.columns h ε).card ∧
      doubles U + majority (Plane.columns h ε) ≤ (Plane.columns h ε).card
    rw [a, b, u, v, sv]
    decide
  exact mem_branch.mpr ⟨mem_active.mpr
    ⟨sz, sv, fit, physical_drop q o p h ε, show 6 < majority U by rw [a]; decide⟩, a, v⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
