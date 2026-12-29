module

public import Cyc22PlaneConverse

/-! A two-way receiver for the original, ordered majority-six positiveSites filter. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem row_amounts {U : Shore} {X Y : Keys} (o : Oriented U X Y)
    (sx : X.card = 6) (sy : Y.card = 3) :
    U.card = 9 ∧ majority U = 6 ∧ doubles U ≤ 3 := by
  have t := key_total U
  have m := key_majority U
  have d := key_inter U
  have b : (X ∩ Y).card ≤ 3 :=
    (Finset.card_le_card (show X ∩ Y ⊆ Y from fun _ hx => (Finset.mem_inter.mp hx).2)).trans sy.le
  rcases o with ⟨e, r⟩ | ⟨e, r⟩
  · rw [e, r] at t m d
    omega
  · rw [e, r] at t m d
    rw [Finset.inter_comm] at d
    omega

theorem exact_filter (q : C22ProjectiveRoot) (U V : Shore) :
    Member q U V ↔ ∃ (X Y : Keys) (h : F) (ε : Bool), Oriented U X Y ∧ X.card = 6 ∧
      Y.card = 3 ∧ V = columns h ε ∧ Coplanar Y Xᶜ := by
  constructor
  · intro m
    obtain ⟨h, ε, r⟩ := columns_of_member m
    obtain ⟨X, Y, o, sx, sy, _, A, B, g⟩ := original_signs m
    subst V
    exact ⟨X, Y, h, ε, o, sx, sy, rfl, necessary g sx⟩
  · rintro ⟨X, Y, h, ε, o, sx, sy, rfl, p⟩
    obtain ⟨A, B, g⟩ := sufficient q h ε p
    obtain ⟨hu, hm, hd⟩ := row_amounts o sx sy
    obtain ⟨hv, hc, e⟩ := columns_size h ε
    have hf : Fits (U, columns h ε) := by
      change majority U + doubles (columns h ε) ≤ (columns h ε).card ∧
        doubles U + majority (columns h ε) ≤ (columns h ε).card
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_shape.mpr ⟨hu, hv⟩, hf, recover_signs o g⟩, hm⟩, e⟩

theorem oriented_unique {U : Shore} {X Y R T : Keys} (o : Oriented U X Y)
    (a : Oriented U R T) (sy : Y.card = 3)
    (sr : R.card = 6) : X = R ∧ Y = T := by
  rcases o with ⟨x, y⟩ | ⟨y, x⟩ <;> rcases a with ⟨r, t⟩ | ⟨t, r⟩
  · exact ⟨x.symm.trans r, y.symm.trans t⟩
  · rw [← y, r] at sy
    omega
  · rw [← y, r] at sy
    omega
  · exact ⟨x.symm.trans r, y.symm.trans t⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
