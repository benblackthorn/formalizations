module

public import Cyc22PlanePaint

/-! The actual ordered column receiver and unique retrieval of frequency and sign. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Retained bit for the sign at the key one past the missing one. -/
@[expose] def mark :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.paleySignUnit

theorem mark_sign (ε : Bool) : mark ε = 1 ∨ mark ε = -1 := by
  cases ε <;> simp [mark,paleySignUnit]

theorem mark_unique {ε δ : Bool} (h : mark ε = mark δ) : ε = δ := by
  cases ε <;> cases δ <;> revert h <;> decide

/-- The column mask, even and odd slots in that order. -/
@[expose] def columns (h : F) (ε : Bool) : Shore :=
  pack (paint h (-mark ε)) (paint h (mark ε))

theorem columns_read (h : F) (ε : Bool) :
    keys (columns h ε) 0 = paint h (-mark ε) ∧
    keys (columns h ε) 1 = paint h (mark ε) := by
  rw [columns, pack_even, pack_odd]
  exact ⟨rfl, rfl⟩

theorem columns_size (h : F) (ε : Bool) :
    (columns h ε).card = 10 ∧ majority (columns h ε) = 5 ∧ doubles (columns h ε) = 0 := by
  obtain ⟨a, b⟩ := columns_read h ε
  obtain ⟨c, d⟩ := paint_sizes h (mark_sign ε)
  have ht := key_total (columns h ε)
  have hm := key_majority (columns h ε)
  have hu := key_sizes (columns h ε)
  rw [a, b, c, d] at ht hm
  rw [a, b, union_hole h (mark_sign ε), Finset.card_compl,
    ZMod.card, Finset.card_singleton] at hu
  omega

theorem columns_of_member {q : C22ProjectiveRoot} {U V : Shore} (m : Member q U V) :
    ∃ h ε, V = columns h ε := by
  obtain ⟨h, s, hs, _, a, b⟩ := palette m
  obtain ⟨c, d⟩ := both_five m
  obtain ⟨r, t⟩ := paint_sizes h hs
  have he : keys V 0 = paint h (-s) :=
    Finset.eq_of_subset_of_card_le (fun x hx => color.mpr (a x hx)) (by omega)
  have ho : keys V 1 = paint h s :=
    Finset.eq_of_subset_of_card_le (fun x hx => color.mpr (b x hx)) (by omega)
  obtain ⟨ε, hε⟩ : ∃ ε, mark ε = s := by
    rcases hs with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  refine ⟨h, ε, ?_⟩
  rw [columns, hε, ← he, ← ho, pack_keys]

theorem columns_unique {h k : F} {ε δ : Bool} (e : columns h ε = columns k δ) :
    h = k ∧ ε = δ := by
  obtain ⟨a, b⟩ := columns_read h ε
  obtain ⟨c, d⟩ := columns_read k δ
  rw [e] at a b
  have eq : ({h} : Keys)ᶜ = ({k} : Keys)ᶜ := by
    rw [← union_hole h (mark_sign ε), ← union_hole k (mark_sign δ), ← a, ← b, c, d]
  have same : h = k := by
    by_contra ne
    have hx : h ∈ ({k} : Keys)ᶜ := Finset.mem_compl.mpr (by simpa using ne)
    rw [← eq] at hx
    simp at hx
  subst k
  refine ⟨rfl, mark_unique ?_⟩
  have e₁ : mark ε = 1 ↔ mark δ = 1 := by
    have h₁ : h + 1 ∈ paint h (mark ε) ↔ mark ε = 1 := by
      rw [color, add_sub_cancel_left, one_pow, eq_comm]
    have h₂ : h + 1 ∈ paint h (mark δ) ↔ mark δ = 1 := by
      rw [color, add_sub_cancel_left, one_pow, eq_comm]
    rw [← h₁, ← h₂, ← b, d]
  rcases mark_sign ε with u | u
  · exact u.trans (e₁.mp u).symm
  rcases mark_sign δ with t | t
  · exact (e₁.mpr t).trans t.symm
  · exact u.trans t.symm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
