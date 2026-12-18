module

public import ConductorDescent.Interval.SevenSupport

/-!
# A forbidden pair of incomplete polygons

Six points of a heptagon and four of a pentagon, omitting their
intersection, cannot lie in the support. Inversion would force
both polygons to pass through one. Adding that point gives the
two forbidden complete sets of directions.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {A B S : Finset ℂ} {a b : ℂ}

private theorem complete_set {p : ℕ} (h : Restricted S) (sub : A ⊆ S)
    (size : p ≤ A.card + 1) (power : ∀ z ∈ A, z ^ p = 1) (miss : 1 ∉ A) : Full p S := by
  obtain ⟨T, incl, card⟩ := exists_subset_card_eq (s := insert 1 A) (n := p)
    (by rw [card_insert_of_notMem miss]; exact size)
  refine ⟨T, incl.trans (insert_subset h.2.2.1 sub), card, fun z hz => ?_⟩
  rcases mem_insert.mp (incl hz) with rfl | e
  · exact one_pow _
  exact power _ e

private theorem inverted {p : ℕ} (h : Restricted S) (sub : A ⊆ S)
    (size : 0 < A.card) (power : ∀ z ∈ A, z ^ p = a) (ne : a ≠ 1) :
    ∃ C : Finset ℂ, C ⊆ S ∧ C.card = A.card ∧ Disjoint A C ∧
      (∀ z ∈ C, z ^ p = a⁻¹) ∧ ∀ z ∈ C, z⁻¹ ∈ A := by
  obtain ⟨z, hz⟩ := card_pos.mp size
  have neq : a ≠ a⁻¹ := by
    intro eq
    exact ne ((power z hz).symm.trans
      (h.2.2.2.1 z (sub hz) p (by rw [power _ hz]; exact eq)))
  let C := A.image (·⁻¹)
  have mem (x) (hx : x ∈ C) : x⁻¹ ∈ A := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rwa [inv_inv]
  have pc (x) (hx : x ∈ C) : x ^ p = a⁻¹ := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [inv_pow, power y hy]
  exact ⟨C, fun x hx => inv_inv x ▸ h.2.1 _ (sub (mem _ hx)),
    card_image_of_injective _ inv_injective,
    disjoint_left.mpr (fun x l r => neq ((power _ l).symm.trans (pc _ r))), pc, mem⟩

theorem Restricted.no_cross (h : Restricted S) (sa : A ⊆ S) (sb : B ⊆ S)
    (ca : 6 ≤ A.card) (cb : 4 ≤ B.card)
    (pa : ∀ z ∈ A, z ^ 7 = a ∧ z ^ 5 ≠ b) (pb : ∀ z ∈ B, z ^ 5 = b ∧ z ^ 7 ≠ a) :
    False := by
  have ab : Disjoint A B := disjoint_left.mpr fun z l r =>
    (pb _ r).2 (pa _ l).1
  have left : a = 1 := by
    by_contra ne
    obtain ⟨C, sc, cc, ac, pc, _⟩ := inverted h sa (by omega) (fun z hz => (pa z hz).1) ne
    have meet : (C ∩ B).card ≤ 1 := by
      refine card_le_one.mpr (fun x hx y hy => ?_)
      obtain ⟨l, r⟩ := mem_inter.mp hx
      obtain ⟨u, v⟩ := mem_inter.mp hy
      exact equal_powers (by decide : Nat.Coprime 7 5) (by decide) ((pc _ l).trans (pc _ u).symm)
        ((pb _ r).1.trans (pb _ v).1.symm)
    have le := (card_le_card (union_subset sa (union_subset sc sb))).trans h.1
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨ac, ab⟩)] at le
    have := card_union_add_card_inter C B
    omega
  have right : b = 1 := by
    by_contra ne
    obtain ⟨C, sc, cc, bc, _, pc⟩ := inverted h sb (by omega) (fun z hz => (pb z hz).1) ne
    have ac : Disjoint A C := disjoint_left.mpr fun z l r =>
      (pb _ (pc _ r)).2 (by rw [inv_pow, (pa _ l).1, left, inv_one])
    have le := (card_le_card (union_subset sa (union_subset sb sc))).trans h.1
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨ab, ac⟩),
      card_union_of_disjoint bc] at le
    omega
  exact h.2.2.2.2 ⟨complete_set h sb (by omega) (fun z hz => (pb z hz).1.trans right)
    (fun hz => (pb _ hz).2 ((one_pow _).trans left.symm)),
    complete_set h sa (by omega) (fun z hz => (pa z hz).1.trans left)
      (fun hz => (pa _ hz).2 ((one_pow _).trans right.symm))⟩

end ConductorDescent.Interval.Triangles
