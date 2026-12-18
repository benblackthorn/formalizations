module

public import ConductorDescent.Interval.AtomMass

/-!
# The drop across a shift of the middle slot

Moving the middle slot in a directed chain changes each summand by
at most the crossing count. If the total is always divisible by p,
a high overlap therefore makes this shift a period.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {p : ℕ} {G : Type u} [CommGroup G] [Fintype G] {d : G}

theorem drop (A B : Finset G) (t d : G) :
    cuts A B t ≤ cuts A B (t * d) + cross B d := by
  let S := A.filter (fun x => x * t ∈ B)
  let P := fun x : G => x * (t * d) ∈ B
  have l : (S.filter P).card ≤ cuts A B (t * d) :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have r : (S.filter (fun x => ¬ P x)).card ≤ cross B d := by
    apply card_le_card_of_injOn (· * t)
    · intro x hx
      obtain ⟨h, bad⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp h).2, mem_compl.mpr (by rw [mul_assoc]; exact bad)⟩
    · exact fun _ _ _ _ e => mul_right_cancel e
  exact (card_filter_add_card_filter_not (s := S) P).symm.le.trans (Nat.add_le_add l r)

theorem inverse_cross (B : Finset G) (d : G) : cross B d⁻¹ = cross B d := by
  have h := cross_add_overlap B d⁻¹
  rw [cuts_inv B B] at h
  exact Nat.add_right_cancel (h.trans (cross_add_overlap B d).symm)

private theorem both (A B C : Finset G) (t d : G) :
    cuts A B t + cuts B C t ≤ cuts A B (t * d) + cuts B C (t * d) + 2 * cross B d := by
  have back := drop C B t⁻¹ d⁻¹
  rw [← mul_inv, cuts_inv, cuts_inv, inverse_cross] at back
  rw [two_mul, add_add_add_comm]
  exact Nat.add_le_add (drop A B t d) back

theorem shift (A B C : Finset G) (dv : ∀ t, p ∣ cuts A B t + cuts B C t)
    (high : p ≤ 2 * cuts B B d) (b : B.card = p) (odd : Odd p) (t : G) :
    cuts A B (t * d) + cuts B C (t * d) = cuts A B t + cuts B C t := by
  obtain ⟨m, e⟩ := odd
  have low := cross_add_overlap B d
  have fw := both A B C t d
  have bw := both A B C (t * d) d⁻¹
  rw [mul_inv_cancel_right, inverse_cross] at bw
  rcases lt_trichotomy (cuts A B (t * d) + cuts B C (t * d)) (cuts A B t + cuts B C t)
    with lt | eq | gt
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub (dv t) (dv _))
    omega
  · exact eq
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) (Nat.dvd_sub (dv _) (dv t))
  omega

end ConductorDescent.Interval.Atom
