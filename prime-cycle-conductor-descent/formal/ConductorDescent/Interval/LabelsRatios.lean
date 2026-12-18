module

public import ConductorDescent.Interval.LabelsMarked
public import ConductorDescent.Interval.SlotPartners

/-!
# Undoing rotations in a colour test

Once a product has been chosen in a fixed power class, undo the
rotations of the two slots to find the required ratio of colours.
At the distinguished mark the chosen ratio is just the colour.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k p : ℕ} {G : Type u} {J : Type v} {W : G → ℂ}
  (A : Marked k p J W) {d : Label k} {c : ℂ}

theorem ratio_mem {i j : Option J} (hm : c ^ p = value d) (z : Phase p)
    (eq : gap A.code i j = d) :
    c * z.val / (A.turn i / A.turn j) ∈ roots p := by
  have nz := letter_ne_zero A.hk (A.letters i)
  have nw := letter_ne_zero A.hk (A.letters j)
  change (c * z.val / _) ^ p = 1
  rw [div_pow, mul_pow, z.2, mul_one, hm, ← eq, gap, value_sub, A.at_slot, A.at_slot,
    ← div_pow, div_self (pow_ne_zero _ (div_ne_zero nz nw))]

/-- A fixed product from the chosen bin imposes one colour ratio on
each incidence. -/
@[expose]
noncomputable def ratio (hm : c ^ p = value d) (z : Phase p) : Ratios p J :=
  fun i j => if eq : gap A.code i j = d then
    ⟨c * z.val / (A.turn i / A.turn j), ratio_mem A hm z eq⟩ else z

theorem at_mark (i : J) (hm : A.turn (some i) ^ p = value (A.code i)) (z : Phase p) :
    ratio A hm z (some i) none = z := by
  have nz := letter_ne_zero A.hk (A.letters (some i))
  apply Subtype.ext
  simp [ratio, gap, A.base, nz, mul_div_cancel_left₀]

theorem hit_iff (row : IsRow k W) (hm : c ^ p = value d)
    (z : Phase p) (x y : G) :
    A.slots.hit A.code d (ratio A hm z) x y ↔ W x * star (W y) = c * z.val := by
  have eq (h : W x * star (W y) = c * z.val) :
      gap A.code (A.slots.slot x) (A.slots.slot y) = d := by
    apply value_injective
    rw [gap, value_sub, A.at_site, A.at_site, ← div_pow, div_eq_mul_inv,
      ← star_eq_inv A.hk (row y), h, mul_pow, z.2, mul_one, hm]
  rw [Slots.hit]
  by_cases h : gap A.code (A.slots.slot x) (A.slots.slot y) = d
  · rw [and_iff_right h, ratio, dite_eq_left h]
    dsimp only
    rw [star_eq_inv A.hk (row y), ← div_eq_mul_inv, div_eq_iff (letter_ne_zero A.hk (row y)),
      A.rotated x, A.rotated y]
    have hx := letter_ne_zero A.hk (A.letters (A.slots.slot x))
    have hy := letter_ne_zero A.hk (A.letters (A.slots.slot y))
    field_simp
  exact iff_of_false (fun u => h u.1) (fun u => h (eq u))

end ConductorDescent.Interval.Labels
