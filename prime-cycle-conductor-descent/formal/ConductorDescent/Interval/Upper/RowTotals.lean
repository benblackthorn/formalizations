module

public import ConductorDescent.Interval.Upper.WholePairs

/-!
# The three numerical contributions at order thirty-six
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

variable {m : ℕ} {D S T : Finset ℂ}

namespace Triple

theorem at_36 (two : w.TwoPrimes) (n : Fintype.card G = 36) :
    (w.indices 11).card = 2 - w.e ∧ (w.indices 13).card = 1 + w.e := by
  obtain ⟨a, c⟩ := indices_card two
  have := w.mark
  omega

/-- Multiplicities at the two labels meeting the mark. -/
@[expose]
noncomputable def incident (w : Triple k A) (q : ℕ) (z : ℂ) :=
  (w.codes q).count z + (w.codes q).count z⁻¹

private theorem correction (hk : 0 < k) (qp : q.Prime) (choice : ∀ i,
    w.width i = q ∨ w.width i = r) (diff : q ≠ r) (size : q * r = 143)
    (base : ∀ i, w.tag i = 1) (root : z ^ r = 1) :
    powerCount q z w.whole + powerCount q z⁻¹ w.whole =
      2 * (w.indices r).card + q * w.incident q z := by
  have rev : (z⁻¹) ^ r = 1 := by rw [inv_pow, root, inv_one]
  rw [population hk qp choice diff size base root, population hk qp choice diff size base rev,
    incident, mul_add, two_mul, add_add_add_comm]

theorem minus_links (hk : 0 < k) (n : Fintype.card G = 36) (two : w.TwoPrimes)
    (base : ∀ i, w.tag i = 1) (neg : w.e = 1) (root : z ^ 11 = 1) (ne : z ≠ 1)
    (away : z ∉ ratios (w.axis 13)) :
    links 13 z (rowBag A) (rowBag A) + 13 * w.incident 13 z = 61 := by
  have qp : Nat.Prime 13 := by decide
  have full := whole_links hk qp (fun i => (two i).symm) (by decide) rfl two base root ne away
  have adj := correction hk qp (fun i => (two i).symm) (by decide) rfl base root
  have act := remove_links (letter_ne_zero (by decide : 11 ≠ 0) root) ne 13 (rowBag A)
  rw [← w.minus neg] at act
  obtain ⟨a, c⟩ := at_36 two n
  rw [a, c, neg] at full
  rw [a, neg] at adj
  have := w.full_size
  omega

theorem plus_links (hk : 0 < k) (n : Fintype.card G = 36) (two : w.TwoPrimes)
    (base : ∀ i, w.tag i = 1) (pos : w.e = 0) (root : z ^ 11 = 1) (ne : z ≠ 1)
    (away : z ∉ ratios (w.axis 13)) :
    links 13 z (rowBag A) (rowBag A) = 100 + 13 * w.incident 13 z := by
  have qp : Nat.Prime 13 := by decide
  have full := whole_links hk qp (fun i => (two i).symm) (by decide) rfl two base root ne away
  have adj := correction hk qp (fun i => (two i).symm) (by decide) rfl base root
  rw [w.plus pos, adjust_links (letter_ne_zero (by decide : 11 ≠ 0) root) ne]
  obtain ⟨a, c⟩ := at_36 two n
  rw [a, c, pos] at full
  rw [a, pos] at adj
  have := w.full_size
  omega

theorem short_links (hk : 0 < k) (n : Fintype.card G = 36) (two : w.TwoPrimes)
    (base : ∀ i, w.tag i = 1) (pos : w.e = 0) (root : z ^ 13 = 1) (ne : z ≠ 1)
    (away : z ∉ ratios (w.axis 11)) :
    links 11 z (rowBag A) (rowBag A) = 59 + 11 * w.incident 11 z := by
  have qp : Nat.Prime 11 := by decide
  have full := whole_links hk qp two (by decide) rfl two base root ne away
  have adj := correction hk qp two (by decide) rfl base root
  rw [w.plus pos, adjust_links (letter_ne_zero (by decide : 13 ≠ 0) root) ne]
  obtain ⟨a, c⟩ := at_36 two n
  rw [a, c, pos] at full
  rw [c, pos] at adj
  have := w.full_size
  omega

end Triple

end ConductorDescent.Interval.Upper
