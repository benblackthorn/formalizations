module

public import Cyc22EraseLiveImages

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical
open Split.Dyad (chi chi_add)

/-- Field modulo twenty-three for the character tests. -/
abbrev Small := ZMod 23

/-- Tabulated powers of two modulo twenty-three. -/
@[expose] def digit (k : Key) : Small :=
  match k.val with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 9
  | 6 => 18 | 7 => 13 | 8 => 3 | 9 => 6 | _ => 12

/-- Power-of-two character with frequency r. -/
@[expose] def residue (r x : Key) := digit (r*x)

theorem character (r : Key) : Character (residue r) := by
  have ok : ∀ x y, digit (x+y) = digit x*digit y := by decide
  intro x y
  simp only [residue,mul_add,ok]

theorem cancelled : ∀ r : Key, r ≠ 0 → (∑ x, residue r x) = 0 := by decide

variable {q : ℂ} {M : Finset Key} {I H : Suit}

theorem reduce (hq : IsPrimitiveRoot q 22) (p : Roll)
    (hit : value (chi q) p = 0) {r : Key} (nz : r ≠ 0) :
    value (residue r) p = 0 := by
  have flat (t : Key) : p t = p 0 := by
    simpa [Split.Trace.fold] using Split.Trace.same_fold hq p (fun j => j) hit t
  calc
    _ = ∑ k, (p 0 : Small)*residue r k := Finset.sum_congr rfl
      (fun k _ => congrArg (fun a : ℤ => (a : Small)*residue r k) (flat k))
    _ = 0 := by rw [← Finset.mul_sum,cancelled r nz,mul_zero]

/-- Vanishing of the determinant at every nonzero test frequency. -/
abbrev Sweep (M : Finset Key) (I H : Suit) : Prop :=
  ∀ r : Key, r ≠ 0 → ticket (residue r) M I H = 0

theorem required (hq : IsPrimitiveRoot q 22) (zero : ticket (chi q) M I H = 0) :
    Sweep M I H := by
  intro r nz
  rw [← image_ticket (character r)]
  exact reduce hq _ ((image_ticket (chi_add hq) M I H).trans zero) nz

theorem nonzero (hq : IsPrimitiveRoot q 22)
    (spot : ∃ r : Key, r ≠ 0 ∧ minor (bill (residue r) M I H) I H.b H.c ≠ 0) :
    minor (bill (chi q) M I H) I H.b H.c ≠ 0 := by
  obtain ⟨r,nz,ne⟩ := spot
  intro zero
  apply ne
  rw [← main_pivot (character r)]
  exact reduce hq _ ((main_pivot (chi_add hq) M I H).trans zero) nz

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
