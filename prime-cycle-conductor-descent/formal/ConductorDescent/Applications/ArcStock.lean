module

public import ConductorDescent.Applications.ArcSites

/-!
# The completed inventory at every digit

Apply the mark at digit zero as the incoming carry. Even
at the maximum three-bit counts the sum fits in four places.
Check against the first entry of the same pentagon.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary OddCatalog Nineteen.SignedKeys


/-- Inventory after putting back the mark. -/
@[expose]
def full (x : Bits) (d : ℕ) :=
  add (low 3 (site x 0 d)) (low 3 (site x 1 d)) (if d = 0 then space else 0)

/-- The pentagon condition for all twenty-five entries. -/
@[expose]
def whole (x : Bits) :=
  requireAll (fun d => agrees (full x d) (full x (d%5)) 4) 25

variable {x : Bits} {i : ℕ}

theorem stock_two (F : Row) (d : Digit 5) : stock F d = F 0 d + F 1 d := by
  rw [stock, cyclic_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp

theorem counted (hi : i < width) (x : Bits) (d : Digit 5) :
    value (full x d.val) 4 i = stock (row x i) d + mark d := by
  rw [full, stock_two]
  have hc := read_lt (site x 0 d.val) 3 i
  have hd := read_lt (site x 1 d.val) 3 i
  have he := read_add (low 3 (site x 0 d.val)) (low 3 (site x 1 d.val))
    (if d.val = 0 then space else 0) 4 i
  rw [read_low _ (by decide), read_low _ (by decide)] at he
  have ht : digit ((if d.val = 0 then space else 0).testBit i) = mark d := by
    by_cases h : d = 0
    · simp [h, digit, mark, space_bit hi]
    simp [ZMod.val_eq_zero, h, mark, digit]
  rw [ht] at he
  have ha : mark d ≤ 1 := by unfold mark; split <;> decide
  rw [← site_val x i 0 d, ← site_val x i 1 d]
  change _ = value (site x 0 d.val) 3 i + value (site x 1 d.val) 3 i + mark d
  generalize digit _ = k at he
  omega

theorem complete_stock (hi : i < width) (h : (whole x).testBit i = true) :
    Entire (stock (row x i)) := by
  have hc (d : Digit 5) :
      stock (row x i) d + mark d = value (full x (d.val%5)) 4 i := by
    rw [← counted hi, ← agrees_bit hi]
    exact (require_bit hi _ _).mp h d.val (ZMod.val_lt _)
  intro d e he
  have hu : d.val%5 = e.val%5 :=
    (by decide +kernel : ∀ u v : Digit 5, 5*u = 5*v → u.val%5 = v.val%5) d e he
  rw [hc d, hc e, hu]

end ConductorDescent.Pentagon.Parity
