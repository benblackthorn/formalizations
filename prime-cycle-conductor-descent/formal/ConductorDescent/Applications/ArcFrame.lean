module

public import ConductorDescent.Applications.PentagonBill

/-!
# Parity arrays over the twenty-five letters

There are fifty three-bit cells. Read the even column in the
low places and the odd column above it. The inventory and
column masses are the first conditions on such a row.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary


/-- Two time columns over the full alphabet. -/
abbrev Row := Frame 5 2

/-- The column and inventory conditions. -/
@[expose]
def Good (F : Row) : Prop := Sized F ∧ Entire (stock F)

/-- Recover a row from its fifty fields. -/
@[expose]
def read (x : ℕ) : Row := fun j d => cell x (j.val*25+d.val)

/-- Packed order for choosing between equivalent rows. -/
@[expose]
def number (F : Row) : ℕ :=
  pack 3 (fun i => F (i/25 : ℕ) (i%25 : ℕ)) 50

variable {x : ℕ} {F : Row}

theorem displayed (h : Displays x F) : read x = F := by
  funext j d
  have he := h j.val (ZMod.val_lt _) d.val (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at he
  exact he

theorem field (x : ℕ) {j d : ℕ} (hj : j < 2) (hd : d < 25) :
    read x j d = cell x (j*25+d) := by
  rw [read, ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hd]

theorem read_number (hx : x < 2^150) : number (read x) = x := by
  unfold number
  refine Eq.trans ?_ (pack_piece (n := 50) (w := 3) (by decide) hx)
  refine pack_congr fun i hi => ?_
  rw [field _ (by omega) (Nat.mod_lt _ (by decide)), Nat.mul_comm, Nat.div_add_mod]
  rfl

end ConductorDescent.Pentagon.Parity
