module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Census24.Base

/-!
# Column counts

One column stores the multiplicities of its five digits, starting
with digit zero. Four bits per entry suffice because no digit occurs
more than five times in a balanced word.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- Pack the five counts at one time residue in base sixteen. -/
@[expose]
def pack (f : ℕ → ℕ) : ℕ :=
  f 0 + 16 * (f 1 + 16 * (f 2 + 16 * (f 3 + 16 * f 4)))

/-- Read a digit count. -/
@[expose]
def field (a d : ℕ) : ℕ := Nat.mod (Nat.div a (16 ^ d)) 16

/-- The actual count in residue j. -/
@[expose]
def bin (r : ℕ) (w : Word) (j : ℕ) (d : ZMod 5) : ℕ :=
  (univ.filter fun x => x.val % r = j ∧ w x = d).card

/-- The corresponding column of the compressed word. -/
@[expose]
def column (r : ℕ) (w : Word) (j : ℕ) : ℕ := pack fun d => bin r w j d

/-- Agreement of the first r columns of the frame with the compressed word. -/
@[expose]
def Reads (r : ℕ) (w : Word) (a : Frame) : Prop := ∀ j < r, a j = column r w j

variable {r j d : ℕ} {w : Word} {a : Frame}

theorem field_pack {f : ℕ → ℕ} (hf : ∀ i < 5, f i < 16) (hd : d < 5) :
    field (pack f) d = f d := by
  change pack f / 16 ^ d % 16 = f d
  have h0 := hf 0 (by decide)
  have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide)
  have h4 := hf 4 (by decide)
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [pack, Nat.reducePow] <;> omega

theorem pack_add (f g : ℕ → ℕ) :
    pack (fun i => f i + g i) = pack f + pack g := by
  simp only [pack]
  omega

theorem pack_congr {f g : ℕ → ℕ} (h : ∀ i < 5, f i = g i) : pack f = pack g := by
  simp only [pack, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide)]

theorem bin_le (hw : Balanced w) (r j : ℕ) (d : ZMod 5) : bin r w j d ≤ 5 := by
  have hb : bin r w j d ≤ count w d :=
    card_le_card fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩
  have he := hw d
  omega

theorem field_column (hw : Balanced w) (r j : ℕ) (hd : d < 5) :
    field (column r w j) d = bin r w j d := by
  exact field_pack (f := fun i => bin r w j i)
    (fun i _ => (bin_le hw _ _ _).trans_lt (by decide)) hd

theorem Reads.counts (ha : Reads r w a) (hw : Balanced w) (hj : j < r) (d : ZMod 5) :
    field (a j) d.val = bin r w j d := by
  rw [ha j hj, field_column hw _ _ d.val_lt, ZMod.natCast_zmod_val]

theorem sum_bin (w : Word) (r j : ℕ) (f : ZMod 5 → ℕ) :
    ∑ d, bin r w j d * f d = ∑ x : ZMod 24, if x.val % r = j then f (w x) else 0 := by
  simp only [bin, card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x.val % r = j <;> simp [h]

theorem single_column (w : Word) (x : ZMod 24) (d : ZMod 5) :
    bin 24 w x.val d = if w x = d then 1 else 0 := by
  simp only [bin, card_filter]
  have one (y : ZMod 24) : y.val % 24 = x.val ↔ y = x := by
    rw [Nat.mod_eq_of_lt y.val_lt, (ZMod.val_injective 24).eq_iff]
  simp only [one, ite_and]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]

end ConductorDescent.Census24
