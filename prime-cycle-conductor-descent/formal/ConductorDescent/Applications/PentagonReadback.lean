module

public import ConductorDescent.Applications.PentagonFields

/-!
# Reading back a packed record

Use the column interpretation on a single row to verify the
storage bound and identify every field.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


variable {n w i : ℕ} {f g : ℕ → ℕ}

theorem pack_congr (h : ∀ j < n, f j = g j) : pack w f n = pack w g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, pack, ih (fun j hj => h j (by omega)), h n (by omega)]

private theorem as_columns (hw : 0 < w) (hf : ∀ j < n, f j < 2^w) :
    pack w f n = value (fields w (fun j => fill (f j))) (n*w) 0 := by
  rw [read_fields hw]
  exact pack_congr fun j hj => (read_fill (by decide : 0 < width) (hf j hj)).symm

theorem pack_lt (hw : 0 < w) (hf : ∀ j < n, f j < 2^w) : pack w f n < 2^(n*w) := by
  rw [as_columns hw hf]
  exact read_lt _ _ _

theorem piece_pack (hw : 0 < w) (hf : ∀ j < n, f j < 2^w) (hi : i < n) :
    piece (pack w f n) (i*w) w = f i := by
  have he : i*w+w ≤ n*w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  rw [as_columns hw hf, ← read_slice _ he, read_cell hw, read_fill (by decide) (hf i hi)]

theorem pack_piece {x : ℕ} (hw : 0 < w) (hx : x < 2^(n*w)) :
    pack w (fun j => piece x (j*w) w) n = x := by
  have hs := read_fill (by decide : 0 < width) hx
  have h (j : ℕ) (hj : j < n) :
      value (slice (fill x) (j*w)) w 0 = piece x (j*w) w := by
    rw [read_slice _ (m := n*w) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj), hs]
  rw [pack_congr (fun j hj => (h j hj).symm), ← read_fields hw]
  refine Eq.trans ?_ hs
  apply rank_congr
  intro j _
  rw [fields, small_eq, slice, Nat.mul_comm (j/w) w, Nat.div_add_mod]

theorem piece_lt (x a n : ℕ) : piece x a n < 2^n :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem join_lt {x y n m : ℕ} (hx : x < 2^n) (hy : y < 2^m) :
    x + 2^n * y < 2^(n+m) := by
  rw [pow_add]
  have he := Nat.mul_le_mul_left (2^n) hy
  rw [Nat.mul_succ] at he
  omega

theorem first_field {x : ℕ} (hx : x < 2^n) (y : ℕ) :
    piece (x + 2^n * y) 0 n = x := by
  rw [piece, Nat.shiftRight_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem second_field {x y m : ℕ} (hx : x < 2^n) (hy : y < 2^m) :
    piece (x + 2^n * y) n m = y := by
  rw [piece, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mod_eq_of_lt hy]

end ConductorDescent.Pentagon.Binary
