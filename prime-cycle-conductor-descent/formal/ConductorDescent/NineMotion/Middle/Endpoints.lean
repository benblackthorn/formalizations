module

public import ConductorDescent.NineMotion.Middle.Packets

/-!
# Decoding consecutive intervals

The field following a right endpoint u starts at u+1, with
wraparound only at 2^42. Only the first field has its lower
endpoint supplied separately.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Finset Lanes Pentagon.Binary Search

variable {z : Packet} {r s a : ℕ}

/-- Start at a in row zero, then advance past the preceding right endpoint modulo the limit. -/
@[expose] def left (z : Packet) (a r : ℕ) :=
  if r = 0 then a else (right z (r-1)+1)%limit

theorem right_lt (z : Packet) (r : ℕ) : right z r < limit := cell_lt _ _ _ _

theorem left_lt (z : Packet) (ha : a < limit) (r : ℕ) : left z a r < limit := by
  rw [left]
  split
  · exact ha
  exact Nat.mod_lt _ (by decide)

theorem upper_word (z : Packet) :
    (upper z : ℤ) = word (rows z) width (fun r => right z r) :=
  low_word (by decide) _ (by decide)

private theorem prior (z : Packet) (r : ℕ) :
    cell width (ends z <<< width) 42 r = if r = 0 then 0 else right z (r-1) := by
  cases r with
  | zero =>
    simp only [cell,piece,zero_mul,Nat.shiftRight_zero,Nat.shiftLeft_eq,ite_true]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (show 2^42 ∣ 2^width by decide) _)
  | succ r =>
    have he : (ends z <<< width) >>> width = ends z := by
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [← next_cell,he,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    rfl

private theorem head_word (hn : 0 < rows z) (c : ℕ) :
    (c : ℤ) = word (rows z) width (fun r => if r = 0 then c else 0) := by
  rw [word,sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · simp
  intro i _ hi
  simp [hi]

private def raised (z : Packet) (a r : ℕ) : ℤ :=
  ↑(cell width (ends z <<< width) 42 r) +
    (if r = 0 then ↑((a+limit-1)%limit) else 0) + 1

private theorem ready (z : Packet) (a : ℕ) : fits (rows z) width (raised z a) := by
  intro i _
  rw [raised]
  have := Nat.mod_lt (a+limit-1) (by decide : 0 < limit)
  have := cell_lt width (ends z <<< width) 42 i
  unfold width limit at *
  split <;> omega

private theorem read_low {n x : ℕ} {f : ℕ → ℤ} (h : (x : ℤ) = word n width f)
    (hf : fits n width f) (hr : r < n) :
    cell width x 42 r = (f r).toNat % limit := by
  have he := Lanes.read hf (by decide) hr
  rw [← h,Int.toNat_natCast] at he
  rw [← he,cell,piece,piece]
  exact (Nat.mod_mod_of_dvd _ (show 2^42 ∣ 2^width by decide)).symm

theorem lower_word (hn : 0 < rows z) (ha : a < limit) :
    (lower z a : ℤ) = word (rows z) width (fun r => left z a r) := by
  let x := cut (rows z) width (ends z <<< width) 0 42 + (a+limit-1)%limit +
    stripe (rows z) width
  have h : (x : ℤ) = word (rows z) width (raised z a) := by
    dsimp only [x]
    rw [Nat.cast_add,Nat.cast_add,low_word (by decide) _ (by decide),
      head_word hn ((a+limit-1)%limit),stripe_word _ (by decide),plus,plus]
    rfl
  rw [lower,low_word (by decide) _ (by decide)]
  apply word_congr
  intro r hr
  rw [read_low h (ready z a) hr,raised,prior,left]
  have := right_lt z (r-1)
  unfold limit at *
  split <;> omega

theorem read_full {n x : ℕ} {f : ℕ → ℕ} (h : (x : ℤ) = word n width (fun i => f i))
    (hf : ∀ i, f i < limit) (hr : r < n) :
    cell width x width r = f r := by
  have ht : fits n width (fun i => f i) := by
    intro i _
    have he := (hf i).trans (by decide : limit < 2^width)
    exact ⟨Int.natCast_nonneg _, by dsimp; exact_mod_cast he⟩
  have he := Lanes.read ht (by decide) hr
  rw [← h,Int.toNat_natCast,Int.toNat_natCast] at he
  exact he

end ConductorDescent.NineMotion.Middle.Panel
