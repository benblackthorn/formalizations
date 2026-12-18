module

public import ConductorDescent.Census24.Refinement

/-!
# Submultisets of a column

The high bit of each four-bit slot is free. Adding those five
bits before subtracting a submultiset leaves all five bits set.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- All five-part compositions of a column height. -/
@[expose]
def columnsOf (h : ℕ) : List ℕ :=
  (List.range (h+1)).flatMap fun u =>
    (List.range (h-u+1)).flatMap fun v =>
      (List.range (h-u-v+1)).flatMap fun w =>
        (List.range (h-u-v-w+1)).map fun x =>
          u + 16 * (v + 16 * (w + 16 * (x + 16 * (h-u-v-w-x))))

/-- Subtract x from a with a spare bit above each count. -/
@[expose]
def fits (a x : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add a 0x88888) x) 0x88888) 0x88888

theorem mem_columnsOf (u v w x y h : ℕ) (he : u+v+w+x+y = h) :
    u + 16 * (v + 16 * (w + 16 * (x + 16 * y))) ∈ columnsOf h := by
  simp only [columnsOf, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨u,by omega,v,by omega,w,by omega,x,by omega,?_⟩
  rw [show h-u-v-w-x = y by omega]

theorem actual_column {r j : ℕ} (hr : Step r ∨ r = 24) (hj : j < r) (w : Word) :
    column r w j ∈ columnsOf (24/r) := by
  exact mem_columnsOf _ _ _ _ _ _ (sum_column hr hj w)

private theorem mark {i : ℕ} (h : Nat.testBit 0x88888 i = true) :
    i = 3 ∨ i = 7 ∨ i = 11 ∨ i = 15 ∨ i = 19 := by
  have hi : i < 20 := by
    by_contra! hx
    have lt : 0x88888 < 2^i :=
      (by decide : 0x88888 < 2^20).trans_le (Nat.pow_le_pow_right (by decide) hx)
    simp only [Nat.testBit_lt_two_pow lt, Bool.false_eq_true] at h
  have key : ∀ k : Fin 20, Nat.testBit 0x88888 k.val = true →
      k.val = 3 ∨ k.val = 7 ∨ k.val = 11 ∨ k.val = 15 ∨ k.val = 19 := by decide
  exact key ⟨i,hi⟩ h

theorem fits_add {u v w x y : ℕ} (hu : u ≤ 5) (hv : v ≤ 5) (hw : w ≤ 5)
    (hx : x ≤ 5) (hy : y ≤ 5) (a : ℕ) :
    fits (a + (u + 16 * (v + 16 * (w + 16 * (x + 16 * y))))) a = true := by
  rw [fits, Nat.beq_eq, Nat.land_eq, Nat.sub_eq, Nat.add_eq,
    Nat.add_assoc, Nat.add_sub_cancel_left]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hi : Nat.testBit 0x88888 i with
  | false => exact Bool.and_false _
  | true =>
    rw [Bool.and_true, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    rcases mark hi with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reducePow] <;> omega

theorem fits_column {w : Word} (hw : Balanced w) (r j a : ℕ) :
    fits (a + column r w j) a = true :=
  fits_add (bin_le hw _ _ _) (bin_le hw _ _ _) (bin_le hw _ _ _)
    (bin_le hw _ _ _) (bin_le hw _ _ _) a

end ConductorDescent.Census24
