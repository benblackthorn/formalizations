module

public import ConductorDescent.Applications.PlaneSigns
public import Mathlib.Data.ZMod.Basic
import ConductorDescent.Applications.PlaneBasics

/-!
# Correctness of the residue arithmetic

Use only the required direction. Each histogram assignment
sets a bit in the level corresponding to its value. This
property is preserved by all the arithmetic operations.
-/

public section

namespace ConductorDescent.Plane

open Packed renaming Bits → Values

/-- Index s is in the indicated residue level. -/
@[expose]
def HasValue (s : ℕ) (X : Values) (a : ZMod 5) : Prop := (X a.val).testBit s = true

variable {s i : ℕ} {X Y : Values} {a b : ZMod 5}

private theorem lookup_eq (f : Values) {i : ℕ} (hi : i < 5) : lookup f i = f i := by
  unfold lookup
  split_ifs <;> congr 1 <;> omega

theorem HasValue.add (hx : HasValue s X a) (hy : HasValue s Y b) :
    HasValue s (add X Y) (a + b) := by
  have hs : ∀ a b : ZMod 5, ((a + b).val + 5 - a.val) % 5 = b.val := by decide
  refine anyBit_iff.mpr ⟨a.val, a.val_lt, ?_⟩
  rw [hs, lookup_eq _ a.val_lt, lookup_eq _ b.val_lt, Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hx, hy⟩

theorem HasValue.mul (hx : HasValue s X a) (hy : HasValue s Y b) :
    HasValue s (mul X Y) (a * b) := by
  refine anyBit_iff.mpr ⟨a.val, a.val_lt, anyBit_iff.mpr ⟨b.val, b.val_lt, ?_⟩⟩
  rw [ZMod.val_mul, ite_eq_left rfl, lookup_eq _ a.val_lt, lookup_eq _ b.val_lt,
    Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hx, hy⟩

private theorem sum_list {α : Type} (hs : s < 10000) {f : α → Values} {g : α → ZMod 5}
    (L : List α) (hf : ∀ i ∈ L, HasValue s (f i) (g i)) :
    HasValue s (total f L) (L.map g).sum := by
  induction L with
  | nil =>
    rw [total, List.map_nil, List.sum_nil, HasValue, ZMod.val_zero, zeros, ite_eq_left rfl]
    exact all_bit hs
  | cons i L ih =>
    rw [total, List.map_cons, List.sum_cons]
    exact (hf i List.mem_cons_self).add (ih fun j hj => hf _ (List.mem_cons_of_mem _ hj))

theorem total_value {α : Type} [DecidableEq α] (hs : s < 10000)
    {f : α → Values} {g : α → ZMod 5} {L : List α} (hl : L.Nodup)
    (hf : ∀ i ∈ L, HasValue s (f i) (g i)) :
    HasValue s (total f L) (∑ i ∈ L.toFinset, g i) := by
  rw [List.sum_toFinset _ hl]
  exact sum_list hs L hf

private theorem read_column (b : Bool) (hi : i < 4) :
    readColumn b i = projected b i := by
  unfold readColumn
  split_ifs <;> congr 1 <;> omega

theorem ordinary_value (hs : s < 10000) (t r i : ℕ)
    (he : signValue t r i (digit s (column i)) = a.val) :
    HasValue s (ordinary t r i) a := by
  have hcol : column i < 4 := Nat.mod_lt _ (by decide)
  unfold ordinary HasValue
  by_cases hn : number t r i = 0
  · rw [signValue, ite_eq_left hn] at he
    rw [ite_eq_left hn, zeros, ite_eq_left he.symm]
    exact all_bit hs
  rw [signValue, ite_eq_right hn] at he
  rw [ite_eq_right hn]
  split
  · next h =>
      rw [read_column true hcol]
      exact (plane_iff hcol _).mpr ⟨hs, by simpa [h] using! he⟩
  next h =>
    rw [read_column false hcol]
    exact (plane_iff hcol _).mpr ⟨hs, by simpa [h] using! he⟩

end ConductorDescent.Plane
