module

public import ConductorDescent.NineMotion.Middle.Residues

/-!
# Parallel evaluation at the time characters

Give each remaining profile a field of sixty-four bits.
The transform is linear in the time entries. The bound
below allows products by small scalars before reduction.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Lanes Finset

/-- For values below 2^64, pack the values of f in list order, one per field. -/
@[expose] def vector (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => f x + (vector f xs <<< 64)

theorem vector_word (f : ℕ → ℕ) (xs : List ℕ) :
    (vector f xs : ℤ) = word xs.length 64 (fun i => f (xs.getD i 0)) := by
  induction xs with
  | nil =>
    rw [word,List.length_nil,range_zero,sum_empty]
    rfl
  | cons x xs ih =>
    change ((f x + (vector f xs <<< 64) : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq,mul_comm,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,ih,times,word,word,List.length_cons,sum_range_succ',add_comm]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,
      Nat.zero_mul,pow_zero,one_mul,List.getElem?_cons_succ,Nat.succ_mul,pow_add,mul_assoc]

/-- Coordinate t modulo p for the listed profiles, packed in parallel. -/
@[expose] def item (xs : List ℕ) (p t : ℕ) := OddCatalog.small
  (fun j => vector (fun c => field p c j) xs) t

/-- Evaluate character j on every packed profile with modulus p and base w. -/
@[expose] def batch (xs : List ℕ) (p w j : ℕ) := OddCatalog.small
  (fun k => probe p w k (item xs p)) j

/-- Evaluate the same character on profile i alone. -/
@[expose] def single (xs : List ℕ) (p w j i : ℕ) : ℤ :=
  probe p w j (field p (xs.getD i 0))

theorem batch_word (xs : List ℕ) (p w j : ℕ) :
    (batch xs p w j : ℤ) = word xs.length 64 (single xs p w j) := by
  rw [batch,OddCatalog.small_eq,probe,Rows.tally_sum]
  simp only [Nat.cast_mul,item,OddCatalog.small_eq,vector_word]
  conv_lhs =>
    enter [2,t]
    rw [mul_comm]
  simp only [times,total]
  refine word_congr fun i _ => ?_
  rw [single,probe,Rows.tally_sum]
  exact sum_congr rfl fun _ _ => by rw [Nat.cast_mul,mul_comm]

private theorem bound (p w j c : ℕ) (hp : 0 < p) :
    (probe p w j (field p c) : ℤ) ≤ 29 * (64+(p-15:ℕ) : ℤ) * p := by
  rw [probe,Rows.tally_sum,mul_assoc]
  calc
    _ ≤ ∑ _ ∈ range 29, (64+(p-15:ℕ) : ℤ)*p := by
      refine sum_le_sum fun t _ => ?_
      rw [Nat.cast_mul]
      exact mul_le_mul (by exact_mod_cast (field_lt p c t).le)
        (by exact_mod_cast (scale_lt hp w _).le) (by positivity) (by positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

theorem small_bound (xs : List ℕ) (j i : ℕ) :
    0 ≤ single xs 59 3 j i ∧ single xs 59 3 j i ≤ 185000 := by
  exact ⟨Int.natCast_nonneg _,(bound 59 3 j _ (by decide)).trans (by decide)⟩

theorem large_fit (xs : List ℕ) (j : ℕ) : fits xs.length 64 (single xs 233 2 j) := by
  intro i _
  exact ⟨Int.natCast_nonneg _,(bound 233 2 j _ (by decide)).trans_lt (by decide)⟩

end ConductorDescent.NineMotion.Middle.Square
