module

public import ConductorDescent.SmallNorm.FiveColumns
public import ConductorDescent.SmallNorm.FiveAlphabet

/-!
# Descending a deficit past an additional large prime

A shortest nonempty ordinary column costs at least ten letters in
all. The shortage estimate leaves room only for a singleton compared
to at least twenty-eight letters. Its ordinary columns are singletons,
and the remaining comparison has two terms on the short side.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k r m : ℕ} {U V : Multiset ℂ}

namespace Comparison

variable (C : Comparison r m U V)

private theorem sizes (alphabet : FiveAlphabet m) (large : 11 ≤ r) (size : DeficitSize U V) :
    (C.F C.i).card = U.card ∧ ((C.H C.j).card = 0 ∨
      ((C.H C.j).card = 1 ∧ U.card = 1 ∧ 28 ≤ V.card ∧
        18 ≤ (C.H C.i).card ∧ (C.H C.i).card ≤ 20)) := by
  have many := C.many
  have pos := C.positive
  have short := C.left_le
  unfold DeficitSize at size
  have low := Nat.mul_le_mul_right (C.H C.j).card
    (show 9 ≤ (ordinary C.F).card by omega)
  have single (one : U.card = 1) := Nat.mul_le_mul_right (C.H C.j).card
    (show 10 ≤ (ordinary C.F).card by omega)
  have used := C.mass
  have limit : (C.F C.i + C.H C.j).card < 5 := by
    rw [Multiset.card_add]
    omega
  have cost := alphabet.cost C.lower.left C.lower.right limit C.lower.same C.lower.missing
  rw [Multiset.card_add] at cost
  by_cases one : U.card = 1
  · have := single one
    omega
  omega

private theorem same_ordinary (alphabet : FiveAlphabet m) (large : 11 ≤ r)
    (size : DeficitSize U V) (t : Fin r) (diff : t ≠ C.i) : C.H t = C.H C.j := by
  obtain ⟨full, widths⟩ := C.sizes alphabet large size
  have pair := C.left_pair t diff
  have empty : C.F t = 0 := Multiset.card_eq_zero.mp (by omega)
  have same := C.same t (mem_filter.mpr ⟨mem_univ _, empty⟩)
  symm
  apply (C.free t).exact _ same.symm
  rcases widths with w | ⟨w, one, _, low, _⟩
  · rw [Multiset.card_eq_zero.mp w]
    exact zero_le
  by_contra missing
  have cost := alphabet.cost (C.h C.j) (C.h t) (by omega) same.symm missing
  have := C.right_pair t diff
  unfold DeficitSize at size
  omega

theorem lower_size (alphabet : FiveAlphabet m) (large : 11 ≤ r)
    (size : DeficitSize U V) : DeficitSize (C.F C.i + C.H C.j) (C.H C.i) := by
  obtain ⟨full, widths⟩ := C.sizes alphabet large size
  have := C.mass
  unfold DeficitSize at *
  rw [Multiset.card_add]
  omega

theorem lift_shape (alphabet : FiveAlphabet m) (large : 11 ≤ r) (rp : r.Prime)
    (cop : r.Coprime m) (size : DeficitSize U V)
    (shape : DeficitShape (C.F C.i + C.H C.j) (C.H C.i)) : DeficitShape U V := by
  obtain ⟨full, widths⟩ := C.sizes alphabet large size
  obtain ⟨nd, one, cases⟩ := shape
  rw [Multiset.nodup_add] at nd
  refine ⟨C.left_nodup rp cop (by unfold DeficitSize at size; omega) nd.1, ?_, ?_⟩
  · apply columns_nodup rp (root_primitive r rp.ne_zero) cop C.right C.h
    intro t
    by_cases e : t = C.i
    · rwa [e]
    rw [C.same_ordinary alphabet large size t e]
    exact nd.2.1
  intro small
  rcases widths with w | h
  · have eq : V.card = (C.H C.i).card := by
      rw [column_weight C.right, sum_eq_single_of_mem C.i (mem_univ _)]
      intro t _ diff
      rw [C.same_ordinary alphabet large size t diff, w]
    rw [eq]
    exact cases (by rw [Multiset.card_add]; omega)
  exact .inr h.2.2.1

end Comparison

/-- In either small deficit the letters on both sides are distinct.
The gap in the singleton lengths rules out a minimal list of length 35. -/
theorem deficit_shape (alphabet : FiveAlphabet k) (h : Deficit k U V)
    (size : DeficitSize U V) : DeficitShape U V := by
  induction k using Nat.strong_induction_on generalizing U V with
  | ind k lower =>
    rcases alphabet.step with eq | ⟨r, m, eq, rp, large, cop, hm⟩
    · rw [eq] at h
      obtain ⟨C⟩ := compare_columns (by decide : Nat.Prime 7) (by decide : 0 < 5)
        (by decide) h (by unfold DeficitSize at size; omega)
      exact C.over_five size
    rw [eq] at h
    obtain ⟨C⟩ := compare_columns rp hm.pos cop h (by unfold DeficitSize at size; omega)
    have smaller : m < k := by
      rw [eq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right rp.one_lt hm.pos
    exact C.lift_shape hm large rp cop size
      (lower m smaller hm C.lower (C.lower_size hm large size))

end ConductorDescent.SmallNorm
