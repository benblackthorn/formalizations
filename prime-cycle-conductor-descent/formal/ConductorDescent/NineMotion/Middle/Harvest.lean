module

public import ConductorDescent.NineMotion.Middle.Survive
public import ConductorDescent.NineMotion.Middle.Remainder

/-!
# From the nonempty comparisons to the remaining profiles

Split each nonempty column in halves until the indicated
bit is located. Undo the column permutation before removing
the first row.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

open Pairs

/-- List the set bits in a word of width 2^k, numbering from b. -/
@[expose] def addresses (x b : ℕ) : ℕ → List ℕ
  | 0 => if x = 0 then [] else [b]
  | k+1 =>
    if x = 0 then [] else
      addresses (x % 2^(2^k)) b k ++ addresses (x >>> 2^k) (b+2^k) k

theorem included {x a n : ℕ} (ha : a < 2^n) (hx : x.testBit a = true) (b : ℕ) :
    b+a ∈ addresses x b n := by
  induction n generalizing x a b with
  | zero =>
    have hz : a = 0 := by omega
    have hn : x ≠ 0 := by intro he; simp [he] at hx
    simp [addresses,hn,hz]
  | succ n ih =>
    have hn : x ≠ 0 := by intro he; simp [he] at hx
    rw [addresses,ite_eq_right hn,List.mem_append]
    by_cases hl : a < 2^n
    · exact Or.inl (ih hl (by rw [Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and,hx]) _)
    rw [pow_succ] at ha
    have hb : 2^n + (a-2^n) = a := by omega
    apply Or.inr
    rw [show b+a=b+2^n+(a-2^n) by omega]
    exact ih (by omega) (by rw [Nat.testBit_shiftRight,hb,hx]) _

/-- Read off the remaining profiles at all flagged partner positions. -/
@[expose] def residuals (i : ℕ) := (choices i).flatMap fun z =>
  (addresses (passed i z) 0 16).map fun p => remainder i z (source p)

theorem contains {i r : ℕ} {d : Site} {T U V : Mask} (h : sorted i)
    (hm : Match i r d T U V) : code U V ∈ residuals i := by
  obtain ⟨a,ha,rfl⟩ := h.cover hm.seed_lt hm.five hm.apart
  have hs : a < 54000 := by unfold length at ha; split at ha <;> omega
  have hp : position a < 2^16 := by unfold position; omega
  have hh := included hp (passed_bit h ha hm) 0
  rw [Nat.zero_add] at hh
  exact List.mem_flatMap.mpr ⟨_,hm.mem_choices,List.mem_map.mpr
    ⟨_,hh,by rw [inverse hs,remove_first h ha hm]⟩⟩

end ConductorDescent.NineMotion.Middle.Rows
