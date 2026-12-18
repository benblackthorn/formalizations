module

public import ConductorDescent.NineMotion.Middle.Slices
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting flags

Each occupied field contributes one modulo 2^w−1, regardless
of its position. Using fewer than 2^w−1 fields makes this
residue the ordinary number of occupied fields.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Lanes

open Finset Pentagon.Binary

/-- Number of set low bits, reduced modulo 2^w − 1. -/
@[expose] def count (n w z : ℕ) := (z &&& stripe n w) % ((1 <<< w)-1)

variable {n w x : ℕ}

private theorem collapse (f : ℕ → ℕ) (n w : ℕ) :
    pack w f n ≡ ∑ i ∈ range n, f i [MOD 2^w - 1] := by
  have h : 2^w ≡ 1 [MOD 2^w - 1] := by
    rw [Nat.ModEq]
    conv_lhs => lhs; rw [← Nat.sub_add_cancel (Nat.two_pow_pos w)]
    exact Nat.add_mod_left _ _
  induction n with
  | zero => simp [pack,Nat.ModEq]
  | succ n ih =>
    rw [pack,sum_range_succ,Nat.mul_comm n,pow_mul]
    have he := (h.pow n).mul_right (f n)
    rw [one_pow,one_mul] at he
    exact ih.add he

theorem number (hw : 0 < w) (hn : n < 2^w - 1)
    (p : ℕ → Prop) [DecidablePred p] (hx : ∀ i < n, x.testBit (i*w) = true ↔ p i) :
    count n w x = ((range n).filter p).card := by
  have hz : x &&& stripe n w = pack w (fun i => if p i then 1 else 0) n := by
    apply Int.natCast_inj.mp
    have hc (i) (hi : i < n) : x.testBit (i*w) = decide (p i) := by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,hx i hi]
    rw [select_flag (p := fun i => decide (p i)) hw x hc,
      as_pack (flag_fits _ _ hw)]
    simp only [flag,decide_eq_true_eq]
    congr 1
    apply pack_congr
    intro j _
    split <;> rfl
  have hs : ((range n).filter p).card < 2^w - 1 :=
    (card_filter_le _ _).trans_lt (by rwa [card_range])
  rw [count,hz,Nat.shiftLeft_eq,one_mul,collapse,← card_filter,Nat.mod_eq_of_lt hs]

end ConductorDescent.NineMotion.Middle.Lanes
