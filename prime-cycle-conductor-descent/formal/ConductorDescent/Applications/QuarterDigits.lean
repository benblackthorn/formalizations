module

public import ConductorDescent.Applications.PentagonSlices

/-!
# Addressing compact quarter receipts

Store the admissible pairs in consecutive blocks of 8192
bits. The verification checks the whole reconstructed integer.
Later tests read the single block containing an address.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Binary

/-- The integer formed by the successive blocks. -/
@[expose]
def expand (w : ℕ) (cs : List ℕ) := cs.foldr (fun c t => c%2^w + (t <<< w)) 0

private theorem field (w : ℕ) (cs : List ℕ) (i : ℕ) :
    piece (expand w cs) (w*i) w = cs.getD i 0 % 2^w := by
  induction cs generalizing i with
  | nil => simp [expand, piece]
  | cons c cs ih =>
    have he : expand w (c::cs) = c%2^w + 2^w * expand w cs := by
      simp only [expand, List.foldr_cons, Nat.shiftLeft_eq, Nat.mul_comm (2^w)]
    have hc : c%2^w < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [he]
    cases i with
    | zero => rw [Nat.mul_zero, first_field hc, List.getD_cons_zero]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm _ w, later hc, ih, List.getD_cons_succ]

theorem lookup {w : ℕ} (hw : 0 < w) (cs : List ℕ) (z : ℕ) :
    (expand w cs).testBit z = (cs.getD (z/w) 0).testBit (z%w) := by
  have hh := congrArg (fun x => x.testBit (z%w)) (field w cs (z/w))
  have hz : z%w < w := Nat.mod_lt _ hw
  simp only [piece, Nat.testBit_mod_two_pow, decide_eq_true hz, Bool.true_and,
    Nat.testBit_shiftRight, Nat.div_add_mod] at hh
  exact hh

end ConductorDescent.Pentagon.Quarter
