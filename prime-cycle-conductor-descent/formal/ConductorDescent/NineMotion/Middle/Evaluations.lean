module

public import ConductorDescent.NineMotion.Middle.Discriminant
public import ConductorDescent.NineMotion.Middle.Remainder

/-!
# Integer evaluations of the stored profiles

Adding p−15 to a stored coefficient removes the offset
of fifteen in the residue ring. The same formula works
at either of the two primes.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Lanes Pentagon.Binary Finset Pairs

/-- Powers at the time characters. -/
@[expose] def scale (p w i : ℕ) := OddCatalog.small (fun k => w^k % p) i

/-- Integer sum for evaluation at the jth power of w modulo p. -/
@[expose] def probe (p w j : ℕ) (f : ℕ → ℕ) :=
  Rows.tally (fun t => f t * scale p w (j*t%29)) 29

/-- Read time t in the six-bit encoding and cancel the offset modulo p. -/
@[expose] def field (p c t : ℕ) := piece (c % 2^174) (t*6) 6 + (p-15)

variable {p w j : ℕ} {U V : Mask}

theorem scale_lt (hp : 0 < p) (w i : ℕ) : scale p w i < p := by
  rw [scale,OddCatalog.small_eq]
  exact Nat.mod_lt _ hp

theorem field_lt (p c t : ℕ) : field p c t < 64+(p-15) := by
  exact Nat.add_lt_add_right (piece_lt _ _ _) _

theorem tally_cast (p : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (Rows.tally f n : ZMod p) = ∑ t ∈ range n, (f t : ZMod p) := by
  induction n with
  | zero => simp [Rows.tally]
  | succ n ih => rw [Rows.tally,Nat.cast_add,sum_range_succ,ih]

theorem probe_eq {f : ℕ → ℕ} {g : Weights}
    (he : ∀ t < 29, (f t : ZMod p) = (g t : ZMod p)) (w j : ℕ) :
    (probe p w j f : ZMod p) = value w j g := by
  rw [probe,tally_cast,OddCatalog.sum_sites,value]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.cast_mul,he _ t.val_lt,scale,OddCatalog.small_eq,ZMod.natCast_mod,
    Nat.cast_pow,phase,ZMod.natCast_zmod_val,ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]

theorem read_size (h : allowed U.card V.card) : (Rows.code U V >>> 174) = U.card := by
  rw [Rows.code]
  exact divide (short (by decide) (Rows.valid_shifted h)) _

theorem read_time (h : allowed U.card V.card) {t : ℕ} (ht : t < 29) :
    (piece (Rows.code U V % 2^174) (t*6) 6 : ℤ) = score U V t + 15 := by
  have hf := Rows.valid_shifted h
  rw [Rows.code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (short (by decide) hf),
    Lanes.read hf (by decide) ht,Int.toNat_of_nonneg (hf _ ht).1]
  rfl

theorem value_score (hp : 15 ≤ p) (h : allowed U.card V.card) (w j : ℕ) :
    (probe p w j (field p (Rows.code U V)) : ZMod p) = value w j (score U V) := by
  apply probe_eq
  intro t ht
  have hh := congrArg (Int.cast (R := ZMod p)) (read_time h ht)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_ofNat] at hh
  rw [field,Nat.cast_add,Nat.cast_sub hp,Nat.cast_ofNat,ZMod.natCast_self,hh]
  simp

end ConductorDescent.NineMotion.Middle.Square
