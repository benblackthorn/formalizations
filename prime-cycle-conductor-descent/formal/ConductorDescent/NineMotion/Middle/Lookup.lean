module

public import ConductorDescent.NineMotion.Middle.Squares
public import ConductorDescent.NineMotion.Middle.Residues

/-!
# Reading the square table

Start each sixty-four-bit field with a copy of the same
table. Bit k of the residue decides whether to look
2^k positions further into the table. The last step asks
only for the low bit.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Lanes

/-- With k ≤ 6, use the low k bits of each residue to bring the indicated
square-table bit to the low bit of its field. -/
@[expose] def lookup (n x : ℕ) : ℕ → ℕ
  | 0 => table59 * stripe n 64
  | k+1 =>
    let y := lookup n x k
    y ^^^ Lanes.mask 64 (marks n x k) (y ^^^ (y >>> 2^k))

variable {i n t k : ℕ} {f : ℕ → ℤ}

private theorem fill {p : ℕ → Bool} {z : ℕ} (hz : (z : ℤ) = word n 64 (flag p))
    (hi : i < n) (ht : t < 64) :
    (z * ((1 <<< 64)-1)).testBit (i*64+t) = p i := by
  let g := fun j => (↑(2^64-1 : ℕ) : ℤ) * flag p j
  have hf : fits n 64 g := by
    intro j _
    unfold g flag
    split <;> decide
  have he : z * ((1 <<< 64)-1) = (word n 64 g).toNat := by
    unfold g
    rw [← times,← hz,← Nat.cast_mul,Int.toNat_natCast,mul_comm,Nat.shiftLeft_eq,one_mul]
  rw [he,bit hf hi ht]
  unfold g flag
  cases hx : p i
  · simp
  simp only [ite_true,mul_one,Int.toNat_natCast,Nat.testBit_two_pow_sub_one,decide_eq_true ht]

private theorem broadcast (hi : i < n) (ht : t < 64) :
    (table59 * stripe n 64).testBit (i*64+t) = table59.testBit t := by
  have hf : fits n 64 (fun _ => (table59 : ℤ)*1) := fun _ _ => by dsimp only; decide
  have he := bit hf hi ht
  rw [← times,← stripe_word _ (by decide),← Nat.cast_mul,Int.toNat_natCast,
    mul_one,Int.toNat_natCast] at he
  exact he

private theorem choose_bit (a b c : Bool) :
    (a ^^ (c && (a ^^ b))) = if c then b else a := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem shift (hf : fits n 64 f) (hi : i < n)
    (hk : k ≤ 6) (ht : t+2^k ≤ 64) :
    (lookup n (word n 64 f).toNat k).testBit (i*64+t) =
      table59.testBit (t + (f i).toNat % 2^k) := by
  induction k generalizing t with
  | zero =>
    rw [lookup,broadcast hi (by omega),pow_zero,Nat.mod_one,Nat.add_zero]
  | succ k ih =>
    have := Nat.two_pow_pos k
    rw [pow_succ] at ht
    rw [lookup]
    dsimp only
    rw [Lanes.mask,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,
      fill (mark_word hf (by omega)) hi (by omega),choose_bit,Nat.testBit_shiftRight,
      show 2^k+(i*64+t)=i*64+(t+2^k) by omega,
      ih (by omega) (by omega) (t := t+2^k),ih (by omega) (by omega) (t := t),Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    have hh : (f i).toNat / 2^k % 2 = 0 ∨ (f i).toNat / 2^k % 2 = 1 := by omega
    rcases hh with he|he <;> simp [he]
    congr 1
    omega

theorem lookup_bit (hf : ∀ i < n, 0 ≤ f i ∧ f i < 64) (hi : i < n) :
    (lookup n (word n 64 f).toNat 6).testBit (i*64) = table59.testBit (f i).toNat := by
  have h := shift (six_bits hf) hi (t := 0) le_rfl (by decide : 0+2^6 ≤ 64)
  have := hf i hi
  rwa [Nat.add_zero,Nat.zero_add,Nat.mod_eq_of_lt (by omega : (f i).toNat < 2^6)] at h

end ConductorDescent.NineMotion.Middle.Square
