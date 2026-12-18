module

public import ConductorDescent.NineMotion.Middle.Population
import Mathlib.Tactic.Positivity

/-!
# Products by short unsigned multipliers

A bit of a multiplier either admits the whole signed column
or sets it to zero. Add these contributions with the appropriate
powers of two. Only the input column must fit a signed field.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Lanes

variable {n w k : ℕ} {f g : ℕ → ℤ}

/-- At step j, multiply each signed entry by the low j bits of its unsigned multiplier. -/
@[expose] def scale (n w : ℕ) (x : ℤ) (y : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => scale n w x y j + (2:ℤ)^j * gated n w ((y >>> j) &&& stripe n w) x

private theorem split (a j : ℕ) :
    a % 2^(j+1) = a % 2^j + if a.testBit j then 2^j else 0 := by
  have e := Nat.mod_add_div a (2^j)
  have h := Nat.mod_add_div (a / 2^j) 2
  have hd := Nat.mod_lt a (Nat.two_pow_pos j)
  have ha : a = a%2^j + 2^j*(a / 2^j % 2) + (2^(j+1))*(a / 2^j / 2) := by
    rw [pow_succ,mul_assoc,add_assoc,← mul_add,h,e]
  have hl : a%2^j + 2^j*(a / 2^j % 2) < 2^(j+1) := by
    rw [pow_succ]
    have ht := Nat.mod_lt (a/2^j) (by decide : 0 < 2)
    have : a/2^j%2 = 0 ∨ a/2^j%2 = 1 := by omega
    rcases this with h|h <;> rw [h] <;> simp <;> omega
  conv_lhs => lhs; rw [ha]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,Nat.testBit_eq_decide_div_mod_eq]
  have ht := Nat.mod_lt (a/2^j) (by decide : 0 < 2)
  have : a/2^j%2 = 0 ∨ a/2^j%2 = 1 := by omega
  rcases this with h|h <;> simp [h]

private theorem truncated (hw : 0 < w) (hf : room n w f) (hg : fits n w g) (hk : k ≤ w) :
    scale n w (word n w f) (word n w g).toNat k =
      word n w (fun i => f i * ((g i).toNat % 2^k : ℕ)) := by
  induction k with
  | zero => simp [scale,word]
  | succ j ih =>
    let p := fun i => (g i).toNat.testBit j
    have hx (i) (hi : i < n) :
        ((word n w g).toNat >>> j).testBit (i*w) = p i := by
      rw [Nat.testBit_shiftRight,Nat.add_comm,bit hg hi hk]
    rw [scale,ih (by omega),gated_word hw hf (select_flag (p := p) hw _ hx),times,plus]
    apply word_congr
    intro i _
    rw [split,Nat.cast_add,mul_add]
    unfold p
    split <;> simp [mul_comm]

theorem scale_word (hw : 0 < w) (hf : room n w f) (hg : fits n k g) (hk : k ≤ w) :
    scale n w (word n w f) (word n w g).toNat k =
      word n w (fun i => f i * g i) := by
  have hh : fits n w g := fun i hi => ⟨(hg i hi).1,
    (hg i hi).2.trans_le (pow_le_pow_right₀ (by decide) hk)⟩
  rw [truncated hw hf hh hk]
  apply word_congr
  intro i hi
  have he := hg i hi
  have ht : (g i).toNat < 2^k := (Int.toNat_lt he.1).mpr (by simpa using he.2)
  rw [Nat.mod_eq_of_lt ht,Int.toNat_of_nonneg he.1]

end ConductorDescent.NineMotion.Middle.Lanes
