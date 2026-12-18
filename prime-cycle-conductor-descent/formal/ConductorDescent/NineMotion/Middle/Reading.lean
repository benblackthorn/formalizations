module

public import ConductorDescent.NineMotion.Middle.Lanes
import Mathlib.Tactic.Positivity

/-!
# Reading and selecting entries

A mask uses just the low bit of each field. Multiplying it by
2^w − 1 copies a selected bit through all w positions.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Lanes

open Pentagon.Binary

variable {n w i j : ℕ} {f g : ℕ → ℤ} {p : ℕ → Bool}

/-- The integer indicator of the predicate at position i. -/
@[expose] def flag (p : ℕ → Bool) (i : ℕ) : ℤ := if p i then 1 else 0

theorem flag_fits (p : ℕ → Bool) (n : ℕ) (hw : 0 < w) : fits n w (flag p) := by
  intro i _
  have h : (1 : ℤ) < 2^w := one_lt_pow₀ (by decide) (by omega)
  rw [flag]
  split <;> omega

theorem alone (hw : 0 < w) (hi : i < n) (hj : j < w) :
    (stripe n w).testBit (i*w+j) = decide (j = 0) := by
  have hl : fits n w (fun _ => 1) := flag_fits (fun _ => true) n hw
  have he := bit hl hi hj
  rw [← stripe_word n hw, Int.toNat_natCast] at he
  rw [he]
  change (2^0 : ℕ).testBit j = _
  rw [Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact eq_comm

theorem one (hw : 0 < w) (hi : i < n) : (stripe n w).testBit (i*w) = true := by
  exact alone hw hi (show 0 < w from hw)

theorem short (hw : 0 < w) (hf : fits n w f) : (word n w f).toNat < 2^(n*w) := by
  rw [as_pack hf,Int.toNat_natCast]
  apply pack_lt hw
  intro j hj
  exact (Int.toNat_lt (hf j hj).1).mpr (by simpa using (hf j hj).2)

theorem ext (hw : 0 < w) {x y : ℕ} (hx : x < 2^(n*w)) (hy : y < 2^(n*w))
    (he : ∀ i < n, ∀ j < w, x.testBit (i*w+j) = y.testBit (i*w+j)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n*w
  · have h := he (k/w) ((Nat.div_lt_iff_lt_mul hw).mpr hk) (k%w) (Nat.mod_lt _ hw)
    rwa [Nat.mul_comm (k/w), Nat.div_add_mod] at h
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hk)
  rw [Nat.testBit_lt_two_pow (hx.trans_le hl),Nat.testBit_lt_two_pow (hy.trans_le hl)]

theorem select_flag (hw : 0 < w) (x : ℕ) (hx : ∀ i < n, x.testBit (i*w) = p i) :
    ((x &&& stripe n w : ℕ) : ℤ) = word n w (flag p) := by
  have hf := flag_fits p n hw
  have hn : stripe n w < 2^(n*w) := by
    rw [stripe_pack _ hw]
    exact pack_lt hw (fun _ _ => Nat.one_lt_two_pow (by omega))
  suffices x &&& stripe n w = (word n w (flag p)).toNat by
    rw [this,Int.toNat_of_nonneg (natural hf)]
  apply ext hw (Nat.and_le_right.trans_lt hn) (short hw hf)
  intro i hi j hj
  rw [Nat.testBit_and, alone hw hi hj, bit hf hi hj, flag]
  by_cases he : j = 0
  · subst j
    rw [Nat.add_zero,hx i hi]
    cases p i <;> decide
  rw [decide_eq_false he,Bool.and_false]
  symm
  apply Nat.testBit_lt_two_pow
  have := Nat.one_lt_two_pow (show j ≠ 0 from he)
  split <;> simp
  omega

private theorem fill (p : ℕ → Bool) (n : ℕ) (hw : 0 < w) :
    fits n w (fun i => ((2:ℤ)^w - 1) * flag p i) := by
  intro i _
  have h : (1 : ℤ) < 2^w := one_lt_pow₀ (by decide) (by omega)
  simp only [flag]
  split <;> simp
  omega

/-- Keep the w-bit fields of x selected by the low bits of z. -/
@[expose] def mask (w z x : ℕ) : ℕ := (z * ((1 <<< w)-1)) &&& x

theorem select (hw : 0 < w) (z : ℕ) (hz : (z : ℤ) = word n w (flag p)) (hf : fits n w f) :
    (mask w z (word n w f).toNat : ℤ) = word n w (fun i => if p i then f i else 0) := by
  let g := fun i => ((2:ℤ)^w - 1) * flag p i
  have h : z * ((1 <<< w)-1) = (word n w g).toNat := by
    unfold g
    rw [← times,← hz,mul_comm,Nat.shiftLeft_eq,one_mul]
    have h1 : (2:ℤ)^w - 1 = ↑((2:ℕ)^w - 1) := by
      rw [Nat.cast_sub (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rw [h1,← Nat.cast_mul,Int.toNat_natCast]
  have ht : fits n w (fun i => if p i then f i else 0) := by
    intro i hi
    dsimp only
    split
    · exact hf i hi
    exact ⟨le_rfl,by positivity⟩
  suffices mask w z (word n w f).toNat =
      (word n w (fun i => if p i then f i else 0)).toNat by
    rw [this,Int.toNat_of_nonneg (natural ht)]
  rw [mask,h]
  apply ext hw (Nat.and_le_right.trans_lt (short hw hf)) (short hw ht)
  intro i hi j hj
  rw [Nat.testBit_and,bit (fill p n hw) hi hj,bit hf hi hj,bit ht hi hj,flag]
  split
  · have h1 : (2:ℤ)^w - 1 = ↑((2:ℕ)^w - 1) := by
      rw [Nat.cast_sub (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rw [mul_one,h1,Int.toNat_natCast, Nat.testBit_two_pow_sub_one,decide_eq_true hj,Bool.true_and]
  simp

end ConductorDescent.NineMotion.Middle.Lanes
