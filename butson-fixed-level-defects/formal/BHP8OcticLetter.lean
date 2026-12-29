module

public import BHP8OcticGrid
public import BHP8SixMoment

import BHC5FourierLetter
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/- Fast monomial generator on the displayed row/column order. -/
noncomputable section
namespace Butson.EightMoment.Exact
open Butson.EightGap.Spin.Digits.Six (table)
open Butson.FourierLetter (tone tone_add)
open scoped ComplexConjugate

/-- Power-basis vector for each exponent from zero through seven. -/
@[expose] def octant : ℕ → Quad
  | 0 => ⟨1,0,0,0⟩
  | 1 => ⟨0,1,0,0⟩
  | 2 => ⟨0,0,1,0⟩
  | 3 => ⟨0,0,0,1⟩
  | 4 => ⟨-1,0,0,0⟩
  | 5 => ⟨0,-1,0,0⟩
  | 6 => ⟨0,0,-1,0⟩
  | _ => ⟨0,0,0,-1⟩

/-- Rectangle exponent of the twisted seed, computed modulo eight. -/
@[expose] def charge (u : (ZMod 8)ˣ) (x y : Site) : ZMod 8 :=
  u.val * (table x.1 y.2 - table y.1 y.2 + table y.1 x.2 - table x.1 x.2)

/-- The twisted Berezin matrix encoded exactly with denominator six. -/
@[expose] def letter (u : (ZMod 8)ˣ) : Sheet :=
  ⟨6,by decide,fun x y => octant (charge u x y).val⟩

theorem fourth : root 8 ^ 4 = -1 := by
  have neq : root 8 ^ 4 ≠ 1 := fun e =>
    (by decide : ¬ 8 ∣ 4) (((primitive 8).pow_eq_one_iff_dvd 4).mp e)
  have zero : (root 8 ^ 4 - 1)*(root 8 ^ 4 + 1) = 0 := by
    rw [show (root 8 ^ 4 - 1)*(root 8 ^ 4 + 1) = root 8 ^ 8 - 1 by ring,
      (primitive 8).pow_eq_one,sub_self]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr neq))

theorem unit_norm : root 8 * conj (root 8) = 1 := by
  have a : H 2 3 = root 8 := by
    rw [at_entry]
    change root 8 ^ 1 = root 8
    rw [pow_one]
  have h := gram.flat 2 3
  rw [a] at h
  exact h

private theorem value_octant (m : ℕ) (hm : m < 8) :
    ev (root 8) (octant m) = root 8 ^ m := by
  have more (n : ℕ) : root 8 ^ (4+n) = -(root 8^n) := by
    rw [pow_add,fourth,neg_one_mul]
  have f : root 8 ^ 5 = -(root 8) := by simpa only [pow_one] using more 1
  have g : root 8 ^ 6 = -(root 8^2) := more 2
  have h : root 8 ^ 7 = -(root 8^3) := more 3
  have cases8 : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 := by omega
  rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [octant,ev,fourth,f,g,h]

private theorem twisted (u : (ZMod 8)ˣ) (i j : Fin 6) :
    H i j ^ u.val.val = tone (root 8) (u.val * table i j) := by
  have e (n : ℕ) :
      tone (root 8) (table i j) ^ n = tone (root 8) ((n : ZMod 8) * table i j) := by
    induction n with
    | zero => simp [tone]
    | succ n ih =>
      rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,tone_add (primitive 8)]
  change tone (root 8) (table i j) ^ u.val.val = _
  rw [e,ZMod.natCast_zmod_val]

private theorem reverse_tone (m : ZMod 8) :
    conj (tone (root 8) m) = tone (root 8) (-m) := by
  have e : tone (root 8) m * conj (tone (root 8) m) = 1 := by
    unfold tone
    rw [map_pow,← mul_pow,unit_norm,one_pow]
  have nz : tone (root 8) m ≠ 0 := by
    intro h
    rw [h,zero_mul] at e
    exact zero_ne_one e
  apply mul_left_cancel₀ nz
  rw [e,← tone_add (primitive 8),add_neg_cancel]
  simp [tone]

theorem unpack_letter (u : (ZMod 8)ˣ) : unpack (root 8) (letter u) = B u := by
  apply Matrix.ext
  intro x y
  change ev (root 8) (octant (charge u x y).val) / ((6 : ℕ) : ℂ) =
    (Fintype.card (Fin 6) : ℂ)⁻¹ *
      (H x.1 y.2 ^ u.val.val * conj (H y.1 y.2 ^ u.val.val) *
       H y.1 x.2 ^ u.val.val * conj (H x.1 x.2 ^ u.val.val))
  rw [Fintype.card_fin,value_octant _ (ZMod.val_lt _)]
  change tone (root 8) (charge u x y) / ((6 : ℕ) : ℂ) = _
  simp only [twisted,reverse_tone,← tone_add (primitive 8)]
  have h : charge u x y =
      u.val * table x.1 y.2 + -(u.val * table y.1 y.2) +
      u.val * table y.1 x.2 + -(u.val * table x.1 x.2) := by
    unfold charge
    ring
  rw [h,div_eq_mul_inv,mul_comm]

end Butson.EightMoment.Exact
