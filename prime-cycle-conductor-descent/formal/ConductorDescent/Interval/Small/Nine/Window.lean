module

public import ConductorDescent.Support.NatOps
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Reading one base-2⁵⁸ digit of a product
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Finset

/-- The masks put every desired product in position 80. -/
@[expose]
def dot (v p : ℕ) :=
  dsimp% only [NatOps.mul, NatOps.shr, NatOps.mod]
    ((v * p) >>> 4640) % 288230376151711744

/-- The base is large enough to accommodate every term below the chosen
digit even if each such term is placed in the immediately preceding digit. -/
@[expose]
def radix : ℕ := 2 ^ 58

/-- Accounting for the selected coefficient and the total charge below it. -/
@[expose]
def Window (v x w : ℕ) : Prop :=
  x ≤ w ∧ ∃ l h : ℕ, l ≤ w * radix ^ 79 ∧ v = l + (x + h * radix) * radix ^ 80

namespace Window

variable {a b x y w u v p : ℕ}

theorem zero : Window 0 0 0 :=
  ⟨le_rfl, 0, 0, by simp, by simp⟩

theorem add (ha : Window a x w) (hb : Window b y u) :
    Window (a + b) (x + y) (w + u) := by
  obtain ⟨hx,l,h,lo,rfl⟩ := ha
  obtain ⟨hy,r,k,ro,rfl⟩ := hb
  refine ⟨Nat.add_le_add hx hy, l + r, h + k, ?_, ?_⟩
  · rw [Nat.add_mul]
    exact Nat.add_le_add lo ro
  ring

theorem scale (c : ℕ) (h : Window a x w) : Window (c * a) (c * x) (c * w) := by
  obtain ⟨hx,l,r,lo,rfl⟩ := h
  refine ⟨Nat.mul_le_mul_left _ hx, c * l, c * r, ?_, ?_⟩
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ lo
  ring

theorem sum {ι : Type} (s : Finset ι) (f g w : ι → ℕ)
    (h : ∀ i, Window (f i) (g i) (w i)) :
    Window (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem shift (v s t : ℕ) (eq : s = 58 * t) : (v >>> s) = v / radix ^ t := by
  rw [Nat.shiftRight_eq_div_pow, eq, pow_mul, radix]

theorem read (h : Window (v * p) x w) (small : w < radix) : dot v p = x := by
  obtain ⟨hx,l,k,lo,eq⟩ := h
  have base : 0 < radix := by decide
  have bound : l < radix ^ 80 := by
    have e : radix ^ 80 = radix * radix ^ 79 := pow_succ' radix 79
    rw [e]
    exact lo.trans_lt (Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos base))
  change ((v * p) >>> 4640) % radix = x
  rw [shift _ 4640 80 rfl, eq,
    Nat.mul_comm _ (radix ^ 80), Nat.add_mul_div_left _ _ (Nat.pow_pos base),
    Nat.div_eq_of_lt bound, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt
      (hx.trans_lt small)]

end Window

end ConductorDescent.Interval.Small.NineSites
