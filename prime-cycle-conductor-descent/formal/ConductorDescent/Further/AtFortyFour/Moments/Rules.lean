module

public import ConductorDescent.Further.AtFortyFour.Moments.SignedTime
public import ConductorDescent.Further.AtFortyFour.Moments.CycleDigits
import ConductorDescent.Further.AtFortyFour.Packet

/-!
# Equations on the second ternary digit

All sums run over the physical sites. Only the size of the zero
row packet needs the extra site at the mark.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Finset

/-- A ternary digit at each of the 44 sites in fibre coordinates. -/
abbrev Board := Site → ZMod 3

/-- Translate both coordinates of a site by the given lag using the selected fibre group law. -/
@[expose]
def slide (k : Bool) (x t : Site) : Site := (plus k x.1 t.1, x.2 + t.2)

/-- The borrow from the next digit when subtracting the first digit `b` from `a`. -/
@[expose]
def borrow (a b : ZMod 3) : ZMod 3 := if a.val < b.val then 1 else 0

/-- The second digit of the oriented exponent difference, including the first-digit borrow. -/
@[expose]
def newLag (k : Bool) (w h : Board) (t x : Site) : ZMod 3 :=
  h x - h (slide k x t) - borrow (w x) (w (slide k x t))

/-- Select the lag packet whose first-digit difference is one. -/
@[expose]
def picks (k : Bool) (w : Board) (t x : Site) : Prop :=
  w x - w (slide k x t) = 1

instance (k : Bool) (w : Board) (t x : Site) : Decidable (picks k w t x) :=
  inferInstanceAs (Decidable (_ - _ = (1 : ZMod 3)))

/-- The two row moments, the lag moments at first-digit difference one,
and the allowed signed sums. -/
structure Rules (k last : Bool) (w h : Board) : Prop where
  rows : ∀ b d, Power d →
    (∑ x, if w x = b then h x ^ d else 0) =
    goal last d ((if b = 0 then 1 else 0) + ∑ x, if w x = b then 1 else 0)
  lags : ∀ t d, Power d →
    (∑ x, if picks k w t x then newLag k w h t x ^ d else 0) =
    goal last d (∑ x, if picks k w t x then 1 else 0)
  signs : ∀ r, Signed.Character k r → ∀ b d, (d = 1 ∨ d = 2 ∧ last = false) →
    (∑ x, Signed.reduce (Signed.parity r x.1) *
      (if w x = b then h x ^ d else 0)) = 0

variable {n d : ℕ}

theorem next_diff (x y : ℕ) (hy : y < 3^(n+2)) :
    nextDigit (x + 3^(n+2) - y) =
      nextDigit x - nextDigit y - borrow (x : ZMod 3) (y : ZMod 3) := by
  let q := 3^(n+2)
  have dv : 9 ∣ q := pow_dvd_pow 3 (by omega : 2 ≤ n+2)
  have hq : q%9 = 0 := Nat.mod_eq_zero_of_dvd dv
  have h : (x + q - y)%9 = (x%9 + 9 - y%9)%9 := by
    change y < q at hy
    omega
  have all : ∀ i j : Fin 9, nextDigit (i.val + 9 - j.val) =
      nextDigit i.val - nextDigit j.val - borrow (i.val : ZMod 3) (j.val : ZMod 3) :=
    by decide +kernel
  have t := all ⟨x%9,Nat.mod_lt _ (by decide)⟩ ⟨y%9,Nat.mod_lt _ (by decide)⟩
  dsimp only at t
  rw [← next_mod (x + _ - _), h, next_mod, t, next_mod, next_mod, first_mod, first_mod]

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool}

/-- Read the first ternary digit of the higher row in the given coordinates. -/
@[expose]
def first (H : Higher 3 n G) (f : Chart k G) (x : Site) : ZMod 3 :=
  code H f x.1 x.2

/-- Read the second ternary digit of the higher row in the given coordinates. -/
@[expose]
def second (H : Higher 3 n G) (f : Chart k G) (x : Site) : ZMod 3 :=
  nextDigit (code H f x.1 x.2)

private theorem row_rule (H : Higher 3 n G) (f : Chart k G) (b : ZMod 3) (hd : Power d) :
    (∑ x, if first H f x = b then second H f x ^ d else 0) =
    goal (terminal n) d ((if b = 0 then 1 else 0) + ∑ x, if first H f x = b then 1 else 0) := by
  let e (x : Option Site) := x.elim 0 (fun i => (H.high (f.point i)).val)
  have hz : ∑ x, H.root ^ e x = 0 := by
    rw [Fintype.sum_option]
    change H.root ^ 0 + ∑ i, powerRow H.root H.high (f.point i) = 0
    rw [f.point.sum_comp]
    change H.root ^ 0 + rowSum (powerRow H.root H.high) = 0
    rw [H.pair.2.2, pow_zero, add_neg_cancel]
  have row := residue_sum H.prime H.primitive (dvd_pow_self 3 (Nat.succ_ne_zero n)) b e hz
  have eq := selected_goal H.primitive hd (fun x => (e x : ZMod 3) = b) e row
  rw [Fintype.sum_option, Fintype.sum_option] at eq
  have z : nextDigit 0 ^ d = 0 := by rcases hd with rfl|rfl <;> decide
  simp only [e, Option.elim_none, Option.elim_some, z, ite_self, zero_add,
    Nat.cast_zero, @eq_comm _ 0 b] at eq
  exact eq

private theorem lag_rule (H : Higher 3 n G) (f : Chart k G) (t : Site) (hd : Power d) :
    (∑ x, if picks k (first H f) t x then
      newLag k (first H f) (second H f) t x ^ d else 0) =
    goal (terminal n) d (∑ x, if picks k (first H f) t x then 1 else 0) := by
  let e (x : Site) :=
    (H.high (f.point x)).val + 3^(n+2) - (H.high (f.point (slide k x t))).val
  have hz : ∑ x, (if picks k (first H f) t x then H.root ^ e x else 0) = 0 := by
    have h := packet H (dvd_pow_self 3 (Nat.succ_ne_zero n)) (1 : ZMod 3)
      ((active_iff _).mpr (by decide)) (f.lag t)
    rw [← Equiv.sum_comp f.point] at h
    refine Eq.trans (sum_congr rfl fun x _ => ?_) h
    have move : f.point x * f.lag t = f.point (slide k x t) := f.move _ _ _ _
    dsimp only [e]
    rw [move, power_difference H.primitive]
    rfl
  have eq := selected_goal H.primitive hd _ e hz
  refine Eq.trans (sum_congr rfl fun x _ => ?_) eq
  have he : nextDigit (e x) = newLag k (first H f) (second H f) t x := next_diff _ _
    (H.high (f.point (slide k x t))).isLt
  rw [he]

theorem rules (H : Higher 3 n G) (f : Chart k G) :
    Rules k (terminal n) (first H f) (second H f) where
  rows b _ hd := row_rule H f b hd
  lags t _ hd := lag_rule H f t hd
  signs r hr b d hd := by
    rw [Fintype.sum_prod_type]
    exact Signed.in_chart f H r hr b d (by
      simpa only [Signed.AllowedPower, terminal, decide_eq_false_iff_not] using hd)

end Lift

end ConductorDescent.FortyFour
