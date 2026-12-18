module

public import ConductorDescent.Applications.UnequalVector
public import ConductorDescent.Applications.UnequalFields
public import ConductorDescent.Applications.TwinEnergy

/-!
# The coefficients of the affine system

A coefficient is the difference of two shifted incidence
bits. The affine term is given by three norms.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples
open Twin (active_size)

/-- Coefficient of site i at signed lag t. -/
@[expose]
def entry (A X : Part) (t i : ZMod 29) := ink A (i - t) - ink X (i + t)

variable {p n j i w t : ℕ} {A X Z : ℕ → ℕ}

private theorem indicator (A : ℕ → ℕ) (p i : ℕ) :
    ink (read A p) i = if (A (i % 29)).testBit p then 1 else 0 := by
  simp only [ink, mem_read, ZMod.val_natCast]

theorem factor_value (A X : ℕ → ℕ) (p i : ℕ) (ht : t ≤ 29) :
    value ((factor A X t i).testBit p) false ((moved X t i).testBit p) =
      entry (read A p) (read X p) t i := by
  rw [entry, show (i : ZMod 29) - t = ↑(i + (29 - t) : ℕ) by
    rw [Nat.cast_add, Nat.cast_sub ht, ZMod.natCast_self, zero_sub, sub_eq_add_neg],
    ← Nat.cast_add, indicator, indicator, factor, Nat.testBit_xor]
  exact (by decide : ∀ u v : Bool, value (u ^^ v) false v =
    (if u then 1 else 0) - if v then 1 else 0) _ _

theorem lag_low (hp : p < w) (hj : j < 19) (ht : t ≤ 29)
    (hf : (read (outside w A Z) p).card = 19) :
    coeff w p j (lag w n A X Z t) =
      entry (read Z p) (read A p) t (site (outside w A Z) p 19 j) := by
  have he := field_bound hp (show j < 19 + n by omega)
  have hc := (active_size _ _).trans hf
  rw [coeff, lag, Lanes.atBit, low_field hp hj hc, low_field hp hj hc,
    Nat.testBit_shiftLeft, decide_eq_false he.not_ge, Bool.false_and, factor_value _ _ _ _ ht]
  rfl

theorem lag_mid (hp : p < w) (hj : j < n) (ht : t ≤ 29)
    (hg : (read (outside w A X) p).card = n) :
    coeff w p (19 + j) (lag w n A X Z t) =
      entry (read A p) (read X p) t (site (outside w A X) p n j) := by
  have he := field_bound hp (show 19 + j < 19 + n by omega)
  have hc := (active_size _ _).trans hg
  rw [coeff, lag, Lanes.atBit, mid_field hp hj hc, mid_field hp hj hc,
    Nat.testBit_shiftLeft, decide_eq_false he.not_ge, Bool.false_and, factor_value _ _ _ _ ht]
  rfl

theorem lag_end (A X Z : ℕ → ℕ) (p w n t : ℕ) :
    coeff w p (19 + n) (lag w n A X Z t) =
      -(Twin.norm (ink (read A p)) t + Twin.norm (ink (read A p)) t +
        Twin.norm (ink (read X p)) t + Twin.norm (ink (read Z p)) t) := by
  rw [coeff, lag, Lanes.atBit, end_field, end_field, Nat.testBit_shiftLeft,
    Nat.mul_comm w (19 + n), decide_eq_true (Nat.le_add_right _ _), Bool.true_and,
    Nat.add_sub_cancel_left, ← Lanes.atBit, rhs, at_minus, at_plus, at_plus, at_plus,
    Twin.of_energy (fun _ hi => Twin.marked A p hi),
    Twin.of_energy (fun _ hi => Twin.marked X p hi),
    Twin.of_energy (fun _ hi => Twin.marked Z p hi)]

end ConductorDescent.Unequal
