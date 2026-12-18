module

public import ConductorDescent.Census24.OddBitCondition
import Mathlib.Tactic.Ring

/-!
# One character test of the parity identity

Use a character with values in a finite residue ring. The sum
of its weights along a pentagon is zero. This identity alone
suffices for the comparison, with no order or primality test
on the auxiliary modulus.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

/-- Auxiliary modulus, fifth-root multiplier and label multiplier. -/
structure Parameters where
  /-- A modulus above fifty so the target sum has canonical residue fifty. -/
  p : ℕ
  /-- A fifth root weighting the projected digit so that the five weights sum to zero. -/
  z : ℕ
  /-- The qth root whose powers weight the pentagon labels. -/
  t : ℕ

namespace Parameters

variable (s : Parameters) {q : ℕ}

/-- The arithmetic hypotheses used by the character test. -/
@[expose]
def Good (q : ℕ) : Prop :=
  50 < s.p ∧ (s.z : ZMod s.p)^5 = 1 ∧ (s.t : ZMod s.p)^q = 1 ∧
    ∑ d : ZMod 5, (s.z : ZMod s.p)^d.val = 0

/-- The character of a full digit. -/
@[expose]
def chi (a : Digit q) : ZMod s.p :=
  (s.z : ZMod s.p)^(reduce q a).val * (s.t : ZMod s.p)^(label q a).val

theorem start : s.chi (0 : Digit q) = 1 := by
  simp [chi]

theorem read (hq : q.Coprime 5) [NeZero q] (d : ZMod 5) (x : ZMod q) :
    s.chi (pairDigit hq d x) = (s.z : ZMod s.p)^d.val * (s.t : ZMod s.p)^x.val := by
  rw [chi, pairDigit_reduce, pairDigit_label]

variable {s} [NeZero q]

theorem add (h : s.Good q) (a b : Digit q) :
    s.chi (a+b) = s.chi a * s.chi b := by
  have hh {n : ℕ} [NeZero n] (x : ZMod s.p) (hx : x^n = 1) (u v : ZMod n) :
      x^(u+v).val = x^u.val * x^v.val := by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]
  simp only [chi, map_add, hh _ h.2.1, hh _ h.2.2.1]
  ring

private theorem vanishes (hq : q.Coprime 5) (h : s.Good q) (f : ZMod q → ZMod s.p) :
    ∑ a : Digit q, f (label q a) * s.chi a = 0 := by
  let e := (ZMod.chineseRemainder hq.symm).symm.toEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sum_comm]
  refine sum_eq_zero fun x _ => ?_
  change ∑ d : ZMod 5, f (label q (pairDigit hq d x)) * s.chi (pairDigit hq d x) = 0
  simp only [read, pairDigit_label, ← mul_sum, ← sum_mul, h.2.2.2, zero_mul, mul_zero]

theorem pooled (hq : q.Coprime 5) (h : s.Good q) {u v : Word q}
    (hu : Complete u) (hv : Complete v) (hp : Pooled u v) :
    (∑ a, (norm u a : ZMod s.p) * s.chi a) + (∑ a, (norm v a : ZMod s.p) * s.chi a) = 24 := by
  let f := fun x => (norm u (pairDigit hq 0 x) : ZMod s.p) + norm v (pairDigit hq 0 x)
  let g := fun x => (24 : ZMod s.p) * (mark (pairDigit hq 0 x) : ZMod s.p)
  have he (a : Digit q) : (norm u a : ZMod s.p) + norm v a + g (label q a) =
      f (label q a) + 24 * (mark a : ZMod s.p) := by
    have ht := norm_pair hu hv hp a (pairDigit hq 0 (label q a))
      (label_eq.mpr (pairDigit_label hq _ _).symm)
    simpa only [f, g, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (Nat.cast (R := ZMod s.p)) ht
  have hh := sum_congr (s₁ := univ) rfl (fun a _ => congrArg (· * s.chi a) (he a))
  simp only [add_mul, sum_add_distrib, vanishes hq h f, vanishes hq h g,
    add_zero, zero_add] at hh
  rw [hh]
  simp [mark, start]

end Parameters
end Parity

end ConductorDescent.Census24.OddLabels
