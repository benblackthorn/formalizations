module

public import Cyc22EraseLiveThreeContest

public section

/- Recover the sorted missing row pair from each of the two surviving
   singletons. Both denominators below are proved nonzero, not assumed. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Table of inverses modulo eleven extended by zero at zero. -/
@[expose] def inverse11 (x : Axis) : Axis :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | 3 => 4
  | 4 => 3
  | 5 => 9
  | 6 => 2
  | 7 => 8
  | 8 => 7
  | 9 => 5
  | _ => 10

theorem undo11 : ∀ x : Axis, x ≠ 0 → x * inverse11 x = 1 := by decide

/-- Choice of square root on the squares modulo eleven. -/
@[expose] def sqrt11 (x : Axis) : Axis :=
  match x.val with
  | 1 => 1
  | 3 => 5
  | 4 => 2
  | 5 => 4
  | 9 => 3
  | _ => 0

/-- Ordered root candidates from a prescribed sum and product. -/
@[expose] def arrange (a b : Axis) : Dyad :=
  let x := 6 * (a + sqrt11 (a^2-4*b))
  if x.val < (a-x).val then (x,a-x) else (a-x,x)

theorem roots11 : ∀ x y : Axis, x.val < y.val → arrange (x+y) (x*y) = (x,y) := by
  decide

/-- Candidate sum of the recovered dyad from two keys and second invariants. -/
@[expose] def rSum (t s : Triad) (u v : Axis) :=
  (u+v) + ((u+v-1)*e2 t)*inverse11 (e2 s)
/-- Sum of two quadratic evaluations weighted by the normalized dyad polynomial. -/
@[expose] def poly (a u v : Axis) :=
  prod P u*(u^2-a*u) + prod P v*(v^2-a*v)
/-- Candidate dyad product computed from its sum and two keys. -/
@[expose] def rProd (a u v : Axis) := -(poly a u v) * inverse11 (prod P u + prod P v)

/-- Dyad recovered from the candidate sum and product. -/
@[expose] def recover (t s : Triad) (u v : Axis) : Dyad :=
  arrange (rSum t s u v) (rProd (rSum t s u v) u v)

variable {u v : Axis} {r : Dyad} {t s : Triad}

theorem sum_eq (ne : u ≠ v) (c : fiveChecks r t s u v) :
    (u+v-1)*e2 t = (r.1+r.2-(u+v))*e2 s := by
  have h := c.2.2.1
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  calc
    _ = upperE P r t s u - upperE P r t s v := by
      simp only [upperE,E,P]; ring
    _ = _ := by rw [h]; ring

theorem not_cancel (ne : u ≠ v) (c : fiveChecks r t s u v) (nz : e2 t ≠ 0) :
    prod P u + prod P v ≠ 0 := by
  intro bad
  have np : prod P u ≠ 0 := fun b => c.1 (by rw [pad,b,zero_mul])
  have z : prod r u = prod r v := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ np
    calc
      _ = (pad P r u + pad P r v) - (prod P u + prod P v)*prod r v := by unfold pad; ring
      _ = _ := by rw [bad,c.2.1]; ring
  have d : r.1+r.2-(u+v) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    calc
      _ = prod r v-prod r u := by unfold prod; ring
      _ = _ := by rw [z]; ring
  have e := sum_eq ne c
  rw [d,zero_mul] at e
  have w := (mul_eq_zero.mp e).resolve_right nz
  have g : prod P u = prod P v := by
    apply sub_eq_zero.mp
    calc
      _ = (u-v)*(u+v-1) := by simp only [prod,P]; ring
      _ = _ := by rw [w,mul_zero]
  apply mul_ne_zero (show (2:Axis) ≠ 0 by decide) np
  rw [g] at bad ⊢
  rwa [two_mul]

theorem recover_pair (ne : u ≠ v) (c : fiveChecks r t s u v)
    (nz : e2 t ≠ 0) (ns : e2 s ≠ 0) (ord : r.1.val < r.2.val) :
    recover t s u v = r := by
  have z : rSum t s u v = r.1+r.2 := by
    rw [rSum,sum_eq ne c,mul_assoc (r.1+r.2-(u+v)),undo11 _ ns]
    ring
  have b : -(poly (r.1+r.2) u v) = r.1*r.2*(prod P u + prod P v) := by
    calc
      _ = r.1*r.2*(prod P u + prod P v) - (pad P r u + pad P r v) := by
        unfold poly pad prod; ring
      _ = _ := by rw [c.2.1,sub_zero]
  have a : rProd (r.1+r.2) u v = r.1*r.2 := by
    rw [rProd,b,mul_assoc (r.1*r.2),undo11 _ (not_cancel ne c nz),mul_one]
  unfold recover
  rw [z,a,roots11 _ _ ord]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
