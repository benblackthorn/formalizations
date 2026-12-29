module

public import Cyc22SquareKeelDrop

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Only entries in the reduced system live in the finite field. -/
@[expose] def permits (M N : Finset Key) (r s : ℕ) : Prop :=
  ∀ v : Key → Key, (∀ i : ℕ, i<s → moments N v i=0) →
    (∀ i : ℕ, i+M.card<r → moments N (damp M v) i=0) →
    ∀ n∈N, v n=0

variable {M N X Y : Finset Key} {w : Tag → Key}

theorem sum_digits (k : ∀ j, Change.mix (Cyc22.Rect.rows M N) (lower X Y) w j=0)
    (i : ℕ) (h : i<X.card) (t : i<10) :
    moments M (fun m => w (false,m)) i + moments N (fun n => w (true,n)) i=0 := by
  rw [← remove_fact _ _ _ t,← remove_fact _ _ _ t,← mul_add,long_digit k i h t,mul_zero]

theorem small_digits (k : ∀ j, Change.mix (Cyc22.Rect.rows M N) (lower X Y) w j=0)
    (i : ℕ) (h : i<X.card) (s : i<Y.card) (t : i<10) :
    moments N (fun n => w (true,n)) i=0 := by
  have a := long_digit k i h t
  have b := short_digit k i s t
  have z : (2:Key)*harmonic N (fun n => w (true,n)) i=0 := by
    calc
      _ = (harmonic M (fun m => w (false,m)) i + harmonic N (fun n => w (true,n)) i) -
          (harmonic M (fun m => w (false,m)) i - harmonic N (fun n => w (true,n)) i) := by ring
      _ = 0 := by rw [a,b,sub_zero]
  have u := (mul_eq_zero.mp z).resolve_left (by decide)
  rw [← remove_fact _ _ _ t,u,mul_zero]

end Keel

end Regular

end Grading

end Cyc22.Rect
