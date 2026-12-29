module

public import Cyc22SquareTideChartPrice

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Little-endian mask. No unchecked conversion from a numeral to a
physical finset is needed for the canonical comparison. -/
@[expose] def pack (S : Finset Key) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack S n + if (n:Key)∈S then 2^n else 0

/-- Encode a set of keys by its eleven-bit mask. -/
@[expose] def digitCode (S : Finset Key) := pack S 11

theorem pack_bound (S : Finset Key) (n : ℕ) : pack S n<2^n := by
  induction n with
  | zero => simp [pack]
  | succ n h =>
    rw [pack,pow_succ,Nat.mul_two]
    split
    · exact Nat.add_lt_add_right h _
    · rw [Nat.add_zero]
      exact lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem pack_read {S T : Finset Key} {n : ℕ} (e : pack S n=pack T n) :
    ∀ i : ℕ,i<n → ((i:Key)∈S ↔ (i:Key)∈T) := by
  induction n with
  | zero => intro i h; exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    have x := pack_bound S n
    have y := pack_bound T n
    rw [pack,pack] at e
    have h : pack S n=pack T n ∧ ((n:Key)∈S ↔ (n:Key)∈T) := by
      by_cases u : (n:Key)∈S
      · by_cases v : (n:Key)∈T
        · have a : pack S n + 2^n = pack T n + 2^n := by
            simpa only [ite_eq_left u,ite_eq_left v] using e
          exact ⟨Nat.add_right_cancel a,iff_of_true u v⟩
        · have a : pack S n + 2^n = pack T n := by
            simpa only [ite_eq_left u,ite_eq_right v,Nat.add_zero] using e
          exact False.elim ((ne_of_lt (lt_of_lt_of_le y (Nat.le_add_left _ _))) a.symm)
      · by_cases v : (n:Key)∈T
        · have a : pack S n = pack T n + 2^n := by
            simpa only [ite_eq_right u,ite_eq_left v,Nat.add_zero] using e
          exact False.elim ((ne_of_lt (lt_of_lt_of_le x (Nat.le_add_left _ _))) a)
        · have a : pack S n = pack T n := by
            simpa only [ite_eq_right u,ite_eq_right v,Nat.add_zero] using e
          exact ⟨a,iff_of_false u v⟩
    intro i k
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ k) with z|rfl
    · exact ih h.1 _ z
    · exact h.2

theorem digit_unique {S T : Finset Key} (e : digitCode S=digitCode T) : S=T := by
  ext i
  have b : i.val<11 := i.val_lt
  have k := pack_read (S:=S) (T:=T) (n:=11) e i.val b
  simpa using k

/-- Compare tiles by placing the first mask above the eleven bits of the second. -/
@[expose] def grade (P : Tile) : ℕ := 2048*digitCode P.1+digitCode P.2

theorem grade_unique {P Q : Tile} (h : grade P=grade Q) : P=Q := by
  have x : digitCode P.2<2048 := pack_bound P.2 11
  have y : digitCode Q.2<2048 := pack_bound Q.2 11
  unfold grade at h
  have c := congrArg (fun n : ℕ => n / 2048) h
  have d := congrArg (fun n : ℕ => n % 2048) h
  simp only [Nat.mul_add_div (by decide : 0 < (2048 : ℕ)),Nat.div_eq_of_lt x,
    Nat.div_eq_of_lt y,Nat.add_zero] at c
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y] at d
  exact Prod.ext (digit_unique c) (digit_unique d)

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
