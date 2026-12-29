module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

public section

/- Integral Newton remainders. These recurrences use no division,
   even before the nodes have been specialized. -/
noncomputable section
namespace Cyc22.Prime11
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Recursive divided difference of a monomial with a final evaluation point. -/
@[expose] def divPower (p : ℕ → R) : ℕ → ℕ → R → R
  | 0, 0, _ => 1
  | 0, _+1, _ => 0
  | m+1, 0, x => x * divPower p m 0 x
  | m+1, i+1, x => x * divPower p m (i+1) x + divPower p m i (p i)

theorem initial (p : ℕ → R) (m : ℕ) (x : R) : divPower p m 0 x = x^m := by
  induction m with
  | zero => rw [divPower,pow_zero]
  | succ m ih => rw [divPower,ih,pow_succ']

private def carry (p : ℕ → R) (m : ℕ) : ℕ → R
  | 0 => 0
  | i+1 => divPower p m i (p i)

private theorem advance (p : ℕ → R) (m i : ℕ) (x : R) :
    divPower p (m+1) i x = x * divPower p m i x + carry p m i := by
  cases i <;> simp only [divPower,carry,add_zero]

theorem difference (p : ℕ → R) (m i : ℕ) (x : R) :
    divPower p m i x - divPower p m i (p i) =
    (x - p i) * divPower p m (i+1) x := by
  induction m with
  | zero => cases i <;> simp only [divPower,sub_self,mul_zero]
  | succ m ih =>
    have hc : carry p m (i+1) = divPower p m i (p i) := rfl
    rw [advance p m i x, advance p m i (p i), advance p m (i+1) x, hc]
    calc
      _ = x * (divPower p m i x - divPower p m i (p i)) +
          (x - p i) * divPower p m i (p i) := by ring
      _ = _ := by rw [ih]; ring

theorem reduced (p : ℕ → R) (σ : R →+* S) (hp : ∀ i, σ (p i) = 1)
    (m i : ℕ) (x : R) (hx : σ x = 1) :
    σ (divPower p m i x) = (Nat.choose m i : S) := by
  induction m generalizing i x with
  | zero =>
    cases i <;> simp only [divPower,map_zero,map_one,Nat.choose_zero_succ,
      Nat.choose_zero_right,Nat.cast_zero,Nat.cast_one]
  | succ m ih =>
    cases i with
    | zero =>
      simp only [divPower,map_mul,hx,one_mul,ih 0 x hx,Nat.choose_zero_right]
    | succ i =>
      rw [divPower,map_add,map_mul,hx,one_mul,ih (i+1) x hx,ih i (p i) (hp i),
        Nat.choose_succ_succ,Nat.cast_add,add_comm]

end Cyc22.Prime11
end
