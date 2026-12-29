module

public import Cyc22DigitsLabelCentralFlatJetDuoIntersect
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem inverse_gap {d : ℕ} (hd : 0 < d) (hl : d < 31) :
    ∃ n r : ℕ, d*n = 1+31*r := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hn : (d : ZMod 31) ≠ 0 := by
    intro he
    have hh := ZMod.val_natCast_of_lt hl
    rw [he,ZMod.val_zero] at hh
    omega
  let n := ((d : ZMod 31)⁻¹).val
  have hr : (d*n)%31 = 1 := by
    rw [← ZMod.val_natCast,Nat.cast_mul]
    unfold n
    rw [ZMod.natCast_zmod_val,mul_inv_cancel₀ hn]; decide
  exact ⟨n,(d*n)/31,by rw [← hr,Nat.mod_add_div]⟩

variable {M : Type*} [Monoid M] {x : M}

theorem repeat_cycle {d : ℕ} (he : x^(1+d) = x) (n : ℕ) : x^(1+d*n) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add,ih]
    exact (by rw [pow_add,pow_one] : x*x^d = x^(1+d)).trans he

/-- No unit hypothesis, no cancellation. Multiply both
sides up to the first full cycle, then repeat a positive
difference by the inverse of that difference modulo 31. -/
theorem no_short_cycle (hc : x^32 = x) (hn : x^2 ≠ x)
    {i j : ℕ} (hi : 2 ≤ i) (hj : j ≤ 32) (hlt : i < j) : x^i ≠ x^j := by
  intro he
  let d := j-i
  obtain ⟨n,r,hr⟩ := inverse_gap (d := d) (by unfold d; omega) (by unfold d; omega)
  have h₁ : x^(1+d) = x := by
    calc
      _ = x^1*x^d := pow_add _ _ _
      _ = x^32*x^d := by rw [hc,pow_one]
      _ = x^(j+(32-i)) := by rw [← pow_add]; congr 1; unfold d; omega
      _ = x^(i+(32-i)) := by rw [pow_add,← he,← pow_add]
      _ = x := by rw [show i+(32-i) = 32 by omega,hc]
  have h₂ : x^(1+31) = x := hc
  apply hn
  calc
    _ = x^1*x := by rw [pow_one,pow_two]
    _ = x^(1+31*r)*x := by rw [repeat_cycle h₂ r,pow_one]
    _ = x^(1+d*n) := by rw [hr,← pow_succ]; congr 1; omega
    _ = x := repeat_cycle h₁ n

theorem cycle_unique (hc : x^32 = x) (hn : x^2 ≠ x)
    {i j : ℕ} (hi : 2 ≤ i ∧ i ≤ 32) (hj : 2 ≤ j ∧ j ≤ 32) (he : x^i = x^j) :
    i = j := by
  rcases lt_trichotomy i j with hl|hl|hl
  · exact False.elim (no_short_cycle hc hn hi.1 hj.2 hl he)
  · exact hl
  · exact False.elim (no_short_cycle hc hn hj.1 hi.2 hl he.symm)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
