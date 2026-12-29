module

public import Cyc22DigitsLabelCentralFlatJetDuoStamp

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

/-- Sum of the three point masses at one scale. -/
abbrev echo (y : Labels) (d : F) : Bits := total (bitRay y d)
/-- Product of point-mass sums at opposite scales. -/
abbrev halo (y : Labels) (d : F) : Bits := echo y d * echo y (-d)

theorem pulse_double (d a : F) : pulse (d*2*a) = pulse (d*a)^2 := by
  rw [show d*2*a = d*a+d*a by ring,pulse_add,pow_two]

theorem echo_double (y : Labels) (d : F) : echo y (d*2) = echo y d^2 := by
  simp only [echo,total,bitRay,pulse_double,bits_square]

theorem echo_binary (y : Labels) (d : F) (i : ℕ) :
    echo y (d*2^i) = echo y d^(2^i : ℕ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← mul_assoc,echo_double,ih,← pow_mul,pow_succ]

theorem echo_reverse (y : Labels) (d : F) : echo y d^32 = echo y (-d) := by
  have he := echo_binary y d 5
  rw [show (2 : F)^5 = -1 by decide,mul_neg_one] at he
  exact he.symm

theorem halo_neg (y : Labels) (d : F) : halo y (-d) = halo y d := by
  rw [halo,neg_neg,mul_comm]

theorem halo_period (y : Labels) (d : F) : halo y d^32 = halo y d := by
  unfold halo
  rw [mul_pow,echo_reverse,echo_reverse,neg_neg,mul_comm]

theorem halo_two (y : Labels) (d : F) : halo y (d*2) = halo y d^2 := by
  unfold halo
  rw [← neg_mul,echo_double,echo_double,mul_pow]

theorem halo_digit (y : Labels) {i : ℕ} (hi : Digit i) :
    halo y (i : F) = halo y 1^i := by
  have hh (j : ℕ) : halo y ((j*2 : ℕ) : F) = halo y (j : F)^2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,halo_two]
  have step (j : ℕ) (he : halo y (j : F) = halo y 1^j) :
      halo y ((j*2 : ℕ) : F) = halo y 1^(j*2) := by rw [hh,he,pow_mul]
  have a : halo y ((1 : ℕ) : F) = halo y 1^1 := by rw [Nat.cast_one,pow_one]
  have b := step 1 a
  have c := step 2 b
  have d := step 4 c
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact step 8 d

theorem halo_read (y : Labels) {d : F} (hd : d ≠ 0) :
    halo y d = halo y 1^(stamp d) := by
  have hj := halo_digit y (stamp_digit d)
  rcases stamp_key d hd with he|he
  · exact (congrArg (halo y) he).trans hj
  exact (congrArg (halo y) he).trans ((halo_neg y _).trans hj)

/-- A single coefficient distinguishes a word from its
square, at key 2 for the arithmetic progression and key 1
for the second affine type. No idempotent is inverted. -/
theorem frame_cycle (e : Bool) : halo (frame e) 1^2 ≠ halo (frame e) 1 := by
  intro he
  have hh : halo (frame e) 2 = halo (frame e) 1 := by
    simpa only [one_mul] using (halo_two (frame e) 1).trans he
  have hc := congrArg (fun z : Bits => z.coeff (if e then 2 else 1)) hh
  simp only [halo,echo,total,bitRay,add_mul,mul_add,← pulse_add] at hc
  simp only [pulse,AddMonoidAlgebra.coeff_add,add_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hc
  cases e <;> revert hc <;> decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
