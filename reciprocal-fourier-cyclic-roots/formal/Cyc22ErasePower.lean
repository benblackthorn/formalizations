module

public import Cyc22EraseMasks

public section

/- Root arithmetic for the original ordered cyclic group of
   order 22. In particular no auxiliary eleventh root is used. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

variable {q : ℂ}

theorem power_plus (hq : IsPrimitiveRoot q 22) (a b : G) :
    q ^ (a+b).val = q ^ a.val * q ^ b.val := by
  have reps : (a+b).val = (a.val+b.val) % 22 := rfl
  have e := congrArg (fun n : ℕ => q^n) (Nat.mod_add_div (a.val+b.val) 22)
  rw [reps]
  simpa only [pow_add,pow_mul,hq.pow_eq_one,one_pow,mul_one] using e

theorem phase_plus (hq : IsPrimitiveRoot q 22) (a b i : G) :
    phase q (a+b) i = phase q a i * phase q b i := by
  simp only [phase,coeff,pow_mul,power_plus hq,mul_pow]

theorem phase_swap (q : ℂ) (i j : G) : phase q i j = phase q j i := by
  unfold phase coeff
  rw [Nat.mul_comm]

theorem phase_first (q : ℂ) (i : G) : phase q 1 i = q^i.val := by
  rw [phase,coeff,show (1:G).val = 1 from rfl,one_mul]

theorem phase_origin (q : ℂ) (i : G) : phase q 0 i = 1 := by
  rw [phase,coeff,show (0:G).val = 0 from rfl,zero_mul,pow_zero]

theorem strict_power (hq : IsPrimitiveRoot q 22) (a b : G)
    (lt : a.val < b.val) : q^a.val ≠ q^b.val := by
  have nq : q ≠ 0 := by
    intro z
    have e := hq.pow_eq_one
    rw [z,zero_pow (Nat.succ_ne_zero 21)] at e
    exact zero_ne_one e
  intro eqn
  have diff : q^(b.val-a.val) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero a.val nq)
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt lt),eqn,mul_one]
  have le : 22 ≤ b.val-a.val :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (hq.dvd_of_pow_eq_one _ diff)
  have bound : b.val < 22 := (b : Fin 22).isLt
  exact (Nat.not_le_of_lt bound) (le.trans (Nat.sub_le _ _))

theorem power_label (hq : IsPrimitiveRoot q 22) (a b : G)
    (eqn : q^a.val = q^b.val) : a = b := by
  rcases lt_trichotomy a.val b.val with lt|same|gt
  · exact (strict_power hq a b lt eqn).elim
  · exact (show (a : Fin 22) = (b : Fin 22) from Fin.ext same)
  · exact (strict_power hq b a gt eqn.symm).elim

end Cyc22.LengthInterface.Erasure.Moving
end
