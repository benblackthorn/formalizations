module

public import Cyc22ZeroRepeatSkewInterpolation
public import Cyc22TwelveEntry

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.SkewPositive

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (phase phase_add phase_inj phase_zero)

theorem phase_natPower (q : C22ProjectiveRoot) (u : K) (n : ℕ) :
    (phase q u)^n = phase q ((n : K)*u) := by
  induction n with
  | zero => simp [phase_zero]
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,phase_add]

private theorem align_ratio (q : C22ProjectiveRoot) (u : K) (j k : ℕ) (c : ℂ)
    (h : (phase q u)^j = c*(phase q u)^k) :
    phase q (((j : K)-(k : K))*u) = c := by
  rw [phase_natPower,phase_natPower] at h
  calc
    _ = phase q ((j : K)*u)*phase q (-((k : K)*u)) := by
      rw [sub_mul,sub_eq_add_neg,phase_add]
    _ = c*(phase q ((k : K)*u)*phase q (-((k : K)*u))) := by rw [h,mul_assoc]
    _ = c := by rw [← phase_add,add_neg_cancel,phase_zero,mul_one]

/-- The original three minority keys are sent to their phases at the
same given q; if two keys differ, the two allowed node-power columns
cannot be proportional. The only arithmetic condition is the genuine
nonzero difference between the original power exponents mod 11. -/
theorem native_pair_powers_independent
    (q : C22ProjectiveRoot) (N : Finset K) (u : K) (hu : u ≠ 0)
    (j k : ℕ) (diff : (j : K) ≠ (k : K))
    (a b : K) (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    ¬ ∃ c : ℂ, ∀ x ∈ N.image (fun t => phase q (u*t)), x^j = c*x^k := by
  classical
  rintro ⟨c,eq⟩
  have h₁ := align_ratio q (u*a) j k c
    (eq _ (Finset.mem_image_of_mem _ ha))
  have h₂ := align_ratio q (u*b) j k c
    (eq _ (Finset.mem_image_of_mem _ hb))
  have e := (phase_inj q) (h₁.trans h₂.symm)
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h₃ := mul_left_cancel₀ (sub_ne_zero.mpr diff) e
  exact hab (mul_left_cancel₀ hu h₃)

end RF.CyclicRootRoles.At22.SkewPositive
