module

public import ConductorDescent.Census24.PositiveCodec

/-!
# Counting selected positions by two residues

The number of chosen even and odd positions is less than the
base in both cases. Folding at the square of the base therefore
preserves both counts.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

private theorem powers (n : ℕ) :
    2^((2*n)*17) ≡ 1 [MOD 17179869183] ∧
    2^((2*n+1)*17) ≡ 131072 [MOD 17179869183] := by
  have h : 2^34 ≡ 1 [MOD 17179869183] := by decide
  have he : 2^((2*n)*17) ≡ 1 [MOD 17179869183] := by
    rw [show 2*n*17 = 34*n by ring, pow_mul]
    simpa only [one_pow] using h.pow n
  refine ⟨he,?_⟩
  rw [Nat.add_mul, pow_add]
  have h₂ : 2^(1*17) ≡ 131072 [MOD 17179869183] := by decide
  simpa only [one_mul] using he.mul h₂

private theorem accumulate (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (n : ℕ) :
    ∃ a ≤ n, ∃ b ≤ n,
      pack 17 f (2*n) ≡ a+131072*b [MOD 17179869183] ∧
      ∑ i ∈ range (2*n), f i = a+b := by
  induction n with
  | zero => exact ⟨0,le_rfl,0,le_rfl,Nat.ModEq.refl _,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,he,hs⟩ := ih
    have hu := hf (2*n)
    have hv := hf (2*n+1)
    refine ⟨a+f (2*n),by omega,b+f (2*n+1),by omega,?_,?_⟩
    · obtain ⟨hi,hj⟩ := powers n
      have hh := (he.add (hi.mul (Nat.ModEq.refl (f (2*n))))).add
        (hj.mul (Nat.ModEq.refl (f (2*n+1))))
      rw [Nat.mul_succ, pack, pack]
      convert hh using 1
      ring
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, hs]
    omega

theorem tally_pack {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 1) :
    tally (pack 17 f 213906) = ∑ i ∈ range 213906, f i := by
  obtain ⟨a,ha,b,hb,he,hs⟩ := accumulate f hf 106953
  change pack 17 f 213906 % 17179869183 = (a+131072*b)%17179869183 at he
  rw [Nat.mod_eq_of_lt (by omega : a+131072*b<17179869183)] at he
  change ∑ i ∈ range 213906, f i = a+b at hs
  simp only [tally, he, hs, show 131071 = 2^17-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  rw [show (2:ℕ)^17 = 131072 by decide]
  omega

end ConductorDescent.Pentagon.Positive
