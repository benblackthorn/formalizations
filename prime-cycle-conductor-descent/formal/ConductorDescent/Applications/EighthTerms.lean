module

public import ConductorDescent.Applications.EighthSignal
public import ConductorDescent.Applications.QuarterCoefficients

/-!
# The score of a six-slot mask

As at the preceding resolution, read the weight of each
ordered pair of slots with its sign. This time all twenty
masks can be evaluated directly.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

open Quarter

/-- One summand with signs determined by the two mask positions. -/
@[expose]
def summand (x m i j : ℕ) :=
  let v := evenWeight (digit x i - digit x j).val
  if m.testBit i = m.testBit j then v else 2^40-v

/-- Contribution of one six-slot column to the real comparison. -/
@[expose]
def value (x m : ℕ) := Grid.total (fun i => Grid.total (summand x m i) 6) 6 % 2^40

private theorem summand_eq (x m i j : ℕ) :
    (summand x m i j : Value) =
      tone evenWeight (digit x i - digit x j) * (sign m i : Value) * (sign m j : Value) := by
  let v := evenWeight (digit x i - digit x j).val
  have hv : v < 2^40 := even_lt (digit x i - digit x j)
  have hh : ((2^40-v : ℕ) : Value) = -(v : Value) := by
    rw [Nat.cast_sub hv.le, ZMod.natCast_self, zero_sub]
  unfold summand tone sign
  cases m.testBit i <;> cases m.testBit j <;> simp <;> exact hh

theorem value_eq (x m : ℕ) :
    (value x m : Value) = scalar evenWeight (signed (digit x) (sign m) 6)
      (signed (digit x) (sign m) 6) := by
  rw [value, ZMod.natCast_mod, scalar_slots]
  simp only [Grid.total_eq, Nat.cast_sum, summand_eq]

theorem mask_value {f g : Digit 5 → ℕ} (hf : ∑ d, f d = 3) (hg : ∑ d, g d = 3) :
    ∃ m ∈ masks, scalar evenWeight (fun d => (f d : ℤ) - g d)
      (fun d => (f d : ℤ) - g d) = (value (encode (f+g)) m : Value) := by
  obtain ⟨m,hm,he⟩ := signed_difference hf hg
  exact ⟨m,hm,by rw [he, value_eq]⟩

end ConductorDescent.Pentagon.Eighth
