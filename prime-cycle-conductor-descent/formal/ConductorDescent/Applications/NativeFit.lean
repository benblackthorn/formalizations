module

import ConductorDescent.Applications.NativeFormula
public import ConductorDescent.Applications.NativeWalks

/-!
# Testing the four moment coordinates

The free choice a is the class sum of the union of digits one and
four. Each candidate value of a gives six lookups in the tables of
position sums and squared position sums.
-/

public section

namespace ConductorDescent.Nineteen.Columns

/-- Match four class sums and two square sums. -/
@[expose]
def fit (b : Bank) (x y u v a : ℕ) : ℕ :=
  let c₁ := ((a+19-x)*10)%19
  let c₂ := ((38-a-y)*10)%19
  let c₃ := ((38-a+y)*10)%19
  let c₄ := ((a+x)*10)%19
  let s₀ := (9*(2*a*a+x*x+y*y+u))%19
  let s₁ := (18*(v+2*(c₁*c₂+c₂*c₃+c₃*c₄)))%19
  sumMask (color b 1) c₁ &&& sumMask (color b 2) c₂ &&&
  sumMask (color b 3) c₃ &&& sumMask (color b 4) c₄ &&&
  squareMask (color b 0) s₀ &&& squareMask (group b) s₁

variable {b : Bank} {i x y u v a : ℕ}

theorem fit_moments (h : Valid b i) (hf : Flat (row b i)) (hc : centre (row b i) 0 = 0)
    (hx : x < 19) (hy : y < 19) (ha : a < 19) (ht : (fit b x y u v a).testBit i = true) :
    moment (row b i) 1 1 = ↑x ∧ moment (row b i) 1 2 = ↑y ∧
    moment (row b i) 2 0 = ↑u ∧ moment (row b i) 2 1 = ↑v := by
  simp only [fit, Nat.testBit_and, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨e₁, e₂⟩, e₃⟩, e₄⟩, e₀⟩, ep⟩ := ht
  have hm (n : ℕ) : n%19 < 19 := by omega
  have h₁ := centre_eq h (by decide : 1 < 5) (hm _) e₁
  have h₂ := centre_eq h (by decide : 2 < 5) (hm _) e₂
  have h₃ := centre_eq h (by decide : 3 < 5) (hm _) e₃
  have h₄ := centre_eq h (by decide : 4 < 5) (hm _) e₄
  rw [Nat.cast_one] at h₁
  rw [Nat.cast_ofNat] at h₂ h₃ h₄
  refine prescribed (a := ↑a) hf hc ?_ ?_ ?_ ?_ ?_ ?_
  · rw [h₁, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (show x ≤ a+19 by omega),
      Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_ofNat]
  · rw [h₂, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (show y ≤ 38-a by omega),
      Nat.cast_sub (show a ≤ 38 by omega), show (↑(38 : ℕ) : ZMod 19) = 0 by decide,
      zero_sub, Nat.cast_ofNat]
  · rw [h₃, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
      Nat.cast_sub (show a ≤ 38 by omega), show (↑(38 : ℕ) : ZMod 19) = 0 by decide,
      zero_sub, Nat.cast_ofNat]
  · rw [h₄, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  · simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      zero_squares h (hm _) e₀
  rw [h₁, h₂, h₃, h₄]
  simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    group_squares h (hm _) ep

end ConductorDescent.Nineteen.Columns
