module

public import RFT31A31OrbitPower

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

/-- Cube-root parameter or its square according to the side. -/
@[expose] def wing31 (u : ℂ) (j : Bool) : ℂ := if j then u^2 else u

theorem opposite31 {u : ℂ} (hu : IsPrimitiveRoot u 3) (j : Bool) :
    ColourPair (wing31 u j) (wing31 u (!j)) := by
  cases j
  · exact cubic_pair31 hu
  · exact (cubic_pair31 hu).flip

theorem sign_sq31 (ε : Bool) : (scalar31 (sign ε))^2 = 1 := by
  cases ε <;> norm_num [sign, map_neg, map_one]

private theorem read_bit31 {x : ℂ} (h : x^2 = 1) :
    ∃ ε : Bool, x = scalar31 (sign ε) := by
  have e : (x-1)*(x+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with e | e
  · refine ⟨false, ?_⟩
    change x = scalar31 1
    rw [map_one]
    linear_combination e
  · refine ⟨true, ?_⟩
    change x = scalar31 (-1)
    rw [map_neg,map_one]
    linear_combination e

/-- The three selectors precede the integer and both coefficient banks.
The first disjunct has trivial cubic component; j is unused there. -/
theorem position31 {u y v : ℂ} (hu : IsPrimitiveRoot u 3)
    (hy : IsPrimitiveRoot y 13) (hv : v^78 = 1) :
    ∃ (k : Slot) (ε j : Bool),
      v = scalar31 (sign ε) * y^k.val ∨
      v = scalar31 (sign ε) * y^k.val * wing31 u j := by
  have h₂ : (v^39)^2 = 1 := by rw [← pow_mul]; exact hv
  have h₃ : (v^52)^3 = 1 := by
    rw [← pow_mul]
    change v^(78*2) = 1
    rw [pow_mul, hv, one_pow]
  have h₁₃ : (v^66)^13 = 1 := by
    rw [← pow_mul]
    change v^(78*11) = 1
    rw [pow_mul, hv, one_pow]
  obtain ⟨ε,hε⟩ := read_bit31 h₂
  obtain ⟨i,hi,ei⟩ := hy.eq_pow_of_pow_eq_one h₁₃
  obtain ⟨l,hl,el⟩ := hu.eq_pow_of_pow_eq_one h₃
  let k : Slot := ⟨i,hi⟩
  have e : v = scalar31 (sign ε) * y^k.val * u^l := by
    change v = scalar31 (sign ε) * y^i * u^l
    rw [← hε,ei,el,← pow_add,← pow_add]
    change v = v^(78*2+1)
    rw [pow_add,pow_mul,hv,one_pow,one_mul,pow_one]
  rcases (show l=0 ∨ l=1 ∨ l=2 by omega) with rfl | rfl | rfl
  · rw [pow_zero,mul_one] at e
    exact ⟨k,ε,false,Or.inl e⟩
  · rw [pow_one] at e
    exact ⟨k,ε,false,Or.inr e⟩
  · exact ⟨k,ε,true,Or.inr e⟩

end RFT31.OriginalSix.Pilot
