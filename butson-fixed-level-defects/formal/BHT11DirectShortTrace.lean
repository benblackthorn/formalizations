module

public import BHT11LevelsStatement

public section

noncomputable section
namespace BHT11Direct.Small
open scoped ComplexConjugate
open BHT11Levels

variable {q : ℕ}

/-- In all five cases the trace is one of 2, -2, 0, -1, 1. -/
theorem short_trace (h : exceptional q) (z : ℂ) (hz : z ^ q = 1)
    (u : z * conj z = 1) :
    ∃ a : ℚ, (a = 2 ∨ a = -2 ∨ a = 0 ∨ a = -1 ∨ a = 1) ∧
      z + conj z = Rat.castHom ℂ a := by
  have e : z^4 = 1 ∨ z^6 = 1 := by
    rcases h with rfl | rfl | rfl | rfl | rfl
    · left
      rw [pow_one] at hz
      rw [hz,one_pow]
    · left
      change z ^ (2*2) = 1
      rw [pow_mul,hz,one_pow]
    · right
      change z ^ (3*2) = 1
      rw [pow_mul,hz,one_pow]
    · exact Or.inl hz
    · exact Or.inr hz
  have roots : (z-1)*(z+1) = 0 ∨ z^2+1 = 0 ∨
      z^2+z+1 = 0 ∨ z^2-z+1 = 0 := by
    rcases e with f | f
    · have k : (z-1)*(z+1)*(z^2+1) = 0 :=
        (show (z-1)*(z+1)*(z^2+1) = z^4-1 by ring).trans (sub_eq_zero.mpr f)
      rcases mul_eq_zero.mp k with l | r
      · exact Or.inl l
      · exact Or.inr (Or.inl r)
    · have k : (z-1)*(z+1)*((z^2+z+1)*(z^2-z+1)) = 0 :=
        (show (z-1)*(z+1)*((z^2+z+1)*(z^2-z+1)) = z^6-1 by ring).trans (sub_eq_zero.mpr f)
      rcases mul_eq_zero.mp k with l | r
      · exact Or.inl l
      · exact Or.inr (Or.inr (mul_eq_zero.mp r))
  have nz : z ≠ 0 := by intro e; rw [e,zero_mul] at u; exact zero_ne_one u
  have project (a : ℚ) (ha : z^2+1 = z * Rat.castHom ℂ a) :
      z + conj z = Rat.castHom ℂ a := by
    apply mul_left_cancel₀ nz
    rw [mul_add,← pow_two,u,ha]
  rcases roots with e | e | e | e
  · rcases mul_eq_zero.mp e with b | b
    · refine ⟨2,by norm_num,project 2 ?_⟩
      rw [sub_eq_zero.mp b]; norm_num
    · have b' : z = -1 := by
        calc z = (z+1)-1 := by ring
             _ = -1 := by rw [b,zero_sub]
      refine ⟨-2,by norm_num,project (-2) ?_⟩
      rw [b']; norm_num
  · exact ⟨0,by norm_num,project 0 (by rw [map_zero,mul_zero,e])⟩
  · refine ⟨-1,by norm_num,project (-1) ?_⟩
    rw [map_neg,map_one]
    calc z^2+1 = (z^2+z+1)+z*(-1) := by ring
         _ = _ := by rw [e,zero_add]
  · refine ⟨1,by norm_num,project 1 ?_⟩
    rw [map_one]
    calc z^2+1 = (z^2-z+1)+z*1 := by ring
         _ = _ := by rw [e,zero_add]

theorem ratio_unit {x y : ℂ} (hx : x * conj x = 1) (hy : y * conj y = 1) :
    x * conj y * conj (x * conj y) = 1 := by
  have s : conj (conj y) = y := by simp
  rw [map_mul,s]
  calc _ = x * conj x * (y * conj y) := by ring
       _ = _ := by rw [hx,hy,one_mul]

theorem ratio_power {x y : ℂ} (hx : x ^ q = 1) (hy : y ^ q = 1) :
    (x * conj y)^q = 1 := by
  rw [mul_pow,← map_pow,hx,hy,map_one,mul_one]

end BHT11Direct.Small
