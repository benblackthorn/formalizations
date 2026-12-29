module

public import BHT11DirectCharacters

import BHT11DirectPowers

public section

namespace BHT11Direct.SpikeCheck
open BHT11Levels (Axis attainable)
open BHT11Direct.Sectors

variable {q p : ℕ} [NeZero q] [NeZero p] {ζ η : ℂ}

/- The two entries at k=0 agree; neither is assumed to be one. -/
omit [NeZero q] [NeZero p] in
theorem corner (χ : Characters q p ζ η) (r : ℕ) :
    H q p r ζ η ((0,1),0) ((1,0),0) =
      phase ζ (1 : ZMod q) * H q p r ζ η ((0,0),0) ((1,0),0) ∧
    H q p r ζ η ((0,1),0) ((0,0),0) =
      H q p r ζ η ((0,0),0) ((0,0),0) := by
  constructor
  · simp [H, digit, χ.base.plus, χ.base.at_zero, mul_assoc]
  · simp [H, digit]

private theorem contrast {a b c d x y z w t : ℂ} {n : ℕ}
    (e : x = t*y) (f : z = w)
    (hx : (a*x*c)^n = 1) (hy : (b*y*c)^n = 1)
    (hz : (a*z*d)^n = 1) (hw : (b*w*d)^n = 1) : t^n = 1 := by
  calc
    _ = t^n * ((b*y*c)^n * (a*z*d)^n) := by rw [hy, hz, one_mul, mul_one]
    _ = (t * ((b*y*c)*(a*z*d)))^n := by rw [← mul_pow, ← mul_pow]
    _ = ((a*x*c)*(b*w*d))^n := by
      apply congrArg (fun z : ℂ => z^n)
      rw [e, f]
      ring
    _ = 1 := by rw [mul_pow, hx, hw, one_mul]

omit [NeZero q] [NeZero p] in
theorem forces (χ : Characters q p ζ η) (r n : ℕ) (u v : Axis q p r → ℂ)
    (h : ∀ i j, (u i * H q p r ζ η i j * v j)^n = 1) : n % q = 0 := by
  obtain ⟨e,f⟩ := corner χ r
  have one := contrast e f
    (h ((0,1),0) ((1,0),0)) (h ((0,0),0) ((1,0),0))
    (h ((0,1),0) ((0,0),0)) (h ((0,0),0) ((0,0),0))
  rw [χ.base.power, mul_one] at one
  have zero : (n : ZMod q) = 0 := χ.base_inj (one.trans χ.base.at_zero.symm)
  have rem : n % q = 0 % q :=
    (ZMod.natCast_eq_natCast_iff n 0 q).mp (by simpa using zero)
  exact rem.trans (Nat.zero_mod q)

omit [NeZero p] in
theorem least (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p) (r : ℕ) :
    IsLeast (attainable (H q p r ζ η)) q := by
  constructor
  · refine ⟨Nat.pos_of_ne_zero (NeZero.ne q), fun _ => 1, fun _ => 1,
      fun _ => by simp, fun _ => by simp, ?_⟩
    intro i j
    rw [one_mul, mul_one]
    exact Ground.powers χ ρ (by rw [ZMod.natCast_self]) r i j
  · rintro n ⟨hn,u,v,_,_,h⟩
    have rem := forces χ r n u v h
    by_contra hlt
    rw [Nat.mod_eq_of_lt (lt_of_not_ge hlt)] at rem
    exact (ne_of_gt hn) rem

end BHT11Direct.SpikeCheck
