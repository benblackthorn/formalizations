module

public import RFT41LogIdeal

public section

/- These are presentations on arbitrary commutative test algebras. -/

namespace CyclicLocalizationFragment.LogChart
noncomputable section

variable {I L R A : Type*} [Fintype I] [Fintype L] [CommRing R]
  [CommRing A] [Algebra R A]
variable (F : Frame R I L) (p : L)

theorem inv_unique {a u v : A} (h : a*u = 1) (k : a*v = 1) : u = v := by
  calc
    u = u*(a*v) := by rw [k,mul_one]
    _ = (a*u)*v := by ring
    _ = v := by rw [h,one_mul]

end
end CyclicLocalizationFragment.LogChart
