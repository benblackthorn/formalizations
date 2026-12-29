module

public import Cyc22TwelveCyclotomic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Fold

/-- Opposite pulses of equal magnitude at the two specified indices. -/
@[expose] def pulse (m : ℤ) (a b j : K) : ℤ :=
  (if a = j then m else 0) - (if b = j then m else 0)

/-- Coefficients in ℤ; repeated exponents are accumulated, never dropped. -/
@[expose] def layer (m : K → ℤ) (u v x y z j : K) : ℤ :=
  pulse (m x) (u*y+v*z) (u*z+v*y) j +
  pulse (m y) (u*z+v*x) (u*x+v*z) j +
  pulse (m z) (u*x+v*y) (u*y+v*x) j

/-- Cyclic sum of weighted differences under exchange of two coefficients. -/
@[expose] def wedge {R : Type} [CommRing R] (m T : K → R) (u v x y z : K) : R :=
  m x * (T (u*y+v*z) - T (u*z+v*y)) +
  m y * (T (u*z+v*x) - T (u*x+v*z)) +
  m z * (T (u*x+v*y) - T (u*y+v*x))

theorem pulse_eval {R : Type} [CommRing R] (g : ℤ →+* R) (T : K → R)
    (m : ℤ) (a b : K) :
    (∑ j, g (pulse m a b j) * T j) = g m * (T a - T b) := by
  simp [pulse,apply_ite g,map_sub,sub_mul,ite_mul,Finset.sum_sub_distrib,mul_sub]

theorem layer_eval {R : Type} [CommRing R] (g : ℤ →+* R) (T : K → R)
    (m : K → ℤ) (u v x y z : K) :
    (∑ j, g (layer m u v x y z j) * T j) = wedge (fun i => g (m i)) T u v x y z := by
  simp only [layer,map_add,add_mul,Finset.sum_add_distrib,pulse_eval,wedge]

theorem determinant (q : C22ProjectiveRoot) (M : K → ℂ) (u v x y z : K) {a b : ℂ}
    (hx : M x = a * phase q (u*x) + b * phase q (v*x))
    (hy : M y = a * phase q (u*y) + b * phase q (v*y))
    (hz : M z = a * phase q (u*z) + b * phase q (v*z)) :
    wedge M (phase q) u v x y z = 0 := by
  simp only [wedge,phase_add,hx,hy,hz]
  ring

theorem project (q : C22ProjectiveRoot) (m : K → ℤ) (u v x y z : K)
    (h : wedge (fun i => algebraMap ℚ ℂ (m i : ℚ)) (phase q) u v x y z = 0)
    (T : K → K) : wedge (fun i => (m i : K)) T u v x y z = 0 := by
  have he : (∑ j, algebraMap ℚ ℂ (layer m u v x y z j : ℚ) * phase q j) = 0 :=
    (layer_eval ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (phase q) m u v x y z).trans h
  have hs : (∑ j, (layer m u v x y z j : ℚ)) = 0 := by
    simpa [wedge] using layer_eval (Int.castRingHom ℚ) (fun _ => 1) m u v x y z
  have hz (j : K) : layer m u v x y z j = 0 := by
    have hj := zero_sum q he hs j
    exact_mod_cast hj
  refine (layer_eval (Int.castRingHom K) T m u v x y z).symm.trans ?_
  simp [hz]

end Fold

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
