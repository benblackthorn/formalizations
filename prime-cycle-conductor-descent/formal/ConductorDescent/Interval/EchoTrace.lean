module

public import ConductorDescent.Interval.MomentMirror

/-!
# Recovering colour differences from a first moment

For the absolute trace to the field of three elements
every nontrivial seventh root has trace minus one. The
trace of one itself is zero. Thus a pair of coefficients
can be compared without finding the common constant.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

/-- The absolute trace, as a sum of six Frobenius maps. -/
@[expose]
noncomputable def absolute : K →+ K :=
  (iterateFrobenius K 3 0).toAddMonoidHom + (iterateFrobenius K 3 1).toAddMonoidHom +
  (iterateFrobenius K 3 2).toAddMonoidHom + (iterateFrobenius K 3 3).toAddMonoidHom +
  (iterateFrobenius K 3 4).toAddMonoidHom + (iterateFrobenius K 3 5).toAddMonoidHom

private theorem root (i c : Fin 7) (y : Fin 3) :
    absolute (chi (-i) * (chi c * time y)) =
      (if c = i then time y else 0) - time y := by
  exact (by decide +kernel : ∀ i c y, absolute (chi (-i) * (chi c * time y)) =
    (if c = i then time y else 0) - time y) i c y

private theorem extract (f : Fin 7 → Fin 3) (i : Fin 7) :
    absolute (chi (-i) * ∑ c, chi c * time (f c)) =
      time (f i) - ∑ c, time (f c) := by
  simp only [mul_sum, map_sum, root, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

/-- Recovered time difference from colour i to colour j. -/
@[expose]
noncomputable def gap (i j : Fin 7) (x : K) : K :=
  absolute (chi (-j) * x) - absolute (chi (-i) * x)

theorem recovered (f : Fin 7 → Fin 3) (i j : Fin 7) :
    gap i j (∑ c, chi c * time (f c)) = time (f j) - time (f i) := by
  rw [gap, extract, extract, sub_sub_sub_cancel_right]

theorem gap_shift (i j k : Fin 7) (x : K) :
    gap i j (chi k * x) = gap (i-k) (j-k) x := by
  have eq (c : Fin 7) : -c+k = -(c-k) := by abel
  simp only [gap, ← mul_assoc, ← chi_add, eq]

end ConductorDescent.Interval.Echo
