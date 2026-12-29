module

public import BHP7SeedCore
public import BHP7FirstFactor
public import BHC5PrimitiveRectangle

public section

/-! Seed-side level and Gram checks. One primitive rectangle is a
sufficient witness; all other exponents are handled simultaneously.
No independent supply of powered Gram identities is required. -/

noncomputable section
open Butson.SheetMeasure
open scoped ComplexConjugate
namespace Butson.EightGap

variable {I J : Type} [Fintype I] [DecidableEq I]

namespace Core

variable {H : Matrix I I ℂ}

theorem powered_rows (s : Core H) (u : (ZMod 8)ˣ) :
    Physical.Gram (fun i j => Cyclo.twist H u i j) := by
  obtain ⟨z, hz, _⟩ := s.cross
  obtain ⟨e, he⟩ := Cyclo.signed_digits hz H s.eighth
  intro i k
  by_cases eq : i = k
  · subst k
    have flat (j : I) : Cyclo.twist H u i j * conj (Cyclo.twist H u i j) = 1 := by
      change H i j ^ (u : ZMod 8).val * conj (H i j ^ (u : ZMod 8).val) = 1
      rw [map_pow, ← mul_pow, s.balanced.flat, one_pow]
    simp [flat]
  rw [ite_eq_right eq]
  have cancel : (∑ j, z ^ (e i k j) * Cyclo.intoC (1 : ℚ)) = 0 := by
    simpa only [he, map_one, mul_one, ite_eq_right eq] using s.rows i k
  have rat := (Cyclo.rational_slots hz (e i k) (fun _ => 1)).mp cancel
  have cp : ∀ v : (ZMod 8)ˣ, (∑ j, Cyclo.conjugate z v ^ (e i k j) * (1 : ℂ)) = 0 := by
    apply (Cyclo.complex_slots hz (e i k) (fun _ => 1)).mpr
    intro n
    have h := congrArg Cyclo.intoC (rat n)
    simpa only [map_sum, map_mul, map_one, map_zero] using h
  have power (j : I) := Cyclo.twisted_digit H u i k j (he i k j)
  simpa only [mul_one, power] using cp u

theorem powered (s : Core H) (u : (ZMod 8)ˣ) : Physical.Balanced (Cyclo.twist H u) := by
  have st : Core (Matrix.of (fun i j => H j i)) := by
    refine ⟨fun i j => s.eighth j i, s.cols, s.rows, ?_⟩
    obtain ⟨z, hz, a, i, b, j, e⟩ := s.cross
    refine ⟨z, hz, b, j, a, i, ?_⟩
    change H i j * H a b = z * (H a j * H i b)
    rw [e, mul_comm (H a j)]
  refine ⟨?_, s.powered_rows u, st.powered_rows u⟩
  intro i j
  change H i j ^ (u : ZMod 8).val * conj (H i j ^ (u : ZMod 8).val) = 1
  rw [map_pow, ← mul_pow, s.balanced.flat, one_pow]

theorem ordered_least [Fintype J] [DecidableEq J] [Nonempty J]
    (s : Core H) {K : Matrix J J ℝ} (k : RealHadamard K) :
    IsLeast (BHP3Rect.Level.attainable (ordered K H)) 8 := by
  obtain ⟨z, hz, a, i, b, j, e⟩ := s.cross
  let t : J := Classical.arbitrary J
  refine Physical.least_from_cross hz (t,a) (t,i) (t,b) (t,j) ?_ (ordered_upper k s.eighth)
  change liftK K t t * H i j * (liftK K t t * H a b) =
    z * (liftK K t t * H i b * (liftK K t t * H a j))
  calc
    _ = liftK K t t ^ 2 * (H i j * H a b) := by ring
    _ = _ := by rw [e]; ring

end Core
end Butson.EightGap
end
