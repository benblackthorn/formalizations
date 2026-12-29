module

public import BHT4GaloisRotations
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt

/- This is a property of the generic monic cubic itself.
   No spectral theorem, unitarity assertion or ordering of roots is used. -/
namespace BHP3CRT.Cubic

open Complex BHP3CRT.Rotations

private theorem gap (x a : ℂ) :
    normSq (x * starRingEnd ℂ a - 1) =
      normSq (x-a) + (1-normSq a)*(1-normSq x) := by
  rw [normSq_sub, normSq_sub, normSq_mul, normSq_conj, normSq_one, map_one, mul_one]
  ring

public theorem generic_root_unit {t x : ℂ} (ht : IsPrimitiveRoot t 5)
    (hx : x^3 + (-(t+t^2)/2)*x^2 + (-(t+t^2)/2)*x + t^3 = 0) : ‖x‖ = 1 := by
  let a := (t+t^2)/2
  let p := (t-t^2)/2
  have nt : normSq t = 1 := by
    rw [← Complex.sq_norm, ht.norm'_eq_one (by decide), one_pow]
  have inv : t * starRingEnd ℂ t = 1 := by rw [mul_conj, nt, ofReal_one]
  have pp : 0 < normSq p := by
    have ne : t ≠ t^2 := by
      intro e
      apply ht.ne_one (by decide)
      apply mul_left_cancel₀ (ht.ne_zero (by decide))
      rw [mul_one, ← pow_two]
      exact e.symm
    exact normSq_pos.mpr (div_ne_zero (sub_ne_zero.mpr ne) two_ne_zero)
  have para : normSq a + normSq p = 1 := by
    unfold a p
    simp only [normSq_div, normSq_add, normSq_sub, normSq_ofNat, map_pow, nt]
    ring
  have au : t^3 * starRingEnd ℂ a = a := by
    unfold a
    rw [map_div₀, map_add, map_pow, map_ofNat]
    calc
      _ = (t^2*(t * starRingEnd ℂ t) + t*(t * starRingEnd ℂ t)^2)/2 := by ring
      _ = _ := by rw [inv]; ring
  have wave : x^2*(x-a) = t^3*(x * starRingEnd ℂ a - 1) := by
    calc
      _ = (x^3 + (-(t+t^2)/2)*x^2 + (-(t+t^2)/2)*x + t^3) + (a*x - t^3) := by
        unfold a; ring
      _ = (t^3 * starRingEnd ℂ a)*x - t^3 := by rw [hx, zero_add, au]
      _ = _ := by ring
  have e : normSq x ^ 2 * normSq (x-a) =
      normSq (x-a) + (1-normSq a)*(1-normSq x) := by
    calc
      _ = normSq (x^2*(x-a)) := by rw [normSq_mul, map_pow]
      _ = normSq (x * starRingEnd ℂ a - 1) := by
        rw [wave, normSq_mul, map_pow, nt, one_pow, one_mul]
      _ = _ := gap x a
  have pos : 0 < (normSq x+1)*normSq (x-a) + normSq p :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (add_nonneg (normSq_nonneg x) zero_le_one) (normSq_nonneg _)) pp
  have mult : (normSq x-1) * ((normSq x+1)*normSq (x-a) + normSq p) = 0 := by
    calc
      _ = normSq x ^ 2 * normSq (x-a) - normSq (x-a) +
          (normSq x-1)*(normSq a+normSq p) - (normSq x-1)*normSq a := by ring
      _ = 0 := by rw [e, para]; ring
  have nx : normSq x = 1 := sub_eq_zero.mp ((mul_eq_zero.mp mult).resolve_right pos.ne')
  rw [Complex.norm_def, nx, Real.sqrt_one]

private theorem vanish {a b c : ℂ} {r : Label → ℂ} (T : RootTriple a b c r) (i : Label) :
    (r i)^3 + a*(r i)^2 + b*(r i) + c = 0 := by
  have s := T.sumEq
  have u := T.pairEq
  have v := T.prodEq
  rw [Algebra.algebraMap_self_apply] at s u v
  rw [s,u,v]
  cases i <;> ring

public theorem triple_unit {t : ℂ} {r : Label → ℂ} (ht : IsPrimitiveRoot t 5)
    (T : tripleAt t r) (i : Label) : ‖r i‖ = 1 := by
  unfold tripleAt at T
  exact generic_root_unit ht (vanish T i)

end BHP3CRT.Cubic
