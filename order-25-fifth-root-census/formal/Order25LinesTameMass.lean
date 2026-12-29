module

public import Order25LinesSilent
public import Order25LinesBelts
import Order25LinesRowFactors

/-! Combine the factors for doubling and reflection to obtain the fixed phase counts. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Labels)

theorem divide_ratio (x y n a e : ℕ) (hy : y ≠ 0) (hx : x=n*y) (h : x*e=a*y) :
    a = n*e := by
  apply mul_right_cancel₀ hy
  rw [← h,hx]
  ring

theorem mass_two (q : Nonzero5) (h : q.val ≠ 1) (L : Labels)
    (hs : Stable (spinTwo q).actor L) :
    mass (spinTwo q).actor L =
      (if q.val = -1 then 125 else 25) * (if (spinTwo q).Extra L then 5 else 1) := by
  have t := (spinTwo q).factors h L hs
  have hq : (spinTwo q).q.val = q.val := rfl
  have hr : (spinTwo q).r ((spinTwo q).r 1) ≠ 1 := by
    change (2:F)*(2*1) ≠ 1
    decide
  rw [two_drag,two_double,two_tilt,hq,ite_eq_right hr] at t
  by_cases hn : q.val = -1
  · simp only [ite_eq_left hn] at t ⊢
    refine divide_ratio _ _ _ _ _ ?_ ?_ t <;> decide
  · simp only [ite_eq_right hn] at t ⊢
    refine divide_ratio _ _ _ _ _ ?_ ?_ t <;> decide

theorem mass_mirror (q : Nonzero5) (h : q.val ≠ 1) (L : Labels)
    (hs : Stable (spinMirror q).actor L) :
    mass (spinMirror q).actor L =
      (if q.val = -1 then 625 else 125) * (if (spinMirror q).Extra L then 5 else 1) := by
  have t := (spinMirror q).factors h L hs
  have hq : (spinMirror q).q.val = q.val := rfl
  have hr : (spinMirror q).r ((spinMirror q).r 1) = 1 := neg_neg _
  rw [mirror_drag,mirror_double,mirror_tilt q h,hq,ite_eq_left hr] at t
  by_cases hn : q.val = -1
  · simp only [ite_eq_left hn] at t ⊢
    refine divide_ratio _ _ _ _ _ ?_ ?_ t <;> decide
  · simp only [ite_eq_right hn] at t ⊢
    refine divide_ratio _ _ _ _ _ ?_ ?_ t <;> decide

end LegendrePairs.Order25.Lines.Orbit.Tame
