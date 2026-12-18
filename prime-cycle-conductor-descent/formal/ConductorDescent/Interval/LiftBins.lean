module

public import ConductorDescent.Interval.LiftSingle

/-!
# Whole fibres and spot pairs

All three high populations in a time fibre are three,
so both summed moments vanish. The directed equations
assemble from the rectangle expansions.
-/

public section

namespace ConductorDescent.Interval.Lift

universe u v

open Nine Finset

variable {n : Spot → ℕ} (a : Split n)

private theorem total (sq : Bool) (b : Bool) (x : Fin 3) :
    (∑ p, ∑ c, moment sq (a.cells ⟨b,x,p,c⟩)) = 0 := by
  simp only [moment]
  conv_lhs =>
    arg 2; ext
    rw [sum_comm]
  rw [sum_comm]
  simp only [← sum_mul,← Nat.cast_sum,a.size,show ((3 : ℕ) : F) = 0 by decide,
    zero_mul,sum_const_zero]

theorem Split.bin (sq : Bool) (b : Bool) (x : Fin 3) :
    equation n a.vars sq (.inl (b,x)) = 0 := by
  rw [equation,spots_sum]
  rw [Fintype.sum_eq_single b]
  · rw [Fintype.sum_eq_single x]
    · have h := total a sq b x
      cases sq <;> simp only [term,and_self,↓reduceIte,Bool.false_eq_true,
        a.first,a.second] <;> exact h
    intro t ne
    simp [term,ne]
  intro d ne
  simp [term,ne]

theorem Split.rectangle (sq : Bool) (r : Fin 3) (up : Bool) (c : Fin 7) (s : Spot)
    (enough : (up && !s.upper) = false) :
    let t := target s r up c
    term n a.vars sq (.inr (r,up,c)) s =
      ∑ u, ∑ v, (a.cells s u : F) * (a.cells t v : F) *
        weight sq (u-v + debt a.carry s.time t.time) := by
  simp only [term,enough,Bool.false_eq_true,↓reduceIte]
  rw [a.first,a.first,a.second,a.second,← rectangle_eq,← Nat.cast_sum,← Nat.cast_sum,
    a.low,a.low]
  rfl

end ConductorDescent.Interval.Lift
