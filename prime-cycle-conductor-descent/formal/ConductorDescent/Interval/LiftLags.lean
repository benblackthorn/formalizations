module

public import ConductorDescent.Interval.LiftRefine
import ConductorDescent.Interval.LiftBins
import ConductorDescent.Interval.LiftColumn

/-!
# Moment equations for every refinement

The row sums are exactly the weighted columns of the
nine-time projection. Thus they cancel for all directed
differences of grade zero or one.
-/

public section

namespace ConductorDescent.Interval.Lift

universe u v

open Nine Finset Digits

variable {H : Type v} [CommGroup H] [Fintype H] {σ : H →* Three} {C : Chart σ}
  {n : Spot → ℕ} (a : Refinement C n)

private theorem starts (sq : Bool) (b : Bool) (r : Fin 3) (up : Bool)
    (c : Fin 7) (p : Bool) (i : Fin 7) :
    letters C (a.A b) sq r up c (join (level p) i) =
      ∑ x, term n a.split.vars sq (.inr (r,up,c)) ⟨b,x,p,i⟩ := by
  rw [allowed C (a.rows b)]
  cases e : up && !p
  · rw [ite_eq_right (by decide),pair_eq]
    exact sum_congr rfl fun x _ => (a.split.rectangle sq r up c ⟨b,x,p,i⟩ e).symm
  simp only [term,e,↓reduceIte,sum_const_zero]

private theorem row (sq : Bool) (b : Bool) (r : Fin 3) (up : Bool) (c : Fin 7) :
    columnSum C (a.A b) sq r up c =
      ∑ x, ∑ p, ∑ i, term n a.split.vars sq (.inr (r,up,c)) ⟨b,x,p,i⟩ := by
  rw [binary_sum C (a.rows b)]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => starts a sq b r up c p i

theorem Refinement.valid : Valid n a.split.vars := by
  intro sq q
  rcases q with ⟨b,x⟩ | ⟨r,up,c⟩
  · exact a.split.bin sq b x
  · rw [equation,spots_sum,Fintype.sum_bool,← row,← row,add_comm]
    exact combined C a.divides sq r up c

end ConductorDescent.Interval.Lift
