module

public import Cyc22RectVanish

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {X Y M N : Finset Key} {v : Tag → Key}

/-- Factorial-normalized moment of the first input on its support. -/
@[expose] def harmonic (X : Finset Key) (u : Key → Key) (i : ℕ) : Key :=
  ∑ x ∈ X, u x * (x^i/fact i)

theorem remove_fact (X : Finset Key) (u : Key → Key) (i : ℕ) (hi : i<10) :
    fact i * harmonic X u i = moments X u i := by
  have unit := fact_ne i (by omega)
  rw [harmonic,moments,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = u x * ((x^i/fact i)*fact i) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ unit]

theorem long_digit
    (law : ∀ j, Change.mix (rows X Y) (lower M N) v j=0)
    (i : ℕ) (s : i<M.card) (h : i<10) :
    harmonic X (fun x => v (false,x)) i + harmonic Y (fun x => v (true,x)) i=0 := by
  let j : Read M N := ⟨(false,i),s,h⟩
  have e := law j
  rw [Change.mix_eq_sum,rows_split] at e
  exact e

theorem short_digit
    (law : ∀ j, Change.mix (rows X Y) (lower M N) v j=0)
    (i : ℕ) (s : i<N.card) (h : i<10) :
    harmonic X (fun x => v (false,x)) i - harmonic Y (fun x => v (true,x)) i=0 := by
  let j : Read M N := ⟨(true,i),s,h⟩
  have e := law j
  rw [Change.mix_eq_sum,rows_split] at e
  change harmonic X (fun x => v (false,x)) i +
    (∑ y ∈ Y, v (true,y) * -(y^i/fact i))=0 at e
  simp only [mul_neg,Finset.sum_neg_distrib] at e
  rw [sub_eq_add_neg]
  exact e

end Cyc22.Rect
