module

import BHT10PrimeRows

public import BHT11DirectGround

import BHT11DirectComponents
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

noncomputable section
namespace BHT11Direct.Ground
open scoped Classical
open Module
open BHT11Direct.Sectors
open BHT11Levels (Axis)

variable {q p r : ℕ} {ζ η : ℂ} [NeZero q] [NeZero p]

/-- Real solution space of the ordered row equations of the level construction. -/
abbrev RealCut (q p r : ℕ) [NeZero q] [NeZero p] (ζ η : ℂ) :=
  kernel Complex.ofRealHom (H q p r ζ η)

/-- Pair of real tangent vectors serving as real and imaginary components. -/
abbrev Twin (q p r : ℕ) [NeZero q] [NeZero p] (ζ η : ℂ) :=
  ↥(RealCut q p r ζ η) × ↥(RealCut q p r ζ η)

/-- Real and imaginary parts of the input or of its product with the imaginary unit. -/
private def quarter (b : Bool) (X : ↥(Once q p r ζ η)) : Twin q p r ζ η :=
  if b then (-component true X,component false X) else (component false X,component true X)

/-- Recover a complex entry by joining two real solutions as its real and imaginary parts. -/
private def joined (ζ η : ℂ) (i t : Axis q p r) : Twin q p r ζ η →+ ℂ where
  toFun P := (P.1.val i t : ℂ) + Complex.I * (P.2.val i t : ℂ)
  map_zero' := by
    change ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = 0
    simp
  map_add' P Q := by
    change ((P.1.val i t + Q.1.val i t : ℝ) : ℂ) +
      Complex.I * ((P.2.val i t + Q.2.val i t : ℝ) : ℂ) = _
    change _ = ((P.1.val i t : ℂ) + Complex.I * (P.2.val i t : ℂ)) +
      ((Q.1.val i t : ℂ) + Complex.I * (Q.2.val i t : ℂ))
    simp; ring

private theorem entry (X : ↥(Once q p r ζ η)) (a b : ℝ) (i t : Axis q p r) :
    joined ζ η i t (a • quarter false X + b • quarter true X) =
      ((a : ℂ) + Complex.I * (b : ℂ)) * X.val i t := by
  let z := X.val i t
  change ((a*z.re + b*(-z.im) : ℝ) : ℂ) + Complex.I * ((a*z.im + b*z.re : ℝ) : ℂ) =
    ((a : ℂ) + Complex.I * (b : ℂ)) * z
  apply Complex.ext <;> simp; ring

open BHT10.Fourier renaming bit_sum → bits

/-- X and iX each give a pair of real rows. Both copies are needed. -/
theorem real_dim (q p r : ℕ) [NeZero q] [NeZero p] (ζ η : ℂ) :
    finrank ℂ ↥(Once q p r ζ η) ≤ BHT11Amplify.full Complex.ofRealHom (H q p r ζ η) := by
  rw [literal]
  let V := Once q p r ζ η
  let W := RealCut q p r ζ η
  let b := finBasis ℂ ↥V
  let G (l : Bool × Fin (finrank ℂ ↥V)) := quarter l.1 (b l.2)
  have hi : LinearIndependent ℝ G := by
    apply Fintype.linearIndependent_iff.mpr
    intro d eq
    let c (k : Fin (finrank ℂ ↥V)) := (d (false,k) : ℂ) + Complex.I * (d (true,k) : ℂ)
    have ec : ∀ k, c k = 0 := by
      apply Fintype.linearIndependent_iff.mp b.linearIndependent c
      apply Subtype.ext
      apply Matrix.ext
      intro i t
      have e := congrArg (joined ζ η i t) eq
      rw [map_sum,map_zero,Fintype.sum_prod_type,bits,← Finset.sum_add_distrib] at e
      change pick V i t (∑ j, c j • b j) = pick V i t 0
      rw [map_sum,map_zero]
      simp only [map_smul,smul_eq_mul]
      refine Eq.trans ?_ e
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_add]
      exact (entry (b k) (d (false,k)) (d (true,k)) i t).symm
    rintro ⟨u,k⟩
    cases u
    · simpa [c] using congrArg Complex.re (ec k)
    · simpa [c] using congrArg Complex.im (ec k)
  have k := hi.fintype_card_le_finrank
  change Fintype.card (Bool × Fin (finrank ℂ ↥V)) ≤ finrank ℝ (↥W × ↥W) at k
  rw [Fintype.card_prod,show Fintype.card Bool = 2 by decide,
    Fintype.card_fin,finrank_prod] at k
  change finrank ℂ ↥V ≤ finrank ℝ ↥W
  rw [two_mul] at k
  exact le_of_not_gt (fun h => (not_lt_of_ge k) (add_lt_add h h))

end BHT11Direct.Ground
