module

public import BHT4QuinticRotations
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Multiset.ZeroCons

/- The splitting argument requires no ordering of the roots, identification
   with a particular field or choice of complex embedding. -/
namespace BHP3CRT.Cubic

open Polynomial BHP3CRT.Rotations

-- The difference has degree at most two. Its values at 0, 1 and -1
-- recover the three coefficients, with no cancellation of a root.
private theorem read_coefficients {L : Type} [Field L] [CharZero L]
    (a b c x y w : L)
    (fact : ∀ v : L, v^3 + (a*v^2 + b*v + c) = (v-x)*(v-y)*(v-w)) :
    a = -(x+y+w) ∧ b = x*y + x*w + y*w ∧ c = -(x*y*w) := by
  let d (v : L) := v^3 + (a*v^2 + b*v + c) - (v-x)*(v-y)*(v-w)
  have zero (v : L) : d v = 0 := sub_eq_zero.mpr (fact v)
  have cancel {u : L} (eq : 2*u = 0) : u = 0 :=
    (mul_eq_zero.mp eq).resolve_left two_ne_zero
  refine ⟨sub_eq_zero.mp (cancel ?_), sub_eq_zero.mp (cancel ?_), sub_eq_zero.mp ?_⟩
  · calc
      _ = d 1 + d (-1) - 2*d 0 := by unfold d; ring
      _ = 0 := by rw [zero 1, zero (-1), zero 0]; ring
  · calc
      _ = d 1 - d (-1) := by unfold d; ring
      _ = 0 := by rw [zero 1, zero (-1), sub_self]
  · calc
      _ = d 0 := by unfold d; ring
      _ = 0 := zero 0

/-- Label a split monic cubic by the three entries of its root multiset.
    Distinctness is not a hypothesis. -/
public theorem triple_of_splits {K L : Type} [Field K] [Field L]
    [Algebra K L] [CharZero L] (a b c : K)
    (sp : ((cubicP a b c).map (algebraMap K L)).Splits) :
    ∃ r : Label → L, RootTriple a b c r := by
  have mon := monic_cubicP a b c
  have hm := mon.map (algebraMap K L)
  have hc : ((cubicP a b c).map (algebraMap K L)).roots.card = 3 := by
    rw [← sp.natDegree_eq_card_roots, mon.natDegree_map, degree_cubicP]
  obtain ⟨x, t, hx, ht⟩ := (Multiset.card_eq_succ_iff (n := 2)).mp hc
  obtain ⟨y, u, hy, hu⟩ := (Multiset.card_eq_succ_iff (n := 1)).mp ht
  obtain ⟨w, v, hw, hv⟩ := (Multiset.card_eq_succ_iff (n := 0)).mp hu
  obtain ⟨ea,eb,ec⟩ := read_coefficients (algebraMap K L a) (algebraMap K L b)
      (algebraMap K L c) x y w (by
    intro r
    rw [← eval_cubicP (algebraMap K L) a b c r, Polynomial.eval₂_eq_eval_map,
      sp.eval_eq_prod_roots_of_monic hm r, ← hx, ← hy, ← hw, Multiset.card_eq_zero.mp hv]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, mul_one, mul_assoc])
  let r : Label → L
    | .o => x
    | .a => y
    | .b => w
  exact ⟨r, ⟨ea,eb,ec⟩⟩

namespace Quintic

/-- Product of the generic cubics at the primitive fifth root and its square. -/
@[expose] public noncomputable def twoCubics : Polynomial Q5 :=
  genericPolynomial z * genericPolynomial (z^2)

/-- Common splitting field for the two generic cubics. -/
public abbrev Joint := Polynomial.SplittingField twoCubics

public theorem finite_joint : FiniteDimensional Q5 Joint := inferInstance

-- Normal by splitting-field construction, separable as a finite extension
-- of a perfect field. No assertion of squarefreeness of the product is used.
public theorem galois_joint : IsGalois Q5 Joint := by
  let : FiniteDimensional Q5 Joint := finite_joint
  let : Algebra.IsAlgebraic Q5 Joint := inferInstance
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

public theorem split_pair :
    ((genericPolynomial z).map (algebraMap Q5 Joint)).Splits ∧
    ((genericPolynomial (z^2)).map (algebraMap Q5 Joint)).Splits := by
  have sp : (twoCubics.map (algebraMap Q5 Joint)).Splits :=
    Polynomial.SplittingField.splits twoCubics
  change ((genericPolynomial z * genericPolynomial (z^2)).map (algebraMap Q5 Joint)).Splits at sp
  rw [Polynomial.map_mul] at sp
  exact (Polynomial.splits_mul
    ((monic_genericPolynomial z).map (algebraMap Q5 Joint)).ne_zero
    ((monic_genericPolynomial (z^2)).map (algebraMap Q5 Joint)).ne_zero).mp sp

/-- Existence in the same field, with independent rotations by actual
    automorphisms of that field. Neither triple is supplied by the caller. -/
public theorem labelled_joint :
    ∃ r s : Label → Joint, tripleAt z r ∧ tripleAt (z^2) s ∧
      realizes Q5 r s Move.turn Move.stay ∧ realizes Q5 r s Move.stay Move.turn := by
  let : IsGalois Q5 Joint := galois_joint
  obtain ⟨p,q⟩ := split_pair
  unfold genericPolynomial at p q
  obtain ⟨r,T⟩ := triple_of_splits _ _ _ p
  obtain ⟨s,U⟩ := triple_of_splits _ _ _ q
  have tr : tripleAt z r := T
  have ts : tripleAt (z^2) s := U
  exact ⟨r,s,tr,ts,rotations tr ts⟩

end Quintic
end BHP3CRT.Cubic
