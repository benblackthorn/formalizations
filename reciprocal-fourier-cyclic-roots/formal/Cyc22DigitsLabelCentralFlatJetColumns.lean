module

public import Cyc22PaleyCentredPowers
public import Cyc22DigitsLabelCentralFlatJetAlternants
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Sum of the specified powers over the residue keys. -/
@[expose] def powerKey :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.unsignedPower

theorem signed_key (N : Keys) {r : ℕ} (hr : r ≤ 9) :
    (∑ x : F, fieldInk N x * x^r) = -2 * powerKey N r := by
  have hh : r < Fintype.card F - 1 := by rw [ZMod.card]; omega
  have hu := FiniteField.sum_pow_lt_card_sub_one F r hh
  calc
    _ = ∑ x : F, (fieldInk N x * x^r - x^r) := by
      rw [Finset.sum_sub_distrib,hu,sub_zero]
    _ = ∑ x ∈ N, (fieldInk N x * x^r - x^r) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ N) (fun x _ hx => ?_)
      simp [fieldInk,ink,hx]
    _ = _ := by
      rw [powerKey,unsignedPower,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [fieldInk,ink,ite_eq_left hx,Int.cast_neg,Int.cast_one]
      ring

/-- Column of three consecutive power sums on the key set. -/
abbrev columnAt (N : Keys) (r : ℕ) : Labels := fun j => powerKey N (r+j.val)
/-- Consecutive power-sum column scaled by negative two. -/
abbrev reduced (N : Keys) (r : ℕ) : Labels := fun j => -2 * columnAt N r j

theorem first_three (x : F) (j : Fin 3) : powers 0 1 2 x j = x^j.val := by
  fin_cases j <;> rfl

theorem row_key (N : Keys) (g : F → Labels) (l : Fin 3)
    {r : ℕ} (hr : r ≤ 5) (hg : ∀ x, g x l = x^r) :
    rowMix (fieldInk N) (powers 0 1 2) g l = reduced N r := by
  funext j
  simp only [rowMix,blend,first_three,hg,mul_assoc,← pow_add]
  exact signed_key N (r := r + j.val) (by omega)

/-- Bracket of three specified columns of power sums. -/
abbrev minorAt (N : Keys) (i j k : ℕ) :=
  br (columnAt N i) (columnAt N j) (columnAt N k)

/-- Signed sum of Vandermonde times alternating powers over all ordered triples. -/
abbrev orderedAt (N : Keys) (i j k : ℕ) :=
  ∑ a, ∑ b, ∑ c, fieldInk N a * fieldInk N b * fieldInk N c *
    (vdm ![a,b,c] * alt i j k ![a,b,c])

/-- Common factor of six times the cube of negative two. -/
abbrev fullScale : F := 6*(-2)^3

/-- Every bracket uses the original negative colour. The signs
supply three factors of minus two and ordering supplies six. -/
theorem ordered_read (N : Keys) {i j k : ℕ}
    (hi : i ≤ 5) (hj : j ≤ 5) (hk : k ≤ 5) :
    orderedAt N i j k = fullScale * minorAt N i j k := by
  let g : F → Labels := powers i j k
  have e := full_product (fieldInk N) (powers 0 1 2) g
  rw [row_key N g 0 hi (fun _ => rfl),row_key N g 1 hj (fun _ => rfl),
    row_key N g 2 hk (fun _ => rfl)] at e
  calc
    _ = 6 * br (reduced N i) (reduced N j) (reduced N k) := by
      simp only [orderedAt,zero_alt]
      exact e
    _ = _ := by unfold fullScale minorAt br reduced; ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
