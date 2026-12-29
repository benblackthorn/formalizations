module

public import Cyc22ActualMatchedRankTwentyTwoPivotDirections
public import Cyc22ActualBandlimitedReducedPolynomialCapacity
public import Mathlib.Data.Fintype.BigOperators

public section

/-! Integral continuation from a literal Fourier-input word to the coordinate coefficients of
the same original labelled C22 relation. Every coordinate is minus its local positive Fourier
evaluation. The matched field map reads this continuation as the corresponding linear
combination of any supplied field relations, not just their supports. No two-plane selection or
reduction claim. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

/-- Local Fourier entry factored into the parity sign and the prime phase. -/
@[expose] def c22MatchedLocalFourierEntry (q : C22ProjectiveRoot) (j a : Fin 22) :
    C22MatchedCyclotomic11AtResiduePrime q :=
  (-1) ^ ((c22ActualSiteParity j).val * (c22ActualSiteParity a).val) *
    c22LocalBinomialGenerator q ^ ((c22ActualSiteResidue j).val * (c22ActualSiteResidue a).val)

theorem c22MatchedLocalFourierEntry_map (q : C22ProjectiveRoot) (j a : Fin 22) :
    c22MatchedCyclotomic11LocalToField q (c22MatchedLocalFourierEntry q j a) =
      c22MatchedFieldTaggedCoefficient (.inr j) a := by
  simp only [c22MatchedLocalFourierEntry, c22MatchedFieldTaggedCoefficient, map_mul, map_pow,
    map_neg, map_one, c22MatchedCyclotomic11LocalToField_generator]

/-- Local coefficient of a tagged coordinate or Fourier column. -/
@[expose] def c22MatchedLocalTaggedCoefficient (q : C22ProjectiveRoot) :
    FourierTag22 → Fin 22 → C22MatchedCyclotomic11AtResiduePrime q
  | .inl j, a => if a = j then 1 else 0
  | .inr j, a => c22MatchedLocalFourierEntry q j a

/-- Vanishing of the local linear combination at all twenty-two sites. -/
@[expose] def C22MatchedLocalTaggedRelation (q : C22ProjectiveRoot)
    (d : FourierTag22 → C22MatchedCyclotomic11AtResiduePrime q) : Prop :=
  ∀ a : Fin 22, (∑ k : FourierTag22, c22MatchedLocalTaggedCoefficient q k a * d k) = 0

/-- Continue an integral input word to the literal tagged relation. -/
@[expose] def c22MatchedLocalRelationOfInput (q : C22ProjectiveRoot)
    (w : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q) :
    FourierTag22 → C22MatchedCyclotomic11AtResiduePrime q
  | .inl a => -(∑ j : Fin 22, c22MatchedLocalFourierEntry q j a * w j)
  | .inr j => w j

private theorem c22_coordinate_delta_sum {R : Type*} [CommRing R] (f : Fin 22 → R) (a : Fin 22) :
    (∑ j : Fin 22, (if a = j then (1 : R) else 0) * f j) = f a := by
  calc
    _ = (if a = a then (1 : R) else 0) * f a := by
      refine Finset.sum_eq_single a ?_ ?_
      · intro j _ hj
        rw [ite_eq_right hj.symm, zero_mul]
      · intro h
        exact (h (Finset.mem_univ a)).elim
    _ = _ := by rw [ite_eq_left rfl, one_mul]

theorem c22MatchedLocalRelationOfInput_isRelation (q : C22ProjectiveRoot)
    (w : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q) :
    C22MatchedLocalTaggedRelation q (c22MatchedLocalRelationOfInput q w) := by
  intro a
  rw [Fintype.sum_sum_type]
  have hCoord :
      (∑ j : Fin 22, c22MatchedLocalTaggedCoefficient q (.inl j) a *
        c22MatchedLocalRelationOfInput q w (.inl j)) =
        c22MatchedLocalRelationOfInput q w (.inl a) :=
    c22_coordinate_delta_sum (fun j => c22MatchedLocalRelationOfInput q w (.inl j)) a
  rw [hCoord]
  change -(∑ j : Fin 22, c22MatchedLocalFourierEntry q j a * w j) +
    (∑ j : Fin 22, c22MatchedLocalFourierEntry q j a * w j) = 0
  exact neg_add_cancel _

theorem c22MatchedFieldTaggedRelation_coordinate (d : FourierTag22 → C22MatchedCyclotomic11)
    (hd : C22MatchedFieldTaggedRelation d) (a : Fin 22) :
    d (.inl a) = -(∑ j : Fin 22, c22MatchedFieldTaggedCoefficient (.inr j) a * d (.inr j)) := by
  have h := hd a
  rw [Fintype.sum_sum_type] at h
  have hCoord : (∑ j : Fin 22, c22MatchedFieldTaggedCoefficient (.inl j) a * d (.inl j)) =
      d (.inl a) := c22_coordinate_delta_sum (fun j => d (.inl j)) a
  rw [hCoord] at h
  exact eq_neg_of_add_eq_zero_left h

/-- A local input combination continues to the same full field
combination on both actual shores, with the correct negative output. -/
theorem c22MatchedLocalRelationOfInput_map_eq_combo (q : C22ProjectiveRoot)
    (w : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q)
    (u v : FourierTag22 → C22MatchedCyclotomic11)
    (hu : C22MatchedFieldTaggedRelation u) (hv : C22MatchedFieldTaggedRelation v)
    (s t : C22MatchedCyclotomic11)
    (hInput : ∀ j : Fin 22,
      c22MatchedCyclotomic11LocalToField q (w j) = s * u (.inr j) + t * v (.inr j))
    (k : FourierTag22) :
    c22MatchedCyclotomic11LocalToField q (c22MatchedLocalRelationOfInput q w k) =
        s * u k + t * v k := by
  cases k with
  | inl a =>
      let M (j : Fin 22) := c22MatchedFieldTaggedCoefficient (.inr j) a
      have hSum : (∑ j : Fin 22, M j * (s * u (.inr j) + t * v (.inr j))) =
          s * (∑ j : Fin 22, M j * u (.inr j)) + t * (∑ j : Fin 22, M j * v (.inr j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      calc
        _ = -(∑ j : Fin 22, M j * (s * u (.inr j) + t * v (.inr j))) := by
          simp only [c22MatchedLocalRelationOfInput, map_neg, map_sum, map_mul,
            c22MatchedLocalFourierEntry_map, hInput, M]
        _ = _ := by
          rw [hSum, c22MatchedFieldTaggedRelation_coordinate u hu a,
            c22MatchedFieldTaggedRelation_coordinate v hv a]
          ring
  | inr j => exact hInput j

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
