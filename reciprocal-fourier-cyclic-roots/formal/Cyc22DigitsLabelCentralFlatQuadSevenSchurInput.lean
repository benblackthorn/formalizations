module

public import Cyc22DigitsLabelCentralFlatQuadSevenSchurExtras
public import Cyc22DigitsLabelCentralFlatQuadSevenSubsets

import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

/-- The contribution of the labelled subset Z at relative degree n. -/
abbrev charge (Y T D J : Keys) (n : ℕ) (Z : Keys) :=
  Sixth.kernel D J Z * pairTerm (dataAt Y) (dataAt T) (average T-average Y) D J Z n

variable {Y T D J : Keys} {q : C22ProjectiveRoot} {n : ℕ}

/-- Three fixed positions on each side leave one common new coordinate. -/
theorem one_extra (f : Frame Y T D J) (w : Singular q Y T D J)
    (h : (J \ D).card = 3) (hn : n ≤ 6) :
    moment (dataAt Y) (dataAt T) (average T-average Y) D J n = 0 := by
  have hd := (frame_sizes f).1.trans h
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := Finset.card_eq_three.mp h
  obtain ⟨r,s,u,rs,ru,su,g⟩ := Finset.card_eq_three.mp hd
  have hw := anchored_single f w ab ac bc rs ru su e g hn
  rw [restrict_single D J
    (fun x => (polish Y T D J ![a,b,c,x] ![r,s,u,x]).coeff n)] at hw
  change (∑ Z ∈ extras D J, charge Y T D J n Z) = 0
  rw [extras,h,show (4:ℕ)-3=1 by decide,← sum_singles _ (charge Y T D J n)]
  refine Eq.trans ?_ hw
  refine Finset.sum_congr rfl fun x hx => ?_
  have hz : ({x} : Keys) ∈ extras D J := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,by rw [Finset.card_singleton,h]⟩
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    assumption
  have ix : Indexed ![a,b,c,x] ((J \ D) ∪ {x}) := by
    rw [e]
    exact index_single _ _ _ _
  have iz : Indexed ![r,s,u,x] ((D \ J) ∪ {x}) := by
    rw [g]
    exact index_single _ _ _ _
  rw [charge,singleton_weight,read_labels q f hz ix iz n hn]

/-- Two fixed positions leave a pair of new coordinates, counted
in both orders. Its ordered discriminant is negative. -/
theorem two_extras (f : Frame Y T D J) (w : Singular q Y T D J)
    (h : (J \ D).card = 2) (hn : n ≤ 6) :
    moment (dataAt Y) (dataAt T) (average T-average Y) D J n = 0 := by
  have hd := (frame_sizes f).1.trans h
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp h
  obtain ⟨r,s,rs,g⟩ := Finset.card_eq_two.mp hd
  have hw := anchored_pair f w ab rs e g hn
  rw [restrict_pairs D J
    (fun x v => (polish Y T D J ![a,b,x,v] ![r,s,x,v]).coeff n)] at hw
  change (∑ Z ∈ extras D J, charge Y T D J n Z) = 0
  apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
  rw [mul_zero,extras,h,show (4:ℕ)-2=2 by decide,← sum_pairs _ (charge Y T D J n)]
  have neg := congrArg Neg.neg hw
  rw [neg_zero] at neg
  simp only [← Finset.sum_neg_distrib] at neg
  refine Eq.trans ?_ neg
  refine Finset.sum_congr rfl fun x hx => ?_
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hvx,hv'⟩ := Finset.mem_erase.mp hv
  have hz : ({x,v} : Keys) ∈ extras D J := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,by rw [Finset.card_pair hvx.symm,h]⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with he | hz
    · exact he.symm ▸ hx
    rw [Finset.mem_singleton.mp hz]
    assumption
  have ix : Indexed ![a,b,x,v] ((J \ D) ∪ {x,v}) := by
    rw [e]
    exact index_pair _ _ _ _
  have iz : Indexed ![r,s,x,v] ((D \ J) ∪ {x,v}) := by
    rw [g]
    exact index_pair _ _ _ _
  rw [charge,pair_weight _ _ hvx.symm,read_labels q f hz ix iz n hn,neg_mul]

/-- The same-q physical singularity supplies all seven coefficients
in the exact frame and difference convention of the upper bound. -/
theorem sixth (q : C22ProjectiveRoot) : Sixth.Law q := by
  intro Y T D J f w n hn
  have lo := f.lo
  have hi := f.hi
  rcases (show (J \ D).card = 2 ∨ (J \ D).card = 3 by omega) with h | h
  · exact two_extras f w h hn
  exact one_extra f w h hn

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
