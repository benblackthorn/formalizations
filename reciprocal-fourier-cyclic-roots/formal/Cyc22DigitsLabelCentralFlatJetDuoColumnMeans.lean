module

public import Cyc22DigitsLabelCentralFlatJetDuoCodebook
import Mathlib.Algebra.BigOperators.Ring.Finset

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- Three-key configuration with vanishing residue sum. -/
abbrev ZeroWord (X : DuoPlate) :=
  X.N.card = 3 ∧ (∑ x ∈ X.N, x) = 0

variable {s a r d S A R D : F}

theorem word_total (hx : X.ZeroWord) (r : F) (hd : d ≠ 0) :
    (∑ x ∈ changeKeys r d X.N, x) = 3*r := by
  rw [changeKeys,Finset.sum_image (change_inj r hd).injOn]
  simp only [changeKey,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    hx.1,Nat.cast_ofNat]
  rw [← Finset.mul_sum,hx.2,mul_zero,add_zero]

theorem column_means (hx : X.Cleanly) (hz : Z.Cleanly) (hx' : X.ZeroWord)
    (hz' : Z.ZeroWord) (ha : a ≠ 0) (hd : d ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0)
    (hs : Same (X.travel s a r d) (Z.travel S A R D)) :
    r = R ∧ d*X.topSum = D*Z.topSum ∧ d*X.gapSum = D*Z.gapSum := by
  have hn : changeKeys r d X.N = changeKeys R D Z.N := hs.2.2.2.2
  have hr : r = R := by
    apply mul_left_cancel₀ (by decide : (3 : F) ≠ 0)
    rw [← word_total hx' r hd,hn,word_total hz' R hD]
  subst R
  obtain ⟨ht,hg⟩ := hs.sums (hx.travel s ha r hd) (hz.travel S hA r hD)
  rw [sums_top,sums_top] at ht
  rw [sums_gap,sums_gap] at hg
  exact ⟨rfl,add_left_cancel ht,add_left_cancel hg⟩

theorem travel_mean (X : DuoPlate) (s : F) (ha : a ≠ 0) (r d : F) :
    mean (X.travel s a r d).t = mean (X.travel s a r d).y ↔ mean X.t = mean X.y := by
  change mean (changeThree s a X.t) = mean (changeThree s a X.y) ↔ _
  rw [change_mean,change_mean]
  exact ⟨fun he => mul_left_cancel₀ ha (add_left_cancel he),fun he => by rw [he]⟩

theorem placed_member (q : C22ProjectiveRoot) (hx : X.Cleanly) (hs : X.Silent)
    (hc : X.N.card = 3) (b c : Bool) (s : F) (ha : a ≠ 0) (r : F) (hd : d ≠ 0) :
    (X.travel s a r d).face b c ∈ sectorMasks q 4 := by
  apply (gate q b c (hx.travel s ha r hd) 4).mpr
  exact ⟨(travel_silent X s ha r hd).mpr hs,
    by rw [travel_size _ _ _ _ hd,hc]; decide⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
