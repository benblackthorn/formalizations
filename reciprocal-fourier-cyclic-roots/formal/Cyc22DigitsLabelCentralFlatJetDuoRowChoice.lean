module

public import Cyc22DigitsLabelCentralFlatJetDuoPairRows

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

variable {s a r : F}

theorem straight_choice (hr : r ≠ 0) (ha : a ≠ 0)
    (hy : Sites y = Sites (changeThree s r (straight 1)))
    (ht : Sites t = Sites (changeThree s a skewBase))
    (hd : Disjoint (Sites y) (Sites t)) : RowChoice y t := by
  have hk := hy.trans (pair_ratio ha)
  have hp := straight_ratios (r/a) (div_ne_zero hr ha) (pair_pull ha hk ht hd)
  rw [coordinate_sites] at hk
  rcases hp with h|h
  · refine ⟨0,.inl ⟨s,a,ha,?_,ht⟩⟩
    rw [coordinate_sites]
    exact hk.trans (congrArg (changeKeys s a) h)
  refine ⟨1,.inl ⟨s,a,ha,?_,ht⟩⟩
  rw [coordinate_sites]
  exact hk.trans (congrArg (changeKeys s a) h)

theorem skew_choice (hr : r ≠ 0) (ha : a ≠ 0)
    (hy : Sites y = Sites (changeThree s a skewBase))
    (ht : Sites t = Sites (changeThree s r skewBase))
    (hd : Disjoint (Sites y) (Sites t)) : RowChoice y t := by
  have hk := ht.trans (pair_ratio ha)
  have hp := skew_ratios (r/a) (div_ne_zero hr ha) (pair_pull ha hy hk hd)
  rcases hp with h|h|h
  · rw [h] at hk
    exact ⟨2,.inl ⟨s,a,ha,hy,hk⟩⟩
  · have hv : a/r = 5 := by
      apply (div_eq_iff hr).mpr
      have he := (div_eq_iff ha).mp h
      rw [he,← mul_assoc,show (5 : F)*9 = 1 by decide,one_mul]
    have hz := hy.trans (pair_ratio hr)
    rw [hv] at hz
    exact ⟨2,.inr ⟨s,r,hr,ht,hz⟩⟩
  rw [h,show changeThree 0 (-1) skewBase = -skewBase by
    funext i; simp [changeThree,changeKey]] at hk
  exact ⟨3,.inl ⟨s,a,ha,hy,hk⟩⟩

theorem row_choice (hy : Clean y) (ht : Clean t) (hm : mean t = mean y)
    (hd : Disjoint (Sites y) (Sites t)) : RowChoice y t := by
  obtain ⟨e,r,hr,h₁⟩ := seed_exists hy
  obtain ⟨f,a,ha,h₂⟩ := seed_exists ht
  rw [hm] at h₂
  cases e <;> cases f
  · exact skew_choice ha hr h₁.symm h₂.symm hd
  · exact (straight_choice ha hr h₂.symm h₁.symm hd.symm).rev
  · exact straight_choice hr ha h₁.symm h₂.symm hd
  rw [← h₁,← h₂] at hd
  have h (d : F) : mean y ∈ Sites (changeThree (mean y) d (seedRow true)) := by
    simp [changeThree,changeKey,seedRow,straight]
  exact False.elim (Finset.disjoint_left.mp hd (h r) (h a))

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
