module

public import Cyc22DigitsLabelCentralFlatJetDuoBasis

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → poles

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

/-- Sum of the two upper marks. -/
abbrev topSum (X : DuoPlate) := X.u+X.v
/-- Sum of the two gap residues. -/
abbrev gapSum (X : DuoPlate) := X.h+X.k

theorem pair_sum {u' v' : F} (hu : u ≠ v) (hu' : u' ≠ v')
    (hp : ({u,v} : Keys) = {u',v'}) : u+v = u'+v' := by
  calc
    _ = ∑ x ∈ ({u,v} : Keys), x := by rw [Finset.sum_pair hu]
    _ = _ := by rw [hp,Finset.sum_pair hu']

theorem Same.sums (hs : Same X Z) (hx : X.Cleanly) (hz : Z.Cleanly) :
    X.topSum = Z.topSum ∧ X.gapSum = Z.gapSum :=
  ⟨pair_sum hx.2.2.uv hz.2.2.uv hs.2.2.1,
    pair_sum hx.2.2.hk hz.2.2.hk hs.2.2.2.1⟩

variable {w z : Tag} {s a r d S A R D : F}

theorem pole_total (r : F) (hd : d ≠ 0) : (∑ x ∈ changeKeys r d poles, x) = 2*r := by
  rw [changeKeys,Finset.sum_image (change_inj r hd).injOn,
    poles,Finset.sum_pair (by decide : (1 : F) ≠ -1)]
  unfold changeKey
  ring

theorem pole_parameters (hd : d ≠ 0) (hD : D ≠ 0)
    (he : changeKeys r d poles = changeKeys R D poles) : r = R ∧ (d = D ∨ d = -D) := by
  have hr : r = R := by
    apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
    rw [← pole_total r hd,he,pole_total R hD]
  subst R
  have hm := (change_mem r hd (x := 1) (N := poles)).mpr (by decide)
  rw [he] at hm
  exact ⟨rfl,by simpa [poles,changeKeys,changeKey] using hm⟩

theorem sums_top (X : DuoPlate) (s a r d : F) :
    (X.travel s a r d).topSum = 2*r+d*X.topSum := by
  unfold topSum travel changeKey
  ring

theorem sums_gap (X : DuoPlate) (s a r d : F) :
    (X.travel s a r d).gapSum = 2*r+d*X.gapSum := by
  unfold gapSum travel changeKey
  ring

/-- Ordered tags use (10,2), (8,1), (2,3) and the
three reversed vectors. None is the negative of another. -/
theorem distinct_tag (w z : Tag) :
    ((tagged w).topSum = (tagged z).topSum →
     (tagged w).gapSum = (tagged z).gapSum → w = z) ∧
    ¬ ((tagged w).topSum = -(tagged z).topSum ∧
       (tagged w).gapSum = -(tagged z).gapSum) := by
  obtain ⟨l,b⟩ := w
  obtain ⟨m,c⟩ := z
  fin_cases l <;> fin_cases m <;> cases b <;> cases c <;> decide

theorem tags_recovered (hd : d ≠ 0) (hD : D ≠ 0)
    (he : changeKeys r d poles = changeKeys R D poles)
    (ht : 2*r+d*(tagged w).topSum = 2*R+D*(tagged z).topSum)
    (hg : 2*r+d*(tagged w).gapSum = 2*R+D*(tagged z).gapSum) :
    w = z ∧ r = R ∧ d = D := by
  obtain ⟨rfl,hs⟩ := pole_parameters hd hD he
  have hu := add_left_cancel ht
  have hv := add_left_cancel hg
  rcases hs with h|h
  · subst D
    exact ⟨(distinct_tag w z).1 (mul_left_cancel₀ hd hu)
      (mul_left_cancel₀ hd hv),rfl,rfl⟩
  rw [h,neg_mul,neg_eq_iff_eq_neg,← mul_neg] at hu hv
  exact False.elim ((distinct_tag w z).2
    ⟨mul_left_cancel₀ hD hu,mul_left_cancel₀ hD hv⟩)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
