module

public import Cyc22DigitsLabelCentralFlatQuadScaled

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {l m : Four ℤ} {j w : ℕ}

/-- Indexed certificate; the equations are finite and integral.
The centre's support mark is second, never exchanged implicitly. -/
abbrev Ticket (y t : Quartet) (l m : Four ℤ) (j w : ℕ) :=
  ¬ (clear4 l ∧ clear4 m) ∧ mass4 l = 0 ∧ signedZeros y l m = positions t ∧
    used4 l m + j = 4 ∧ (if mass4 m = 0 then 1 else 0 : ℕ) = w

theorem ticket_word (q : C22ProjectiveRoot) (d : Bool) (r : F) (ha : a ≠ 0)
    (p : Ticket y t l m j w) :
    Quiet4 q d (shift4 r a y) (positions (shift4 r a t)) (tint (ink q d a) l m) ∧
    (∀ x, residual4 q (tone d) (shift4 r a y) (tint (ink q d a) l m) x = 0 ↔
      x ∈ positions (shift4 r a t)) ∧
    (total4 (tint (ink q d a) l m) = 0 ↔ w = 1) := by
  obtain ⟨hn,h₀,he,_,hw⟩ := p
  have hh (x : F) :
      residual4 q (tone d) (shift4 r a y) (tint (ink q d a) l m) x = 0 ↔
        x ∈ positions (shift4 r a t) := by
    rw [tint_iff q d r ha y h₀,he,shift_sites]
  refine ⟨⟨tint_ne q d ha hn,fun x hx => (hh x).mpr hx⟩,hh,?_⟩
  rw [tint_sum,ink_zero q d ha,and_iff_right h₀,← hw]
  by_cases eh : mass4 m = 0 <;> simp [eh]

theorem ticket_paid (q : C22ProjectiveRoot) (b c : Bool) (h : F) (d : Bool)
    (r : F) (ha : a ≠ 0) (hy : Separated y) (ht : Separated t)
    (p : Ticket y t l m j w) :
    let y' := shift4 r a y
    let t' := shift4 r a t
    grid b c h d y' t' ∈ sectorMasks q 5 ∧
    lineBin q (grid b c h d y' t') = (j,w) ∧ (w = 1 → CentreZero q d y' t') := by
  classical
  obtain ⟨hz,he,h₀⟩ := ticket_word q d r ha p
  have hy' := shift_clean r ha hy
  have ht' := four_sites (shift_clean r ha ht)
  refine ⟨(five_form q b c h d ht' hy').mpr ⟨_,hz⟩,?_,fun hw => ⟨_,hz,h₀.mpr hw⟩⟩
  have hk : weight4 (tint (ink q d a) l m) + j = 4 := by
    rw [tint_used q d ha]; exact p.2.2.2.1
  have hv := quiet4_read b c h ht' hy' hz (tint_steady q d a l m) he hk
  have hw : (if total4 (tint (ink q d a) l m) = 0 then 1 else 0 : ℕ) = w := by
    by_cases hm : mass4 m = 0
    · have ha' : 1 = w := by simpa only [ite_eq_left hm] using p.2.2.2.2
      rw [ite_eq_left (h₀.mpr ha'.symm),ha']
    have ha' : 0 = w := by simpa only [ite_eq_right hm] using p.2.2.2.2
    rw [ite_eq_right (mt h₀.mp (by omega)),ha']
  rw [ht',Nat.sub_self,zero_add,hw] at hv
  exact hv

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
