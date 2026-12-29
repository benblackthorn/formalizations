module

public import Cyc22DigitsLabelCentralFlatJetDilation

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

open C22Digits.Center (scale_ne)
variable {y : Labels} {A B T : Keys} {j k : ℕ} {m n : Bool}

/-- Three labelled sites determine one C carrier, including
the possibility that two of their points are constant. -/
theorem CProof.unique (a : CProof y A j) (b : CProof y B k)
    (hy : Clean y) (ht : T.card = 3) (ha : T ⊆ A) (hb : T ⊆ B) : A = B := by
  obtain ⟨r,hr,rfl,_⟩ := a
  obtain ⟨s,hs,rfl,_⟩ := b
  obtain ⟨u,hu,hn⟩ := anchor hy ht
  exact (normal_focus hr hn (ha hu)).trans (normal_focus hs hn (hb hu)).symm

/-- Repeated positions do not charge an R incidence twice:
among the three labelled keys some two points differ. -/
theorem RProof.unique (a : RProof y A j m) (b : RProof y B k n)
    (hy : Clean y) (ht : T.card = 3) (ha : T ⊆ A) (hb : T ⊆ B) : A = B := by
  obtain ⟨r,s,hr,rfl,_⟩ := a
  obtain ⟨w,x,hw,rfl,_⟩ := b
  obtain ⟨u,hu,v,hv,hn⟩ := separated hy ht
  exact (chord_focus hr hn (ha hu) (ha hv)).trans (chord_focus hw hn (hb hu) (hb hv)).symm

variable (q : C22ProjectiveRoot) (b c : Bool) (h : F) (d : Bool)

/-- The chosen nonconstant anchor can lie outside the actual
omitted triple. The witness and its support use all eleven sites. -/
theorem CProof.full (p : CProof y A j) (hy : Clean y) (ht : T.card = 3) (ha : T ⊆ A) :
    lineBin q (pairedRow b T (Sites y),physicalColumn (c,h,d)) = (j,1) := by
  classical
  obtain ⟨r,hn,rfl,hb⟩ := p
  have hz : act ones (normal y r) = 0 := (axle_kills _ _).1
  have he (x : F) :
      residual q (tone d) y (normal y r) x = 0 ↔ x ∈ normalSet y r := by
    rw [residual,hz,sub_zero,mul_eq_zero,or_iff_right (scale_ne q (tone_ne d)),normal_mem]
  have hp : Quiet q d y T (normal y r) := ⟨hn,fun x hx => (he x).mpr (ha hx)⟩
  rw [quiet_read b c h ht hy hp (steady_normal q y r) he (slots_complement _),ite_eq_left hz]
  exact hb

theorem RProof.full (p : RProof y A j false) (hy : Clean y) (ht : T.card = 3)
    (ha : T ⊆ A) :
    lineBin q (pairedRow b T (Sites y),physicalColumn (c,h,d)) = (j,0) := by
  obtain ⟨r,s,_,rfl,hb,hc⟩ := p
  have hn : br (ray y r s) (point y r) ones ≠ 0 := mt hc.mp (by decide)
  exact (row_bill q b c h d ht hy hn (fun _ hx => chord_mem.mp (ha hx))).trans hb

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
