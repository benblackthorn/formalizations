module

import Cyc22OneRepeatCircularActual
public import Cyc22BandEightOneRepeatPhysicalModTransport
public import RFW8DisjointScalarParity
import RFW8DoubleCorrectionParity
import RFCentralQuartetAffineFixed

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open RF.CyclicRootRoles.At22.OneRepeatCircular (Terms evalTerms detTerms)
open RF.Central11.CoefficientSaturation

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
open scoped BigOperators

private def w8DoubleMain (h z : K) : Terms :=
  ((exclusiveTerms (-1) h (-1) 1 z ++ exclusiveTerms 1 h (-1) 1 z).map
    fun p => (p.1,p.2/2))

private def w8LeftUnit (h z : K) : Terms :=
  if z = -1 then [(100+(100-h.val),-1)] else []

private def w8RightUnit (h z : K) : Terms :=
  if z = 1 then [(100+(100-10*h.val),1)] else []

private theorem w8_double_entry (w : ℂ) (h z : K) :
    evalTerms w (exclusiveTerms (-1) h (-1) 1 z ++
      exclusiveTerms 1 h (-1) 1 z ++ correctionTerms h (-1) 1 z) =
      2*evalTerms w (w8DoubleMain h z)+
        11*evalTerms w (w8LeftUnit h z++w8RightUnit h z) := by
  by_cases hl : z = -1 <;> by_cases hr : z = 1
  · exfalso
    exact (by decide : (-1 : K)≠1) (hl.symm.trans hr)
  all_goals
    simp [exclusiveTerms,correctionTerms,w8DoubleMain,w8LeftUnit,w8RightUnit,
      evalTerms,hl,hr,show (-1 : K) ≠ 1 by decide, show (1 : K) ≠ -1 by decide,
      show (-1 : K).val=10 by decide,
      show (1 : K).val=1 by decide]
    ring

private theorem w8_del_image (z : Fin 5 → K) (hz : Function.Injective z) (i : Fin 5) :
    Finset.univ.image (fun j : Fin 4 => z (i.succAbove j)) =
      (Finset.univ.image z).erase (z i) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
    intro e
    exact (by decide : ∀ i : Fin 5,∀ j : Fin 4,i.succAbove j≠i) i j (hz e)
  · intro hx
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
    have ne : l≠i := fun e => (Finset.mem_erase.mp hx).1 (congrArg z e)
    obtain ⟨j,hj⟩ :=
      (by decide : ∀ i l : Fin 5,l≠i → ∃ j : Fin 4,i.succAbove j=l) i l ne
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg z hj⟩

private theorem w8_image_ascending (S : Finset K) {n : ℕ} (hs : S.card=n) :
    Finset.univ.image (fun i : Fin n => (ascendingKeys S hs i).val) = S := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (ascendingKeys S hs i).property
  · intro h
    obtain ⟨i,hi⟩ := (ascendingKeys S hs).surjective ⟨x,h⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

private theorem w8_shift_keys (h : K) :
    ((100+(100-h.val) : ℕ) : K)=200-h ∧
    ((100+(100-10*h.val) : ℕ) : K)=200+h := by
  have bound : h.val<11 := h.val_lt
  have h₁ : h.val≤100 := by omega
  have h₂ : 10*h.val≤100 := by omega
  constructor
  · rw [Nat.cast_add,Nat.cast_sub h₁,ZMod.natCast_zmod_val]
    ring
  · rw [Nat.cast_add,Nat.cast_sub h₂,Nat.cast_mul,ZMod.natCast_zmod_val]
    have hc : (10 : K) = -1 := by decide
    rw [Nat.cast_ofNat, Nat.cast_ofNat, hc]
    ring

/-- Exact parity shape forced by primitive integer constancy on the
actual historical centered disjoint-row normalization domain.
All affine column parameters are preserved. -/
theorem w8_disjoint_chart_parity_shape {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {A : OneRepeatNormalizedChart} (dom : A ∈ oneRepeatNormalizedCharts)
    (zero : A.circularIntegerZero) :
    ∃ (k : Fin 8) (u : Fin 4) (n : K), n≠0 ∧ k.val<4 ∧
      (u.val<2 ∨ k=3) ∧ A.Z=w8DisjointRow k ∧
      A.H=Finset.univ.image (fun i : Fin 4 => n*fixedLabel u i+A.h) := by
  classical
  obtain ⟨hz,ha,hconst⟩ := zero
  let z := fun i : Fin 5 => (ascendingKeys A.Z hz i).val
  let a := fun i : Fin 4 => (ascendingKeys A.H ha i).val
  have zi : Function.Injective z :=
    Subtype.val_injective.comp (ascendingKeys A.Z hz).injective
  have ai : Function.Injective a :=
    Subtype.val_injective.comp (ascendingKeys A.H ha).injective
  have zset : Finset.univ.image z=A.Z := w8_image_ascending A.Z hz
  have aset : Finset.univ.image a=A.H := w8_image_ascending A.H ha
  have rows := (normalized_chart_cases dom).1
  have tab : oneRepeatNormalizedRows = Finset.univ.image w8DisjointRow := by
    rw [oneRepeatNormalizedRows_literal]
    decide
  rw [tab] at rows
  obtain ⟨k,_,kr⟩ := Finset.mem_image.mp rows
  have endpoints : (-1 : K) ∈ w8DisjointRow k ∧ (1 : K) ∈ w8DisjointRow k := by
    fin_cases k <;> decide
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp
    (show (-1 : K) ∈ Finset.univ.image z by rw [zset,← kr]; exact endpoints.1)
  obtain ⟨r,_,hr⟩ := Finset.mem_image.mp
    (show (1 : K) ∈ Finset.univ.image z by rw [zset,← kr]; exact endpoints.2)
  let zp := fun i : Fin 4 => z (l.succAbove i)
  let zm := fun i : Fin 4 => z (r.succAbove i)
  have inject (i : Fin 5) : Function.Injective i.succAbove :=
    (by decide : ∀ l : Fin 5,Function.Injective l.succAbove) i
  have pi : Function.Injective zp := zi.comp (inject l)
  have mi : Function.Injective zm := zi.comp (inject r)
  obtain ⟨mp0,mm0,pcode,mcode⟩ := w8_disjoint_row_codes k
  obtain ⟨σ,σrd⟩ := w8_affine_label_order zp
    (fun j => w8DisjointPlusScale k*fixedLabel (w8DisjointPlusTag k) j+3) pi
    (by rw [show Finset.univ.image zp=(Finset.univ.image z).erase (z l)
      from w8_del_image z zi l,zset,← kr,hl,pcode])
  obtain ⟨τ,τrd⟩ := w8_affine_label_order zm
    (fun j => w8DisjointMinusScale k*fixedLabel (w8DisjointMinusTag k) j+8) mi
    (by rw [show Finset.univ.image zm=(Finset.univ.image z).erase (z r)
      from w8_del_image z zi r,zset,← kr,hr,mcode])
  obtain ⟨u,n,c,ω,hn,ar⟩ := quartet_affine_fixed a ai
  let full (i : Fin 5) := exclusiveTerms (-1) A.h (-1) 1 (z i) ++
    exclusiveTerms 1 A.h (-1) 1 (z i) ++ correctionTerms A.h (-1) 1 (z i)
  let left (i : Fin 5) := w8LeftUnit A.h (z i)
  let right (i : Fin 5) := w8RightUnit A.h (z i)
  let main (i : Fin 5) := w8DoubleMain A.h (z i)
  have constant : RF.CyclicRootRoles.At22.OneRepeatCircular.constantBuckets
      (detTerms 5 (w8TermBorder z a full)) := by
    change RF.CyclicRootRoles.At22.OneRepeatCircular.constantBuckets
      (detTerms 5 (circularBorder A.h (-1) 1 z a))
    simpa only [show (10 : K) = -1 by decide] using hconst
  have parity := w8_double_correction_parity hw z a full main left right
    (fun i => w8_double_entry w A.h (z i)) constant
  have bl := w8_single_correction_bank hw z a left l (100+(100-A.h.val)) (-1)
    (by simp [left,w8LeftUnit,hl])
    (fun i ne => by
      have hx : z i≠-1 := fun e => ne (zi (e.trans hl.symm))
      simp [left,w8LeftUnit,hx])
  have br := w8_single_correction_bank hw z a right r (100+(100-10*A.h.val)) 1
    (by simp [right,w8RightUnit,hr])
    (fun i ne => by
      have hx : z i≠1 := fun e => ne (zi (e.trans hr.symm))
      simp [right,w8RightUnit,hx])
  have epsL : ((-1 : ℤ)^((l : ℕ)+(Fin.last 4 : Fin 5).val) * (-1))=1 ∨
      ((-1 : ℤ)^((l : ℕ)+(Fin.last 4 : Fin 5).val) * (-1))= -1 := by
    fin_cases l <;> decide
  have epsR : ((-1 : ℤ)^((r : ℕ)+(Fin.last 4 : Fin 5).val) * 1)=1 ∨
      ((-1 : ℤ)^((r : ℕ)+(Fin.last 4 : Fin 5).val) * 1)= -1 := by
    fin_cases r <;> decide
  have pe (j : K) :
      (minorBank zp a (j-(200-A.h)))%2 =
        (minorBank zm a (j-(200+A.h)))%2 := by
    have e := parity j
    rw [bl,br] at e
    change _ % 2 = _ % 2 at e
    rcases w8_shift_keys A.h with ⟨sL,sR⟩
    rw [sL,sR] at e
    rcases epsL with el | el <;> rcases epsR with er | er <;>
      rw [el,er] at e <;> simp only [one_mul, neg_mul] at e <;>
      simp only [zp, zm] <;> omega
  have aeq : a = fun i => n*fixedLabel u (ω i)+c := funext ar
  have zpe : zp = fun i => w8DisjointPlusScale k*
      fixedLabel (w8DisjointPlusTag k) (σ i)+3 := funext σrd
  have zme : zm = fun i => w8DisjointMinusScale k*
      fixedLabel (w8DisjointMinusTag k) (τ i)+8 := funext τrd
  let d := (c-A.h)/n
  have gate (x : K) :
      (fixedVector (w8DisjointPlusTag k) u
        ((x-d)*(w8DisjointPlusScale k)⁻¹))%2 =
      (fixedVector (w8DisjointMinusTag k) u
        ((x+d)*(w8DisjointMinusScale k)⁻¹))%2 := by
    have rd := pe (200+n*x)
    rw [zpe,zme,aeq,
      w8_affine_quartet_parity hw _ _ _ _ _ _ mp0 hn σ ω,
      w8_affine_quartet_parity hw _ _ _ _ _ _ mm0 hn τ ω] at rd
    have eL :
        (200+n*x-(200-A.h)-4*3*c)*(w8DisjointPlusScale k*n)⁻¹ =
          (x-d)*(w8DisjointPlusScale k)⁻¹ := by
      dsimp [d]
      rw [show (4*3 : K)=1 by decide]
      field_simp
      ring
    have eR :
        (200+n*x-(200+A.h)-4*8*c)*(w8DisjointMinusScale k*n)⁻¹ =
          (x+d)*(w8DisjointMinusScale k)⁻¹ := by
      dsimp [d]
      rw [show (4*8 : K)= -1 by decide]
      field_simp
      ring
    rw [eL,eR] at rd
    exact rd
  obtain ⟨ks,dc,ut⟩ := w8_disjoint_parity_shapes k u d gate
  have ch : c=A.h := sub_eq_zero.mp ((div_eq_zero_iff.mp dc).resolve_right hn)
  refine ⟨k,u,n,hn,ks,ut,kr.symm,?_⟩
  rw [← aset,aeq,ch]
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨ω i,Finset.mem_univ _,rfl⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨ω.symm i,Finset.mem_univ _,by simp⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
end
