module

public import Cyc22SquareTenAnchors

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

variable {q : ℂ} {p : Cell}

theorem sample_rows {r k : Bool} {u : Z} {w : Frame.MapKey}
    {P Y B M N : Finset Z}
    (hq : IsPrimitiveRoot q 22) (hit : p ∈ plate q)
    (a : p.1 = Frame.put r (P,Y)) (b : p.2=translated k u M N)
    (short : Y=push w B) :
    ∃ H : Finset Z, H.card=P.card ∧ p.1=coast r w H B ∧ Sample q w H B M N := by
  obtain ⟨H,m,n⟩ := recover w P
  have row : p.1=coast r w H B := by
    rw [a,short,←m]; rfl
  have del := (exact_rows hq ((plate_iff q p).mp hit).1).mp hit
  rw [row,b] at del
  exact ⟨H,n,row,shift_read hq del⟩

theorem from_pair (hq : IsPrimitiveRoot q 22) (hit : p ∈ plate q)
    (small : low p.1=2) (dis : shared p.2=0)
    (width : low p.2=4 ∨ low p.2=5) : p ∈ population false := by
  obtain ⟨a,b⟩ := width_cards ((plate_iff q p).mp hit).1
  obtain ⟨r,P,Y,row,len,num⟩ := lay_row _ a
  obtain ⟨k,u,M,N,col,m,apart⟩ := normalizeApart b dis
  obtain ⟨w,eq⟩ := locate2 Y (len.trans small)
  obtain ⟨H,card,pin,s⟩ := sample_rows hq hit row col eq
  have h : H.card=3 := by omega
  have l : ({0,1}:Finset Z).card=2 := by decide
  rcases width with n|n
  · exact False.elim (apart.reject s hq h l (m.trans n))
  obtain ⟨cl,pair⟩ := apart.two s hq h l (m.trans n)
  have exactH := pair.panel_eq cl hq h
  obtain ⟨j,back⟩ := restore_bits cl k u
  have original : p=chart false r j w u := by
    apply Prod.ext
    · rw [pin,exactH]; rfl
    · exact col.trans back
  exact original.symm ▸ chart_mem false r j w u

theorem from_triple (hq : IsPrimitiveRoot q 22) (hit : p ∈ plate q)
    (small : low p.1=3) (limit : shared p.2≤1)
    (width : low p.2=5) : p ∈ population true := by
  obtain ⟨a,b⟩ := width_cards ((plate_iff q p).mp hit).1
  obtain ⟨r,P,Y,row,len,num⟩ := lay_row _ a
  obtain ⟨w,t,eq⟩ := locate3 Y (len.trans small)
  have l : (triple t).card = 3 := by cases t <;> decide
  by_cases dis : shared p.2=0
  · obtain ⟨k,u,M,N,col,m,apart⟩ := normalizeApart b dis
    obtain ⟨H,card,pin,s⟩ := sample_rows hq hit row col eq
    have h : H.card=4 := by omega
    obtain ⟨cl,line⟩ := apart.three s hq h l (m.trans width)
    obtain ⟨tag,exactH⟩ := line.panel_eq cl hq h
    obtain ⟨j,back⟩ := restore_bits cl k u
    have original : p=chart true r j w u := by
      apply Prod.ext
      · rw [pin,tag,exactH]; rfl
      · exact col.trans back
    exact original.symm ▸ chart_mem true r j w u
  · obtain ⟨k,u,M,N,d,e,col,m,o⟩ := normalizeRepeat b (by omega)
    obtain ⟨H,card,_,s⟩ := sample_rows hq hit row col eq
    exact False.elim (o.reject s hq (by omega) l (m.trans width))

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
