module

public import Cyc22BandEight54Words
public import Cyc22BandEight54PhysicalMean
public import Cyc22BandEight54Rejection
public import Cyc22BandEight54Acceptance

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators
open NoHole64
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

variable {U V : Shore} {a : Fin 2}

theorem normalized_iff (sh : Shape U V a) (fit : Fits (U,V)) (q : C22ProjectiveRoot)
    (r : Fin 462) (s : Fin 2) (k : Fin 96) (z d c e : K)
    (hx : mount z d (longSet r) = keys U a)
    (hy : mount z d (shortSet s) = keys U (opp a))
    (hp : mount c e (P k) = keys V 0)
    (hn : mount c e (N k) = keys V 1) :
    (U,V) ∈ positiveSites q 8 8 ↔ (bank (wave q d e) (rows s r) (columns k)).det = 0 := by
  refine sh.transfer fit q (rows s r) (columns k) z d c e ?_ ?_ hp hn
  · unfold firstFive
    simpa only [rows,Fin.addCases_left,longSet] using hx
  · unfold lastThree
    simpa only [rows,Fin.addCases_right,shortSet] using hy

theorem realizes (q : C22ProjectiveRoot) (w : Ticket) :
    (w.row,w.col) ∈ positiveSites q 8 8 := by
  have e := normalized_iff w.shape w.fits q w.rid w.sid w.cid w.z w.d w.center w.e
    w.long.symm w.short.symm w.even.symm w.odd.symm
  exact e.mpr (accepted (wave_primitive q w.dne w.ene) w.idx)

private theorem lift_address (a : Fin 2) (z c : K) (R : RowScale) (C : ColScale)
    (r : Fin 462) (l : Fin 302) (h : address l = (C.1,R.1,r))
    (hx : mount z (factor R.2) (longSet r) = keys U a)
    (hy : mount z (factor R.2) (shortSet R.1) = keys U (opp a))
    (hp : mount c (factor C.2) (P C.1) = keys V 0)
    (hn : mount c (factor C.2) (N C.1) = keys V 1) :
    ∃ w : Ticket, w.pair = (U,V) := by
  let i : Fin (nRows (address l).2.1) := ⟨R.2.val,by rw [h]; exact R.2.isLt⟩
  let j : Fin (nCols (address l).1) := ⟨C.2.val,by rw [h]; exact C.2.isLt⟩
  let w : Ticket := (a,z,c,⟨l,i,j⟩)
  have hs : w.sid = R.1 := congrArg (fun t : Address => t.2.1) h
  have hc : w.cid = C.1 := congrArg Prod.fst h
  have hr : w.rid = r := congrArg (fun t : Address => t.2.2) h
  have hd : w.d = factor R.2 := rfl
  have he : w.e = factor C.2 := rfl
  refine ⟨w,Prod.ext ?_ ?_⟩
  · change w.row = U
    apply by_keys
    intro b
    rcases fork b a with eq | eq
    · rw [eq]
      change keys w.row w.bit = keys U a
      rw [w.long,hd,hr]
      exact hx
    · rw [eq]
      change keys w.row (opp w.bit) = keys U (opp a)
      rw [w.short,hd,hs]
      exact hy
  · change w.col = V
    apply by_keys
    intro b
    rcases bits b with rfl | rfl
    · rw [w.even,he,hc]
      exact hp
    · rw [w.odd,he,hc]
      exact hn

theorem recover (sh : Shape U V a) (fit : Fits (U,V)) (q : C22ProjectiveRoot)
    (hv : V.card = 8) (five : majority U = 5) (pos : (U,V) ∈ positiveSites q 8 8) :
    ∃ w : Ticket, w.pair = (U,V) := by
  have equal := sh.means fit q pos
  have ne := sh.different fit hv five
  obtain ⟨z,R,y⟩ := short_address _ sh.y
  obtain ⟨c,C,p,n⟩ := column_address _ _ sh.p sh.n equal ne
  obtain ⟨X,e⟩ := preimage (keys U a) z _ (small_ne R)
  have size := sh.x
  rw [← e,mount_card _ _ (small_ne R)] at size
  obtain ⟨r,hr⟩ := long_covers size
  rw [← hr] at e
  have zero := (normalized_iff sh fit q r R.1 C.1 z (factor R.2) c (factor C.2)
    e y p n).mp pos
  obtain ⟨l,h⟩ := address_needed (wave_primitive q (small_ne R) (slope_ne C)) C.1 R.1 r zero
  exact lift_address a z c R C r l h e y p n

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
