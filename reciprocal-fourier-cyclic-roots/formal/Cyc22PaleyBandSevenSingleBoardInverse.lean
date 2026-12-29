module

public import Cyc22PaleyBandSevenSingleBoardMark

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Board

/-- Read the marked value at the cell matching the query. -/
@[expose] def inspect (p : Cells F) (m : Bits) (x : F) : ℤ :=
  if p.a = x then m.a else if p.b = x then m.b else if p.c = x then m.c
  else if p.d = x then m.d else if p.e = x then m.e else if p.f = x then m.f else m.g

/-- Recover the subset of board points with unit marks. -/
@[expose] def restore (p : Cells F) (m : Bits) :=
  (points p).filter (fun x => inspect p m x = 1)

variable {p : Cells F} {N L : Keys} {m : Bits}

theorem inspect_binary (hm : Binary m) (p : Cells F) (x : F) :
    UnitBit (inspect p m x) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := hm
  unfold inspect
  split_ifs <;> assumption

theorem inspect_all (h : Clean p) (m : Bits) : slide p (inspect p m) = m := by
  simp only [Clean,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  obtain ⟨⟨ab,ac,ad,ae,af,ag⟩,⟨bc,bd,be,bf,bg⟩,⟨cd,ce,cf,cg⟩,
    ⟨de,df,dg⟩,⟨ef,eg⟩,fg⟩ := h
  rw [coordinates]
  simp [slide,inspect,ab,ac,ad,ae,af,ag,bc,bd,be,bf,bg,cd,ce,cf,cg,de,df,dg,ef,eg,fg]

theorem restore_sub (p : Cells F) (m : Bits) : restore p m ⊆ points p :=
  Finset.filter_subset _ _

theorem mark_restore (h : Clean p) (hm : Binary m) :
    mark p (restore p m) = m := by
  refine Eq.trans ?_ (inspect_all h m)
  refine slide_congr fun x hx => ?_
  have hv := inspect_binary hm p x
  unfold UnitBit at hv
  rw [stamp,restore]
  simp only [Finset.mem_filter]
  split_ifs with hy
  · exact hy.2.symm
  · have hu : inspect p m x ≠ 1 := fun he => hy ⟨hx,he⟩
    omega

theorem mark_unique (hn : N ⊆ points p) (hl : L ⊆ points p)
    (he : mark p N = mark p L) : N = L := by
  have h (x : F) (hx : x ∈ points p) : stamp N x = stamp L x := by
    rw [coordinates] at he
    simp only [mark,slide] at he
    obtain ⟨ha,hb,hc,hd,hu,hf,hg⟩ := he
    simp only [points,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  ext x
  by_cases hx : x ∈ points p
  · rw [← stamp_one N x,← stamp_one L x,h x hx]
  · exact ⟨fun h => (hx (hn h)).elim,fun h => (hx (hl h)).elim⟩

theorem restore_mark (h : Clean p) (hn : N ⊆ points p) :
    restore p (mark p N) = N :=
  mark_unique (restore_sub _ _) hn (mark_restore h (mark_binary _ _))

end Board

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
