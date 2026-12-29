module

public import Cyc22TwelveSingleSevenRecoverRow
public import Cyc22TwelveSingleSevenRecoverColumn

/-! The sole chart relation is bijective up to the deliberately unread sign at zero. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (Row)

/-- Realization of the given labels by compatible row and column coordinates. -/
@[expose] def Labelled (U V : Shore) (o : Row) (z : K) (C : Finset K) (s : K → ℂ) : Prop :=
  ∃ (r : RowFrame U) (c : Hole V), Aligned o r ∧ c.z = z ∧ r.omissions = C ∧
    ∀ v : K, v ≠ 0 → stamp r c v = s v

theorem built (o : Row) (z : K) {C : Finset K} {s : K → ℂ} (hc : C.card = 4)
    (hs : Polar s) : Labelled (rowOf o C) (colOf o z s) o z C s := by
  obtain ⟨r,hr,he⟩ := built_row o hc
  obtain ⟨c,hz⟩ := built_column o z hs
  exact ⟨r,c,hr,hz,he,read_stamp hr hz⟩

variable {U V : Shore} {o o' : Row} {z z' : K} {C C' : Finset K} {s s' : K → ℂ}

theorem label_read (h : Labelled U V o z C s) :
    (rowOf o C, colOf o z s) = (U,V) := by
  obtain ⟨r,c,hr,rfl,rfl,hs⟩ := h
  exact Prod.ext (read_row hr) (read_column hr c hs)

theorem label_unique (h : Labelled U V o z C s) (h' : Labelled U V o' z' C' s') :
    o = o' ∧ z = z' ∧ C = C' ∧ ∀ v : K, v ≠ 0 → s v = s' v := by
  obtain ⟨r,c,hr,hz,hC,hs⟩ := h
  obtain ⟨r',c',hr',hz',hC',hs'⟩ := h'
  have ho := same_row hr hr'
  subst o'
  refine ⟨rfl,hz.symm.trans ((same_hole c c').trans hz'),
    hC.symm.trans ((original_omissions hr hr').trans hC'),?_⟩
  intro v hv
  rw [← hs v hv, ← hs' v hv, stamp, stamp, hr.scale, hr'.scale, same_hole c c']

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
