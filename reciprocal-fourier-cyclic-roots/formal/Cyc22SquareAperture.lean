module

public import Cyc22NonfitPhysicalGeometry
public import Cyc22RectFirstRead

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

theorem selected_fit {p : Cell} (h : p ∈ selected) : capacity p := by
  obtain ⟨g,d,v⟩ := (selected_iff p).mp h
  have z := Over.overlap_bound p.1
  have x := (figures p.1).1
  exact ⟨by linarith, by linarith⟩

theorem selected_sizes {p : Cell} (h : p ∈ selected) :
    4≤p.1.card ∧ 1≤low p.1 ∧ low p.1<low p.2 ∧
    shared p.2<low p.1 ∧ p.1.card=p.2.card := by
  obtain ⟨g,d,v⟩ := (selected_iff p).mp h
  have x := (figures p.1).1
  obtain ⟨y,s,_⟩ := figures p.2
  have h1 : 1 ≤ low p.1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) v)
  have h2 : low p.1 < low p.2 := by linarith
  have h3 := Nat.succ_le_of_lt h2
  have h4 := Nat.succ_le_of_lt d
  exact ⟨by linarith, h1, h2, v, g⟩

theorem selected_original (m : ℕ) (p : Cell) :
    p ∈ admitted m m ↔ p ∈ selected ∧ p.1.card=m := by
  rw [admitted_iff]
  constructor
  · intro h
    have a := h.1
    have b := h.2.1
    have r := (first_read p).mp (by rw [a,b]; exact h)
    exact ⟨(selected_iff p).mpr ⟨a.trans b.symm,r.2⟩,a⟩
  · rintro ⟨h,g⟩
    obtain ⟨a,s⟩ := (selected_iff p).mp h
    have r := (first_read p).mpr ⟨selected_fit h,s⟩
    rw [←a,g] at r
    exact r

end Regular

end Grading

end Cyc22.Rect
