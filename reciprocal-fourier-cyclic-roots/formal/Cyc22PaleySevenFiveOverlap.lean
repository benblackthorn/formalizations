module

public import Cyc22PaleySevenFiveCubic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- Surviving three single positions in one parity. -/
abbrev branch (z l : F) : Keys := {z+l,z+2*l,z-3*l}

/-- Branch enlarged by the site at the specified scaled offset. -/
abbrev tag (z l h : F) : Keys := insert (z+h*l) (branch z l)

theorem tag_center (z l : F) : tag z l 0 = red true z l := by
  simp [tag,branch,red]

theorem branch_x (k l : F) : SixField.X k l = branch (k+3*l) l := by
  change ({k,k+4*l,k+5*l} : Keys) = _
  ext i
  simp only [branch,Finset.mem_insert,Finset.mem_singleton,
    show k+3*l+l = k+4*l by ring,show k+3*l+2*l = k+5*l by ring,
    show k+3*l-3*l = k by ring]
  tauto

theorem branch_y (k l : F) : SixField.Y k l = branch (k+3*l) (-l) := by
  change ({k+l,k+2*l,k+6*l} : Keys) = _
  ext i
  simp only [branch,Finset.mem_insert,Finset.mem_singleton,
    show k+3*l+ -l = k+2*l by ring,show k+3*l+2*(-l) = k+l by ring,
    show k+3*l-3*(-l) = k+6*l by ring]
  tauto

/-- Restriction to zero or the two signed radii four and five. -/
abbrev Reserved (h : F) := h = 0 ∨ h = 4 ∨ h = 5 ∨ h = -4 ∨ h = -5

theorem reserve_key {z l h : F} (hp : z+h*l ∉ branch z l) (hn : z+h*l ∉ branch z (-l)) :
    Reserved h := by
  have bound : ∀ r : F, Reserved r ∨
      r = 1 ∨ r = 2 ∨ r = -3 ∨ r = -1 ∨ r = -2 ∨ r = 3 := by decide
  rcases bound h with he | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he
  · exact (hp (by simp [branch])).elim
  · exact (hp (by simp [branch])).elim
  · exact (hp (by simp [branch,sub_eq_add_neg])).elim
  · exact (hn (by simp [branch])).elim
  · exact (hn (by simp [branch])).elim
  exact (hn (by simp [branch,sub_eq_add_neg])).elim

variable {P N : Keys} {U V : Shore} {q : C22ProjectiveRoot}

theorem overlap_chart (hp : P.card = 4) (hn : N.card = 4) (hd : (P ∩ N).card = 1)
    (ha : SixField.Fault 5 2 P N) :
    ∃ z l h : F, l ≠ 0 ∧ Reserved h ∧ P = tag z l h ∧ N = tag z (-l) (-h) := by
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hd
  have hm : r ∈ P ∩ N := by rw [hr]; simp
  obtain ⟨h₀,h₁⟩ := Finset.mem_inter.mp hm
  have ep : (P.erase r).card = 3 := by rw [Finset.card_erase_of_mem h₀,hp]
  have en : (N.erase r).card = 3 := by rw [Finset.card_erase_of_mem h₁,hn]
  obtain ⟨g⟩ := contact hp hn ha
  obtain ⟨k,l,hl,hx,hy⟩ := SixField.cubic_chart ep en (common_face g h₀ h₁)
  rw [branch_x] at hx
  rw [branch_y] at hy
  let z := k+3*l
  let h := (r-z)/l
  have e : z+h*l = r := by rw [show h*l = r-z from div_mul_cancel₀ _ hl]; ring
  refine ⟨z,l,h,hl,reserve_key (z := z) (l := l) ?_ ?_,?_,?_⟩
  · rw [e]
    exact hx ▸ Finset.notMem_erase r P
  · rw [e]
    exact hy ▸ Finset.notMem_erase r N
  · rw [tag,e,← hx,Finset.insert_erase h₀]
  rw [tag,neg_mul_neg,e,← hy,Finset.insert_erase h₁]

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
