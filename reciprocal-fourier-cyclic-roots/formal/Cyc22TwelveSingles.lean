module

public import Cyc22TwelvePhysicalDouble
public import Cyc22TwelveGapRigid
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Sign determined by membership in the even column keys. -/
@[expose] def keySign (V : Shore) (x : K) : K :=
  if x ∈ keys V 0 then 1 else -1

theorem key_pm (V : Shore) (x : K) : Gap.pm (keySign V x) := by
  unfold keySign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem apart_element {T : Finset K} (h : 1 < T.card) (z : K) :
    ∃ x ∈ T, x ≠ z := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h
  by_cases e : x = z
  · exact ⟨y,hy,by rw [← e]; exact hxy.symm⟩
  · exact ⟨x,hx,e⟩

namespace ColumnFrame
variable {V : Shore} (c : ColumnFrame V)

/-- Column keys occurring in just one parity. -/
@[expose] def singles : Finset K := (keys V 0 ∪ keys V 1).erase c.u

theorem singles_size : c.singles.card = 8 := by
  have h := Finset.card_union_add_card_inter (keys V 0) (keys V 1)
  rw [key_total, key_inter, c.read_total, c.read_double] at h
  have hu : c.u ∈ keys V 0 ∪ keys V 1 :=
    Finset.mem_union.mpr (Or.inl c.double_mem.1)
  rw [singles, Finset.card_erase_of_mem hu]
  omega

theorem on_single {x : K} : x ∈ c.singles ↔ x ≠ c.u ∧ x ≠ c.a ∧ x ≠ c.b := by
  rw [singles,Finset.mem_erase,c.full]

theorem odd_only {x : K} (hx : x ≠ c.u) (he : x ∈ keys V 1) : x ∉ keys V 0 := by
  intro h
  have hm := Finset.mem_inter.mpr ⟨h,he⟩
  rw [c.doubled,Finset.mem_singleton] at hm
  exact hx hm

theorem opposite_signs (hm : majority V < 9) :
    (∃ x ∈ c.singles, keySign V x = 1) ∧
    (∃ y ∈ c.singles, keySign V y = -1) := by
  have h := (key_total V).trans c.read_total
  have k := key_majority V
  obtain ⟨x,hx,hxu⟩ := apart_element (T := keys V 0) (by omega) c.u
  obtain ⟨y,hy,hyu⟩ := apart_element (T := keys V 1) (by omega) c.u
  exact ⟨⟨x, Finset.mem_erase.mpr ⟨hxu,Finset.mem_union.mpr (Or.inl hx)⟩,
      by simp [keySign,hx]⟩, ⟨y,Finset.mem_erase.mpr ⟨hyu,Finset.mem_union.mpr (Or.inr hy)⟩,
      by simp [keySign,c.odd_only hyu hy]⟩⟩

end ColumnFrame

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
