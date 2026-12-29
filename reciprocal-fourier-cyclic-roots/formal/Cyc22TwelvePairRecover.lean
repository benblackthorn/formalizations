module

public import Cyc22TwelvePairSigns
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace DoubleIndex
variable {V : Shore} (c : ColumnFrame V)

/-- Two missing residues translated by the doubled residue. -/
@[expose] def offsets : Finset K := {c.a-c.u,c.b-c.u}

theorem available (x : K) :
    x ∈ keys V 0 ∪ keys V 1 ↔ x-c.u ∉ offsets c := by
  rw [c.full]
  simp [offsets,not_or]

theorem offset_pair : offsets c ∈ Finset.powersetCard 2 ((Finset.univ : Finset K).erase 0) := by
  apply Finset.mem_powersetCard.mpr
  have hn := (available c c.u).mp (Finset.mem_union.mpr (Or.inl c.double_mem.1))
  rw [sub_self] at hn
  refine ⟨fun i hi => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,?_⟩
  · exact fun e => hn (e ▸ hi)
  · exact Finset.card_eq_two.mpr
      ⟨c.a-c.u,c.b-c.u,fun h => c.apart (by simpa using h),rfl⟩

theorem read_col {z : Col} (he : cols z = V) :
    z.1 = c.u ∧ z.2.1.val = offsets c ∧ colour c z.2.2 := by
  have hp := col_pair z
  rw [he,c.doubled] at hp
  have hu : z.1 = c.u := by simpa using hp.symm
  have ha (x : K) : x-c.u ∉ offsets c ↔ x-c.u ∉ z.2.1.val := by
    rw [← available]
    have hh := col_full z x
    rwa [he,hu] at hh
  refine ⟨hu,?_,?_⟩
  · ext y
    have h := ha (y+c.u)
    rw [add_sub_cancel_right] at h
    exact ⟨fun hy => not_not.mp (fun hn => (h.mp hn) hy),
      fun hy => not_not.mp (fun hn => (h.mpr hn) hy)⟩
  · intro x hx
    obtain ⟨hn,h⟩ := Finset.mem_erase.mp hx
    have same (e : Fin 2) (hxe : x ∈ keys V e) : up (keySign V x) =
        bit z.2.2 * chi (x-c.u) := by
      have hj := (slot_sign c hx e).mp hxe
      rw [← he,in_cols,hu] at hxe
      exact hj.symm.trans (hxe.resolve_left hn).2
    exact (Finset.mem_union.mp h).elim (same 0) (same 1)

theorem both_parities (e : Fin 2) : c.u ∈ keys V e := by
  rcases bits e with rfl | rfl
  · exact c.double_mem.1
  · exact c.double_mem.2

theorem col_inverse {b : Fin 2} (hb : colour c b) : ∃ z : Col, cols z = V := by
  let s : Holes := ⟨offsets c,offset_pair c⟩
  let z : Col := (c.u,s,b)
  refine ⟨z,by_keys ?_⟩
  intro e
  ext x
  rw [in_cols]
  change (x = c.u ∨ (x-c.u ∉ offsets c ∧ bit e = bit b * chi (x-c.u))) ↔ _
  by_cases hx : x = c.u
  · rw [hx]
    exact iff_of_true (Or.inl rfl) (both_parities c e)
  rw [or_iff_right hx, ← available]
  constructor
  · rintro ⟨h,he⟩
    have hs : x ∈ c.singles := Finset.mem_erase.mpr ⟨hx,h⟩
    exact (slot_sign c hs e).mpr (he.trans (hb x hs).symm)
  · intro he
    have h : x ∈ keys V 0 ∪ keys V 1 := by
      rcases bits e with rfl | rfl
      · exact Finset.mem_union.mpr (Or.inl he)
      · exact Finset.mem_union.mpr (Or.inr he)
    have hs : x ∈ c.singles := Finset.mem_erase.mpr ⟨hx,h⟩
    exact ⟨h,((slot_sign c hs e).mp he).trans (hb x hs)⟩

theorem cols_injective : Function.Injective cols := by
  intro z y he
  obtain ⟨d⟩ := build_cols y
  obtain ⟨a,b,e⟩ := read_col d he
  obtain ⟨f,g,h⟩ := read_col d (z:=y) rfl
  exact Prod.ext (a.trans f.symm)
    (Prod.ext (Subtype.ext (b.trans g.symm)) (colour_unique d e h))

end DoubleIndex

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
