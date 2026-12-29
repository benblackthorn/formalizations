module

public import Cyc22SquareEncoding
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Pairs of subsets drawn from the two complementary hosts. -/
@[expose] def boxes (C : Keys) : Finset Masks :=
  (host C).powerset ×ˢ (host (Cᶜ)).powerset

/-- Encode the masks by splitting their parity layers relative to the given residue set. -/
@[expose] def encode (C : Keys) (p : Masks) : Masks :=
  (pack (keys p.1 1) (C \ keys p.2 1),
   pack ((keys p.1 0)ᶜ) (keys p.2 1 \ C))

/-- Reconstruct the masks from the complementary and retained residue layers. -/
@[expose] def decode (C : Keys) (z : Masks) : Masks :=
  (pack ((keys z.2 0)ᶜ) (keys z.1 0),
   pack C ((C \ keys z.1 1) ∪ keys z.2 1))

theorem mem_boxes {C : Keys} {z : Masks} :
    z ∈ boxes C ↔ keys z.1 1 ⊆ C ∧ keys z.2 1 ⊆ Cᶜ := by
  rw [boxes,Finset.mem_product,Finset.mem_powerset,Finset.mem_powerset,sub_host,sub_host]

theorem encode_mem (C : Keys) (p : Masks) : encode C p ∈ boxes C := by
  rw [mem_boxes]
  simp only [encode,pack_odd]
  refine ⟨Finset.sdiff_subset,?_⟩
  intro x hx
  exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2

theorem decode_mem (C : Keys) (z : Masks) : decode C z ∈ fibre C := by
  rw [mem_fibre]
  exact pack_even _ _

theorem decode_encode {C : Keys} {p : Masks} (hp : p ∈ fibre C) :
    decode C (encode C p) = p := by
  have he := (mem_fibre (C := C) (p := p)).mp hp
  have h (D : Keys) : C \ (C \ D) ∪ D \ C = D := by
    rw [Finset.sdiff_sdiff_self_left,Finset.inter_comm,Finset.union_comm,
      Finset.sdiff_union_inter]
  simp only [decode,encode,pack_even,pack_odd,compl_compl,h,pack_keys]
  rw [← he,pack_keys]

private theorem recover_halves {C X Y : Keys} (hx : X ⊆ C) (hy : Y ⊆ Cᶜ) :
    C \ ((C \ X) ∪ Y) = X ∧ ((C \ X) ∪ Y) \ C = Y := by
  constructor
  · apply Finset.ext
    intro i
    rw [Finset.mem_sdiff,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro ⟨hc,hn⟩
      by_contra hi
      exact hn (Or.inl ⟨hc,hi⟩)
    · intro hi
      refine ⟨hx hi,?_⟩
      rintro (h | h)
      · exact h.2 hi
      · exact (Finset.mem_compl.mp (hy h)) (hx hi)
  · apply Finset.ext
    intro i
    rw [Finset.mem_sdiff,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro ⟨h,hn⟩
      exact h.elim (fun t => (hn t.1).elim) id
    · intro hi
      exact ⟨Or.inr hi,Finset.mem_compl.mp (hy hi)⟩

theorem encode_decode {C : Keys} {z : Masks} (hz : z ∈ boxes C) :
    encode C (decode C z) = z := by
  obtain ⟨hx,hy⟩ := mem_boxes.mp hz
  obtain ⟨h₁,h₂⟩ := recover_halves hx hy
  simp only [encode,decode,pack_even,pack_odd,compl_compl,h₁,h₂,pack_keys]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
