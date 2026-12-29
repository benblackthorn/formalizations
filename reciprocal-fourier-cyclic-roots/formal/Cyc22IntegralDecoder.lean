module

public import Cyc22IntegralAnchored

/-! The exact two coordinate readings at the boundary of the physical and affine vocabularies. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement renaming c22OrbitSite_ext → crt_ext

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter

/-- Only a one-site decoder identity. Neither the orbit conclusion nor an
invariance, loss, or count assumption occurs in this guard. -/
structure Decoder : Prop where
  residue : ∀ i : Fin 22, c22ActualSiteResidue i = (i.val : F)
  parity : ∀ i : Fin 22, (c22ActualSiteParity i).val = i.val % 2

/-- Occupied residues on a specified parity slice. -/
@[expose] def cuts (W : Shore) (b : ZMod 2) : Keys :=
  occupied (slice W b)

theorem Decoder.compare (a : Decoder) (W : Shore) {s : Fin 2} {b : ZMod 2}
    (hb : b.val = s.val) : keys W s = cuts W b := by
  have he : side W s = slice W b := by
    apply Finset.ext
    intro i
    rw [side, Finset.mem_filter, mem_slice]
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro h
      apply val_injective
      dsimp only
      rw [read_bit, hb, ← a.parity, h]
    · intro h
      apply Fin.ext
      rw [a.parity, ← read_bit, h, hb]
  rw [keys, cuts, occupied, he]
  have heq : c22ActualSiteResidue = c22OrbitResidue := funext a.residue
  rw [heq]

theorem Decoder.even (a : Decoder) (W : Shore) : keys W 0 = cuts W 0 :=
  a.compare W rfl

theorem Decoder.odd (a : Decoder) (W : Shore) : keys W 1 = cuts W 1 :=
  a.compare W rfl

theorem cuts_at (W : Shore) {b : ZMod 2} (i : Fin 22)
    (hb : c22OrbitParity i = b) (hi : (i.val : F) ∈ cuts W b) : i ∈ W := by
  obtain ⟨j, hj, hr⟩ := (mem_occupied _ _).mp hi
  obtain ⟨hW, hp⟩ := (mem_slice _ _ _).mp hj
  have he : j = i := crt_ext hr (hp.trans hb.symm)
  exact he ▸ hW

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
  renaming even_zero → parity_zero

theorem parity_one {i : Fin 22} (hn : ¬ i.val % 2 = 0) : c22OrbitParity i = 1 :=
  (bit_cases _).resolve_left (fun e => hn ((parity_zero i).mp e))

theorem cuts_union (W : Shore) : cuts W 0 ∪ cuts W 1 = occupied W := by
  apply Finset.ext
  intro x
  rw [Finset.mem_union, cuts, cuts, mem_occupied, mem_occupied, mem_occupied]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    all_goals exact ⟨i, ((mem_slice _ _ _).mp hi).1, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases bit_cases (c22OrbitParity i) with he | he
    · exact Or.inl ⟨i, (mem_slice _ _ _).mpr ⟨hi, he⟩, rfl⟩
    · exact Or.inr ⟨i, (mem_slice _ _ _).mpr ⟨hi, he⟩, rfl⟩

theorem cuts_slope_zero (W : Shore) (b c : ZMod 2) :
    cuts (turn (0, c) W) (b + c) = cuts W b := by
  have e := turn_slice (0, c) W b
  change slice (turn (0, c) W) (b + c) = _ at e
  rw [cuts, e, turn_occupied]
  simp [slope_zero, cuts]

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
