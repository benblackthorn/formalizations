module

public import Cyc22TwelveSingleSevenTests

/-! Each address reconstructs the original ordered pair. The inverse recovers the complete
  address, including the separately assigned exceptional parity. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (Row)

/-- Address comprising row data, a missing residue and a sign code. -/
abbrev Address := Row × K × StampCode

/-- Pair of row and column sets reconstructed from a coded address. -/
@[expose] noncomputable def decode (a : Address) : Masks :=
  (rowOf a.1 (omittedKeys a.2.2), colOf a.1 a.2.1 (word a.2.2))

theorem decode_label (a : Address) :
    Labelled (decode a).1 (decode a).2 a.1 a.2.1 (omittedKeys a.2.2) (word a.2.2) :=
  built _ _ (omitted_size_of_code a.2.2) (word_polar a.2.2)

theorem decode_injective : Function.Injective decode := by
  intro a b he
  have ha := decode_label a
  rw [he] at ha
  obtain ⟨ho,hz,hC,hs⟩ := label_unique ha (decode_label b)
  exact Prod.ext ho (Prod.ext hz (word_unique (t := a.2.2) (u := b.2.2) hC hs))

theorem decode_mem (q : C22ProjectiveRoot) (a : Address) : decode a ∈ branch q 7 0 := by
  obtain ⟨k,b,hg⟩ := word_good a.2.2
  exact admissible a.1 a.2.1 (omitted_size_of_code a.2.2) (word_polar a.2.2) hg
    (word_four q a.2.2)

theorem decode_onto {q : C22ProjectiveRoot} {p : Masks} (hp : p ∈ branch q 7 0) :
    ∃ a, decode a = p := by
  rcases p with ⟨U,V⟩
  obtain ⟨h9,h10,_,h7,h0,_⟩ := physical_iff.mp hp
  obtain ⟨o,r,ho⟩ := choose_row h9 h7
  obtain ⟨c⟩ := one_hole h10 h0
  have hr := (mem_active.mp (mem_branch.mp hp).1).2.2.2.1
  have hf := (original_four q r c).mp hr
  obtain ⟨t,ht,hs⟩ := read_code r.omitted_size (classify hp r c) hf
  refine ⟨(o,c.z,t),?_⟩
  change (rowOf o (omittedKeys t),colOf o c.z (word t)) = (U,V)
  exact label_read ⟨r,c,ho,rfl,ht.symm,hs⟩

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
