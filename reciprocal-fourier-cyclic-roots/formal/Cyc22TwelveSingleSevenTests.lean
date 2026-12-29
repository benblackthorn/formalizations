module

public import Cyc22TwelveSingleSevenStampCode
import Cyc22TwelveSingleFlip
import Cyc22TwelveSingleShift
import Cyc22TwelveOrdinaryMoment

/-! Solve the actual four-point test on the three classified forms, keeping both exceptional
  labels distinct. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (signed_bit bit_surj)

theorem word_four (q : C22ProjectiveRoot) (t : StampCode) :
    Four q (omittedKeys t) (word t) := by
  cases t with
  | inl a =>
    exact (ordinary_iff q (C := a.2.val) (s := plainWord a.1)
      (ordinary_mem.mp a.2.property).1 (signed_bit a.1) (fun _ _ => rfl)).mpr a.2.property
  | inr m =>
    exact (shifted_iff q (s := movedWord m) agree_size (offset_ne m)
      (signed_bit m.2.1) (signed_bit m.2.2) (fun _ _ => rfl)).mpr rfl

theorem read_code {q : C22ProjectiveRoot} {C : Finset K} {s : K → ℂ}
    (hc : C.card = 4) (ha : Alternatives s) (hf : Four q C s) :
    ∃ t : StampCode, omittedKeys t = C ∧ ∀ v : K, v ≠ 0 → s v = word t v := by
  obtain ⟨a,hs,forms⟩ := ha
  obtain ⟨b,hb⟩ := bit_surj hs
  rcases forms with h|h|h
  · have ho := (ordinary_iff q hc hs h).mp hf
    refine ⟨.inl (b,⟨C,ho⟩),rfl,?_⟩
    intro v hv
    change s v = bit b * chi v
    rw [hb, h v hv]
  · obtain ⟨u,hu,hf'⟩ := h
    exact False.elim (no_flip q hc hu hs hf' hf)
  · obtain ⟨k,d,hk,hd,hw⟩ := h
    obtain ⟨j,hj⟩ := bit_surj hd
    have he := (shifted_iff q hc hk hs hd hw).mp hf
    let m : Moved := (⟨k, Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩⟩, b, j)
    refine ⟨.inr m,he.symm,?_⟩
    intro v hv
    change s v = if v = -k then bit j else bit b * chi (v+k)
    rw [hj, hb, hw v hv]

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
