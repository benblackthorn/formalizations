module

public import Cyc22TwelveSingleSevenInterpolation
public import Cyc22TwelveSingleSevenLimit
public import Cyc22TwelvePartition
public import Cyc22ReverseChart
import Cyc22CenteredStrictCut
import Cyc22PaleySixFieldPascal

/-! The original strict cut and the transported pencil force both sign classes to have size four
  through six. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- Parity block translated from the hole and scaled by the inverse row step. -/
@[expose] noncomputable def block (r : RowFrame U) (c : Hole V) (e : Fin 2) : Finset K :=
  Reverse.pulled c.z r.w⁻¹ (keys V e)

theorem mem_block (r : RowFrame U) (c : Hole V) (e : Fin 2) (v : K) :
    v ∈ block r c e ↔ c.z + r.w⁻¹ * v ∈ keys V e :=
  Reverse.mem_pulled

theorem block_size (r : RowFrame U) (c : Hole V) (e : Fin 2) :
    (block r c e).card = (keys V e).card :=
  Reverse.pulled_card _ _ (inv_ne_zero r.unit)

theorem actual_blocks (h : (U,V) ∈ branch q 7 0) (r : RowFrame U) (c : Hole V) :
    Reverse.SignedPencil (block r c 0) (block r c 1) 7 2 ∧
    (block r c 0).card + (block r c 1).card = 10 ∧
    (block r c 0).card ≤ 6 ∧ (block r c 1).card ≤ 6 := by
  obtain ⟨hp,hu,hd⟩ := mem_branch.mp h
  obtain ⟨h9,h10,hf,hr,_⟩ := mem_active.mp hp
  change U.card = 9 at h9
  change V.card = 10 at h10
  change majority U = 7 at hu
  change doubles V = 0 at hd
  have small := EvenCenter.Upper.strict_physical q (U,V) hf hr
  change majority V + doubles U < U.card at small
  have hm₀ := (le_max_left (keys V 0).card (keys V 1).card).trans (key_majority V).le
  have hm₁ := (le_max_right (keys V 0).card (keys V 1).card).trans (key_majority V).le
  have ht := key_total V
  have hs := key_sizes V
  have hpencil : SixField.Fault 7 2 (keys V 0) (keys V 1) :=
    SixField.actual_fault (q := q) (U := U) (V := V) (by omega)
      hu.symm (by decide) (by omega) hr
  have hdirect : Reverse.SignedPencil (keys V 0) (keys V 1) 7 2 :=
    Reverse.orient (by decide) (by decide) (.inl hpencil)
  refine ⟨Reverse.pull_signed c.z (inv_ne_zero r.unit) (by decide) hdirect, ?_⟩
  rw [block_size, block_size]
  exact ⟨ht.trans h10, bounded_sign hdirect (by omega),
    bounded_sign (reverse_sign hdirect) (by omega)⟩

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
