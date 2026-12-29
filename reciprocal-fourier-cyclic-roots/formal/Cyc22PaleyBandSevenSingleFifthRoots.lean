module

public import Cyc22PaleyBandSevenSingleChartCut
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Five residues with fifth power one modulo eleven. -/
@[expose] def unity : Keys := {1,3,4,5,9}

theorem unity_iff (x : F) : x ∈ unity ↔ x^5 = 1 := by
  have he : (x-1)*(x-3)*(x-4)*(x-5)*(x-9) = x^5-1 := by
    have char11 : (11 : F) = 0 := by decide
    linear_combination
      (-2*x^4+16*x^3-58*x^2+93*x-49)*char11
  rw [← sub_eq_zero,← he]
  simp only [unity,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc]

variable {K : Keys} {k : F}

theorem half_nonzero (h : Half K) : 0 ∉ K := by
  obtain ⟨e,he,hh⟩ := h
  intro hz
  rw [← (hh 0).mp hz] at he
  simp at he

theorem scaled_unity (h : Half K) (hk : k ∈ K) :
    K = unity.image (fun x => x*k) := by
  have hn : k ≠ 0 := fun he => half_nonzero h (he ▸ hk)
  obtain ⟨e,_,hh⟩ := h
  have he := (hh k).mp hk
  ext z
  constructor
  · intro hz
    refine Finset.mem_image.mpr ⟨z/k,(unity_iff _).mpr ?_,div_mul_cancel₀ _ hn⟩
    rw [div_pow,(hh z).mp hz,← he,div_self (pow_ne_zero _ hn)]
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [hh,mul_pow,(unity_iff x).mp hx,one_mul,he]

theorem unity_sum {R : Type} [AddCommMonoid R] (f : F → R) :
    ∑ j ∈ unity, f j = f 1 + (f 3 + (f 4 + (f 5 + f 9))) := by
  rw [unity,Finset.sum_insert (by decide : (1 : F) ∉ ({3,4,5,9} : Keys)),
    Finset.sum_insert (by decide : (3 : F) ∉ ({4,5,9} : Keys)),
    Finset.sum_insert (by decide : (4 : F) ∉ ({5,9} : Keys)),
    Finset.sum_insert (by decide : (5 : F) ∉ ({9} : Keys)),Finset.sum_singleton]

theorem unity_size : unity.card = 5 := by
  simpa using unity_sum (fun _ => (1 : ℕ))

theorem half_total (h : Half K) (hk : K.card = 5) : (∑ x ∈ K, x) = 0 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  have hn : x ≠ 0 := fun he => half_nonzero h (he ▸ hx)
  have hi : Function.Injective (fun u : F => u*x) := fun _ _ => mul_right_cancel₀ hn
  rw [scaled_unity h hx,Finset.sum_image hi.injOn,unity_sum]
  have char11 : (11 : F) = 0 := by decide
  linear_combination 2*x*char11

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
