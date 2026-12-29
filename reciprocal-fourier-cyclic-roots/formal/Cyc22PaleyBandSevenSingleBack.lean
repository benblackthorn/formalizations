module

public import Cyc22PaleyBandSevenSingleFrame
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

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

/-- Normalized residue obtained by undoing the indexed translation and step. -/
@[expose] def undo (i : Index) (x : F) := (x-i.1)/stepAt i

theorem putBack_undo (i : Index) (x : F) : putBack i (undo i x) = x := by
  rw [putBack,undo,mul_comm (stepAt i),div_mul_cancel₀ _ (stepAt_ne i)]
  ring

theorem undo_putBack (i : Index) (x : F) : undo i (putBack i x) = x :=
  putBack_inj i (putBack_undo i (putBack i x))

theorem restore_set (i : Index) (N : Keys) :
    (N.image (undo i)).image (putBack i) = N := by
  rw [Finset.image_image]
  simp only [Function.comp_def,putBack_undo,Finset.image_id']

theorem undo_card (i : Index) (N : Keys) : (N.image (undo i)).card = N.card := by
  rw [← Finset.card_image_of_injective (N.image (undo i)) (putBack_inj i),restore_set]

theorem undo_mem (i : Index) (N : Keys) (x : F) :
    x ∈ N.image (undo i) ↔ putBack i x ∈ N := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    rwa [putBack_undo]
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,undo_putBack i x⟩

theorem restore_holes (i : Index) (x : F) :
    x ∈ holes i ↔ putBack i x ∈ Parity.code i := by
  rw [index_image]
  constructor
  · exact fun hx => Finset.mem_image_of_mem _ hx
  · intro hx
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hx
    exact (putBack_inj i he) ▸ ht

/-- Frequency set multiplied by the indexed step. -/
@[expose] def freq (i : Index) (K : Keys) := K.image (fun x => stepAt i*x)

theorem freq_card (i : Index) (K : Keys) : (freq i K).card = K.card :=
  Finset.card_image_of_injective K (frequency_inj i)

theorem freq_nonzero {K : Keys} (i : Index) (hz : 0 ∉ K) : 0 ∉ freq i K := by
  intro h
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
  exact hz (((mul_eq_zero.mp he).resolve_left (stepAt_ne i)) ▸ hx)

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
