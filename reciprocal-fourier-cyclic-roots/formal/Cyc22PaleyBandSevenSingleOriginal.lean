module

public import Cyc22PaleyBandSevenSingleBack
import Mathlib.Data.Finset.BooleanAlgebra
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

/-- Frequency keys rescaled by the inverse frame step. -/
@[expose] def rawK (i : Index) (K : Keys) := K.image (fun x => x/stepAt i)

theorem raw_freq (i : Index) (K : Keys) : rawK i (freq i K) = K := by
  rw [rawK,freq,Finset.image_image]
  have he (x : F) : stepAt i*x/stepAt i = x := by
    rw [mul_comm (stepAt i),mul_div_cancel_right₀ _ (stepAt_ne i)]
  simp only [Function.comp_def,he,Finset.image_id']

theorem freq_raw (i : Index) (K : Keys) : freq i (rawK i K) = K := by
  rw [rawK,freq,Finset.image_image]
  have he (x : F) : stepAt i*(x/stepAt i) = x := by
    rw [mul_comm (stepAt i),div_mul_cancel₀ _ (stepAt_ne i)]
  simp only [Function.comp_def,he,Finset.image_id']

/-- Short keys restored to the original frame coordinates. -/
@[expose] def rawN (i : Index) (N : Keys) := N.image (putBack i)

/-- Remaining keys outside the holes and short block restored to the original coordinates. -/
@[expose] def rawM (i : Index) (N : Keys) := ((holes i ∪ N)ᶜ).image (putBack i)

theorem rawN_mem (i : Index) (N : Keys) (x : F) : putBack i x ∈ rawN i N ↔ x ∈ N := by
  constructor
  · intro hx
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hx
    exact (putBack_inj i he) ▸ ht
  · exact fun hx => Finset.mem_image_of_mem _ hx

theorem rawM_mem (i : Index) (N : Keys) (x : F) :
    putBack i x ∈ rawM i N ↔ x ∉ holes i ∧ x ∉ N := by
  change putBack i x ∈ rawN i ((holes i ∪ N)ᶜ) ↔ _
  rw [rawN_mem,Finset.mem_compl,Finset.mem_union,not_or]

theorem rawM_eq (i : Index) (N : Keys) :
    rawM i N = (Parity.code i ∪ rawN i N)ᶜ := by
  ext x
  obtain ⟨t,rfl⟩ : ∃ t, putBack i t = x := ⟨_,putBack_undo i x⟩
  rw [rawM_mem,Finset.mem_compl,Finset.mem_union,rawN_mem,← restore_holes,not_or]

theorem large_restored {M N : Keys} (hd : Disjoint M N)
    {i : Index} (hi : (M ∪ N)ᶜ = Parity.code i) :
    rawM i (N.image (undo i)) = M := by
  rw [rawM_eq,← hi,rawN,restore_set]
  ext x
  rw [Finset.mem_compl,Finset.mem_union,not_or,Finset.mem_compl,not_not,
    Finset.mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,
    fun h => ⟨Or.inl h,fun h' => Finset.disjoint_left.mp hd h h'⟩⟩

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
