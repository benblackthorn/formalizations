module

public import Cyc22PaleyBandSevenSingleSheets
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.BooleanAlgebra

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

namespace Count

/-- Gap frame index with the specified origin and step index. -/
@[expose] def gapAt (s : F × Fin 5) : Index :=
  (s.1,.inl (false,s.2))

/-- Set of all indices arising from gap frames. -/
@[expose] def gaps : Finset Index := Finset.univ.image gapAt

theorem gapAt_inj : Function.Injective gapAt := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  simpa [gapAt] using h

theorem gap_index (i : Index) : i ∈ gaps ↔ frameType i = .gap := by
  constructor
  · intro h
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  · rcases i with ⟨x,⟨b,j⟩|⟨b,j⟩⟩
    · cases b
      · exact fun _ => Finset.mem_image.mpr ⟨(x,j),Finset.mem_univ _,rfl⟩
      · intro h
        change Parity.Kind.straight = .gap at h
        cases h
    · cases b
      · intro h
        change Parity.Kind.sixth = .gap at h
        cases h
      · intro h
        change Parity.Kind.fifth = .gap at h
        cases h

theorem gap_size : gaps.card = 55 := by
  rw [gaps,Finset.card_image_of_injective _ gapAt_inj,Finset.card_univ,
    Fintype.card_prod,ZMod.card,Fintype.card_fin]

theorem index_count : Fintype.card Index = 330 := by
  change Fintype.card (F × ((Bool × Fin 5) ⊕ (Bool × Fin 10))) = 330
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,
    ZMod.card]

theorem count_across {f : Index → ℕ} {a b : ℕ}
    (h : ∀ i, f i = if frameType i = .gap then a else b) :
    (∑ i, f i) = 55*a + 275*b := by
  rw [← Finset.sum_add_sum_compl gaps f]
  refine congrArg₂ (· + ·) ?_ ?_
  · calc
      _ = ∑ _i ∈ gaps, a := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h,ite_eq_left ((gap_index i).mp hi)]
      _ = _ := by rw [Finset.sum_const,gap_size,smul_eq_mul]
  · calc
      _ = ∑ _i ∈ gapsᶜ, b := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h,ite_eq_right (fun e => Finset.mem_compl.mp hi ((gap_index i).mpr e))]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_compl,index_count,gap_size,smul_eq_mul]

end Count

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
