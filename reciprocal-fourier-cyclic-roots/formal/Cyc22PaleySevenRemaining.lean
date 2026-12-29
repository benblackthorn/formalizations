module

public import Cyc22PaleySevenExtension
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- Sites outside the column mask whose insertion leaves positive loss. -/
@[expose] def extensions (q : C22ProjectiveRoot) (U V : Shore) : Shore :=
  Finset.univ.filter fun i => i ∉ V ∧ 0 < loss q (sites (U,insert i V))

theorem recover_extensions (h : (U,V) ∈ twoShadow) (q : C22ProjectiveRoot) :
    ∃ v, V ⊆ colCode v ∧ extensions q U V = colCode v \ V ∧
      (extensions q U V).card = 2 := by
  obtain ⟨hv,W,hW,hp⟩ := (mem_twoShadow q).mp h
  obtain ⟨r,v,rfl,rfl⟩ := positive_has_codes hp
  have p := shadow_sub q h
  have he : extensions q (rowCode r) V = colCode v \ V := by
    apply Finset.ext
    intro i
    simp only [extensions,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    constructor
    · rintro ⟨hi,hl⟩
      obtain ⟨T,ht,hi',ht'⟩ := (extends_iff p i hi).mp hl
      obtain ⟨_,w,_,rfl⟩ := positive_has_codes ht'
      have e := signed_parent (by omega) ht hW
      exact ⟨e ▸ hi',hi⟩
    · rintro ⟨hi,hi'⟩
      exact ⟨hi',(extends_iff p i hi').mpr ⟨colCode v,hW,hi,hp⟩⟩
  refine ⟨v,hW,he,?_⟩
  rw [he,Finset.card_sdiff_of_subset hW,(col_stats v).1,hv]

/-- These are necessary shapes, not surviving or enumerated classes. -/
theorem shapes (p : (U,V) ∈ positiveSites q 7 8) :
    (majority U = 6 ∧ (majority V = 4 ∨ majority V = 5) ∧ doubles V = 0) ∨
    (majority U = 5 ∧ majority V = 4 ∧ doubles V ≤ 1) ∨
    (majority U = 4 ∧ majority V = 6 ∧ doubles U = 0 ∧ doubles V ≤ 2) := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp p
  obtain ⟨hu,hv⟩ : U.card = 7 ∧ V.card = 8 := mem_shape.mp hs
  obtain ⟨h₁,h₂,h₃⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  rw [ordered_rank p] at h₁ h₂ h₃
  obtain ⟨u₁,u₂,u₃⟩ := split_numbers U
  obtain ⟨v₁,v₂,v₃⟩ := split_numbers V
  omega

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
