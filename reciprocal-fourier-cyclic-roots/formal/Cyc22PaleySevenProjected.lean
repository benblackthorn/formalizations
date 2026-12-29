module

public import Cyc22PaleySevenRestore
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

/-- Same signed ordered column word, both possible parity placements
and both 4+4 and 5+3; output is the actual full ten-column mask. -/
theorem restore_parent {q : C22ProjectiveRoot} {U V : Shore} {v : ColParam}
    (p : (U,V) ∈ positiveSites q 7 8) (hm : majority U = 6)
    (hv : V ⊆ colCode v) :
    (U,colCode v) ∈ positiveSites q 7 10 ∧ (U,V) ∈ twoShadow ∧
      extensions q U V = colCode v \ V ∧ (extensions q U V).card = 2 := by
  obtain ⟨r,e⟩ := lift_projected p hm hv
  have hp : (U,colCode v) ∈ positiveSites q 7 10 := e ▸ codes_positive q r v
  have hs : V.card = 8 := (mem_shape.mp (Finset.mem_filter.mp p).1).2
  have ht := (mem_twoShadow q).mpr ⟨hs,colCode v,hv,hp⟩
  obtain ⟨w,hw,h₁,h₂⟩ := recover_extensions ht q
  have hf := signed_parent (by omega) hw hv
  exact ⟨hp,ht,hf ▸ h₁,h₂⟩

theorem projected_iff {q : C22ProjectiveRoot} {U V : Shore}
    (p : (U,V) ∈ positiveSites q 7 8) :
    (U,V) ∈ twoShadow ↔ majority U = 6 ∧ ∃ v, V ⊆ colCode v := by
  constructor
  · intro h
    obtain ⟨_,W,hw,hp⟩ := (mem_twoShadow q).mp h
    have hm := (parent_stats hp).2.1
    obtain ⟨_,v,_,rfl⟩ := positive_has_codes hp
    exact ⟨hm,v,hw⟩
  · rintro ⟨hm,v,hv⟩
    exact (restore_parent p hm hv).2.1

/-- The only remaining intake for the majority-six branch: an actual
signed column projection. This is not supplied by the tally itself. -/
abbrev ColumnProjection (q : C22ProjectiveRoot) : Prop :=
  ∀ U V : Shore, (U,V) ∈ positiveSites q 7 8 → majority U = 6 →
    ∃ v, V ⊆ colCode v

theorem projected_count {q : C22ProjectiveRoot} (h : ColumnProjection q) :
    ((positiveSites q 7 8).filter (fun p => majority p.1 = 6)).card = 43560 := by
  rw [← twoShadow_count]
  apply congrArg (fun s : Finset Masks => s.card)
  apply Finset.ext
  rintro ⟨U,V⟩
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨p,hm⟩
    exact (projected_iff p).mpr ⟨hm,h U V p hm⟩
  · intro hp
    have p := shadow_sub q hp
    exact ⟨p,((projected_iff p).mp hp).1⟩

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
