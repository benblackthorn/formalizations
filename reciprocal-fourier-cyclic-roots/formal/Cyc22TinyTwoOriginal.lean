module

public import Cyc22TinyTwoStripe

public section

open Cyc22.Shared93 renaming Key → Z

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny.Original
open scoped BigOperators Classical

open Cyc22Tiny11.TwoHits

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Only the original orientation: width three in time and five in frequency. -/
theorem skip_two (hq : IsPrimitiveRoot q 22)
    (cv : V.card = 10) (cw : (Aᶜ).card = 10)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) (Aᶜ))
    (d : Bool) (short : (layer V d).card = 3) (wide : width (Aᶜ) = 5)
    (u : (paired V).card = 2) (v : (paired (Aᶜ)).card = 0) : False := by
  have hx := present (A := A) one two
  obtain ⟨a,b,c,ab,ac,bc,sites,sa,solo⟩ := locations d short u
  obtain ⟨k,vac⟩ := vacant_key cw
  have eq := ordered_equations hq hx one v d ab ac bc sites sa solo vac
  have split := nonconstant_mask cw wide v vac
  have out (l : Z) (hl : l ∈ paired (Vᶜ)) : a ≠ l ∧ b ≠ l ∧ c ≠ l := by
    have off := site_off V d l hl
    rw [sites] at off
    refine ⟨?_,?_,?_⟩
    · intro h; exact off (h ▸ Finset.mem_insert_self _ _)
    · intro h; exact off (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · intro h
      exact off (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))
  obtain ⟨t⟩ := Trace.triple (holes cv u)
  exact Cyc22Tiny11.TwoHits.impossible eq split ab ac (Ne.symm bc) out
    t.ha t.hb t.hc t.ab t.ac t.bc

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny.Original
end
