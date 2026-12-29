module

public import Cyc22SevenBand
public import Cyc22PaleyEightNoSpareAllowed
import Cyc22PaleyEightNoSpareCriterion

/-!
# Genuine insertion sites inherit the existing ten-column parent restrictions
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Lift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open EightField.NoSpare
attribute [local instance] primeFact

/-- Actual physical sites yielding a positive extension; no choice of relation. -/
@[expose] noncomputable def extensions (q : C22ProjectiveRoot) (U V : Shore) :
    Finset (Fin 22) :=
  Finset.univ.filter (fun c => c ∉ V ∧ (U,insert c V) ∈ positiveSites q 8 10)

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem necessary (hc : (U,V) ∈ positiveSites q 8 9)
    {c : Fin 22} (h : c ∈ extensions q U V) :
    c ∉ V ∧ allowed U (insert c V) := by
  obtain ⟨hx, hw⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨A, B, hdep⟩ := positive_solution hw
  have hn : (insert c V).card = 10 := by
    rw [positiveSites, Finset.mem_filter] at hw
    exact (mem_shape.mp hw.1).2
  exact ⟨hx, must_allow hc (Finset.subset_insert c V) hdep hn⟩

/-- Inclusion in the frozen deletion family is exactly existence of an extension
on the same two masks. -/
theorem deleted_iff_lift (hc : (U,V) ∈ positiveSites q 8 9) :
    (U,V) ∈ EightField.deleted ↔ (extensions q U V).Nonempty := by
  have hV : V.card = 9 := by
    rw [positiveSites, Finset.mem_filter] at hc
    exact (mem_shape.mp hc.1).2
  rw [EightField.deleted_iff q]
  constructor
  · rintro ⟨_, W, hs, hw⟩
    have hW : W.card = 10 := by
      rw [positiveSites, Finset.mem_filter] at hw
      exact (mem_shape.mp hw.1).2
    have hdiff : (W \ V).card = 1 := by rw [Finset.card_sdiff_of_subset hs, hW, hV]
    obtain ⟨c, he⟩ := Finset.card_eq_one.mp hdiff
    have hh : c ∈ W \ V := by rw [he]; exact Finset.mem_singleton_self _
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hh
    have heq : insert c V = W := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact hin
        · exact hs h
      rw [Finset.card_insert_of_notMem hout, hV, hW]
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout, by rw [heq]; exact hw⟩⟩
  rintro ⟨c, h⟩
  exact ⟨hV, insert c V, Finset.subset_insert c V, (Finset.mem_filter.mp h).2.2⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Lift
end
