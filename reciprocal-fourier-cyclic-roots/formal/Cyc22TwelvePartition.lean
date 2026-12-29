module

public import Cyc22TwelveWidth
public import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Active pairs with prescribed majority and number of doubled residues. -/
@[expose] def branch (q : C22ProjectiveRoot) (a d : ℕ) : Finset Masks :=
  (active q).filter fun p => majority p.1 = a ∧ doubles p.2 = d

theorem mem_branch {q : C22ProjectiveRoot} {p : Masks} {a d : ℕ} :
    p ∈ branch q a d ↔ p ∈ active q ∧ majority p.1 = a ∧ doubles p.2 = d :=
  Finset.mem_filter

theorem partition (q : C22ProjectiveRoot) :
    (active q).card =
      (branch q 8 0).card + ((branch q 7 0).card + (branch q 7 1).card) := by
  let r := (active q).filter fun p => ¬ majority p.1 = 8
  have he : ((active q).filter fun p => majority p.1 = 8) = branch q 8 0 := by
    ext p
    rw [Finset.mem_filter, mem_branch]
    constructor
    · rintro ⟨h,e⟩
      have := strict_size h
      exact ⟨h,e,by omega⟩
    · exact fun h => ⟨h.1,h.2.1⟩
  have cut : ∀ p, p ∈ r ↔ p ∈ active q ∧ ¬ majority p.1 = 8 :=
    fun _ => Finset.mem_filter
  have hs : (r.filter fun p => doubles p.2 = 0) = branch q 7 0 := by
    ext p
    rw [Finset.mem_filter, cut, mem_branch]
    constructor
    · rintro ⟨⟨h,g⟩,e⟩
      have := strict_size h
      exact ⟨h,by omega,e⟩
    · rintro ⟨h,g,e⟩
      exact ⟨⟨h,by omega⟩,e⟩
  have hd : (r.filter fun p => ¬ doubles p.2 = 0) = branch q 7 1 := by
    ext p
    rw [Finset.mem_filter, cut, mem_branch]
    constructor
    · rintro ⟨⟨h,g⟩,e⟩
      have := strict_size h
      exact ⟨h,by omega,by omega⟩
    · rintro ⟨h,g,e⟩
      exact ⟨⟨h,by omega⟩,by omega⟩
  have a := Finset.card_filter_add_card_filter_not (s := active q)
    (fun p => majority p.1 = 8)
  have b := Finset.card_filter_add_card_filter_not (s := r)
    (fun p => doubles p.2 = 0)
  rw [he] at a
  rw [hs,hd] at b
  rw [b]
  exact a.symm

/-- The three cardinal hypotheses are distinct open consumers, not evidence. -/
theorem twelve_of_branch_counts (q : C22ProjectiveRoot)
    (h8 : (branch q 8 0).card = 9680)
    (h7s : (branch q 7 0).card = 116160)
    (h7d : (branch q 7 1).card = 108900) :
    ((other q).filter fun p => 6 < majority p.1).card = 9680 + 152460 + 72600 := by
  change (active q).card = _
  have h := partition q
  rw [h8,h7s,h7d] at h
  exact h

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
