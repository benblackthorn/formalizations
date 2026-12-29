module

public import Cyc22TwelveEightRigidity

/-! The minority key is also a majority key; three omissions cannot form an antipodal pair. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {X : Keys} {t h : F}

theorem Frame.minority_in (fr : Frame U V X t h) (same : Same q V X t h) : t ∈ X := by
  by_contra n
  have sub : Xᶜ ⊆ ({t} : Keys) := by
    intro x hx
    apply Finset.mem_singleton.mpr
    by_contra ne
    have eq := same t (Finset.mem_compl.mpr n) x hx
    rw [sub_self] at eq
    exact zero_excluded (sub_ne_zero.mpr ne) eq
  have small := Finset.card_le_card sub
  rw [fr.holes, Finset.card_singleton] at small
  omega

theorem Frame.real_overlap (fr : Frame U V X t h) (same : Same q V X t h) :
    doubles U = 1 := by
  have e : X ∩ ({t} : Keys) = {t} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨And.right, fun hx => ⟨hx.symm ▸ fr.minority_in same, hx⟩⟩
  rw [← key_inter U]
  rcases fr.rows with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b, e, Finset.card_singleton]
  · rw [a, b, Finset.inter_comm, e, Finset.card_singleton]

theorem Frame.directions (fr : Frame U V X t h) :
    ∃ x ∈ Xᶜ, ∃ y ∈ Xᶜ, y - t ≠ x - t ∧ y - t ≠ -(x - t) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Xᶜ).card by rw [fr.holes]; decide)
  refine ⟨x, hx, ?_⟩
  by_contra no
  have sub : Xᶜ ⊆ ({x, t - (x - t)} : Keys) := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases eq : y - t = x - t
    · left
      simpa only [sub_add_cancel] using congrArg (fun u : F => u + t) eq
    · have op : y - t = -(x - t) := by
        by_contra bad
        exact no ⟨y, hy, eq, bad⟩
      right
      calc
        y = y - t + t := (sub_add_cancel _ _).symm
        _ = _ := by rw [op]; ring
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [fr.holes, Finset.card_singleton] at bound
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
