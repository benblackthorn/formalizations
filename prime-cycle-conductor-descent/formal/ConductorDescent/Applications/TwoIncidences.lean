module

public import ConductorDescent.Applications.DifferenceCounts
import ConductorDescent.Applications.TableCentres
import ConductorDescent.Applications.Rectification
import ConductorDescent.Applications.UniqueCorner

/-!
# One or two incidences are impossible

The support of two pooled difference tables has at most the sum of
the shorter lengths if all multiplicities are divisible by five.
If either table covers that support, the interval argument gives a
point of pooled multiplicity one or two. Otherwise the common part
would have two distinct centres of reflection.
-/

public section

namespace ConductorDescent

variable {S T U V : Finset (ZMod 29)}

private theorem proper_support (hs : S.card = 5) (ht : T.card = 4 ∨ T.card = 5)
    (hu : U.card = 5) (hv : V.card = 4 ∨ V.card = 5)
    (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d) :
    ¬ differenceSet U V ⊆ differenceSet S T := by
  intro hsub
  have he := union_size hs hu h
  rw [Finset.union_eq_left.mpr hsub] at he
  have hspan := small_difference_span hs ht (by omega)
  have hne := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (five_differences hs ht))
  obtain ⟨d, hd, hc⟩ := sparse_corner hspan hne
  have h₁ := hc S T (Finset.Subset.refl _)
  have h₂ := hc U V hsub
  have := differenceCount_pos.mpr hd
  have := h d
  omega

/-- Two directed slot incidences at order twenty-nine cannot have all
their pooled lag counts divisible by five. Either shorter block may
be punctured. -/
theorem two_incidences (hs : S.card = 5) (ht : T.card = 4 ∨ T.card = 5)
    (hu : U.card = 5) (hv : V.card = 4 ∨ V.card = 5) :
    ¬ ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d := by
  intro h
  have h' : ∀ d, 5 ∣ differenceCount U V d + differenceCount S T d := by
    intro d
    rw [add_comm]
    exact h d
  obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp (proper_support hu hv hs ht h')
  obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp (proper_support hs ht hu hv h)
  have hl := (union_size hs hu h).trans (show T.card + V.card ≤ 10 by omega)
  have h₁ := common_centre hs ht hl h ha ha'
  rw [Finset.union_comm] at hl
  have h₂ := common_centre hu hv hl h' hb hb'
  dsimp only at h₁ h₂
  rw [Finset.inter_comm] at h₂
  have he := unique_centre h₁.1 h₁.2.1 h₁.2.2 h₂.2.2
  exact hb' (he ▸ ha)

/-- A single directed incidence also fails the divisibility condition. -/
theorem one_incidence (hs : S.card = 5) (ht : T.card = 4 ∨ T.card = 5) :
    ¬ ∀ d, 5 ∣ differenceCount S T d := by
  intro h
  exact two_incidences hs ht hs ht (fun d => dvd_add (h d) (h d))

end ConductorDescent
