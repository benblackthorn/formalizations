module

public import Cyc22ReversePatterns

/-! The reverse field reduces to one overlap exception or three actual no-overlap row patterns. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- Keep the full label sets, rather than just an isomorphism type. -/
abbrev OriginalPattern (U : Shore) : Prop :=
  ∃ (s t : Fin 2) (r d : F), s ≠ t ∧ d ≠ 0 ∧
    Layout (pulled r d (keys U s)) (pulled r d (keys U t)) ∧
    Pattern (pulled r d (keys U t)) ∧
    (pulled r d (keys U s)).image (fun x => r+d*x) = keys U s ∧
    (pulled r d (keys U t)).image (fun x => r+d*x) = keys U t

theorem original_patterns (hp : (U,V) ∈ positiveSites q 9 10)
    (hm : majority U = 5) (hu : doubles U = 0) : OriginalPattern U := by
  have hr := (shape_and_rank hp).1
  have ht := key_total U
  have hh := (key_majority U).trans hm
  have hd := key_sizes U
  obtain ⟨ha,hb⟩ := actual_pencils hp hm hu
  have split : ∃ s t : Fin 2, s ≠ t ∧ (keys U s).card = 5 ∧ (keys U t).card = 4 ∧
      (keys U s ∪ keys U t).card = 9 ∧ SignedPencil (keys U s) (keys U t) 7 2 ∧
      (SignedPencil (keys U s) (keys U t) 6 3 ∨ SignedPencil (keys U s) (keys U t) 8 1) := by
    by_cases hs : (keys U 0).card = 5
    · refine ⟨0,1,by decide,hs,by omega,by omega,orient (by decide) (by decide) (.inl ha),?_⟩
      exact hb.imp (fun h => orient (by decide) (by decide) (.inl h))
        (fun h => orient (by decide) (by decide) (.inl h))
    refine ⟨1,0,by decide,by omega,by omega,by rw [Finset.union_comm]; omega,
      orient (by decide) (by decide) (.inr ha),?_⟩
    exact hb.imp (fun h => orient (by decide) (by decide) (.inr h))
      (fun h => orient (by decide) (by decide) (.inr h))
  obtain ⟨s,t,hst,h₀,h₁,hc,hp₁,hp₂⟩ := split
  obtain ⟨r,d,hne,hL⟩ := normalized_layout h₀ h₁ hc
  refine ⟨s,t,r,d,hst,hne,hL,?_,restore r _ hne,restore r _ hne⟩
  apply classify hL (pull_signed r hne (by decide) hp₁)
  exact hp₂.imp (fun h => pull_signed r hne (by decide) h)
    (fun h => pull_signed r hne (by decide) h)

/-- Written complex exclusions and word converses remain separate.
No assumed classification, shift representative or population. -/
theorem reverse_split (hp : (U,V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1)) :
    (U,V) ∈ positiveSites q 9 10 ∧ majority U = 5 ∧
      ((doubles U = 0 ∧ (majority V = 8 ∨ majority V = 7) ∧ OriginalPattern U) ∨
       (doubles U = 1 ∧ majority V = 7)) := by
  obtain ⟨h,m⟩ := reverse_iff.mp hp
  refine ⟨h,m,?_⟩
  rcases size_cases h m with ⟨v,u⟩ | ⟨v,u⟩ | ⟨v,u⟩
  · exact .inl ⟨u,.inl v,original_patterns h m u⟩
  · exact .inl ⟨u,.inr v,original_patterns h m u⟩
  exact .inr ⟨u,v⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
