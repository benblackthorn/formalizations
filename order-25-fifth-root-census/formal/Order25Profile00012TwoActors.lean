module

public import Order25CheckedProfileTicket
public import Order25Profile00001Ordinary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm

/-! Count ordinary classes for profile 00012 using its two stabilizer elements. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open LegendrePairs.Order25.Lines.Orbit (Gamma Stable palette)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer OrdinaryFibre)
open scoped BigOperators
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The normalized cosets of the five fibre permutations in profile 00012. -/
abbrev Labels00012 := palette (printedProfile 3)

/-- The identity or the simultaneous swaps (0,1) and (2,4) with fibre map k ↦ 2 − k. -/
@[expose] def actor00012 : Fin 2 → Gamma :=
  ![(Equiv.refl F, ⟨1,by decide⟩,0),
    ((Equiv.swap 0 1).trans (Equiv.swap 2 4), ⟨4,by decide⟩,2)]

/-- The two explicit substitutions used to build the rank matrices for 00012. -/
@[expose] def address00012 : Fin 2 → LocalActorAddress :=
  ![⟨![0,1,2,3,4],1,0⟩,⟨![1,0,4,3,2],4,2⟩]

theorem address00012_read (i : Fin 2) : (address00012 i).Agrees (actor00012 i) := by
  fin_cases i <;> (unfold LocalActorAddress.Agrees; decide)

private theorem stable00012 (i : Fin 2) : Stable (actor00012 i) Labels00012 := by
  apply (printedStable_iff 3 _).mpr
  fin_cases i <;> decide +kernel

private theorem only00012 :
    ∀ r ∈ permsOfFinset (Finset.univ : Finset F),
      ∀ (a : {u : F // u ≠ 0}) (b : F),
      computedPull (r,a,b) (printedInput 3) = printedInput 3 →
        (r,a,b) = actor00012 0 ∨ (r,a,b) = actor00012 1 := by decide +kernel

private def toStable00012 (i : Fin 2) : Stabilizer Labels00012 :=
  ⟨actor00012 i,stable00012 i⟩

/-- Identify the stabilizer of profile 00012 with its two-element index set. -/
def stableIndex00012 : Stabilizer Labels00012 ≃ Fin 2 := by
  refine (Equiv.ofBijective toStable00012 ⟨?_,?_⟩).symm
  · intro i j h
    have e := congrArg Subtype.val h
    exact (show ∀ i j : Fin 2, actor00012 i = actor00012 j → i=j by decide) _ _ e
  · rintro ⟨⟨r,a,b⟩,h⟩
    have hr : r ∈ permsOfFinset (Finset.univ : Finset F) := by
      simp [mem_perms_of_finset_iff]
    obtain h0|h1 := only00012 r hr a b ((printedStable_iff 3 _).mp h)
    · exact ⟨0,Subtype.ext h0.symm⟩
    · exact ⟨1,Subtype.ext h1.symm⟩

theorem stableIndex00012_actor (i : Fin 2) :
    (stableIndex00012.symm i).val = actor00012 i := by rfl

/-- The two pivot lists for the identity and nonidentity substitutions of profile 00012. -/
@[expose] def pivots00012 : Fin 2 → List (Fin 25 × Fin 45 × F) :=
  ![[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),
      (8,12,4),(9,13,4),(10,6,4),(11,15,1),(15,7,4),(16,16,1),(18,18,1),(20,8,4),
      (21,17,1),(22,19,1)],
    [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),
      (8,12,4),(9,13,4),(10,6,4),(11,15,1),(12,20,3),(15,7,4),(16,16,1),(17,21,3),
      (18,18,1),(19,22,1),(20,8,4),(21,17,1),(22,19,1)]]

/-- Use the specified pivots and residual checks to certify either of the two substitutions for
profile 00012. -/
def checked00012 (i : Fin 2) (s : List FlatStep)
    (p : s.map FlatStep.pivot = pivots00012 i)
    (h : FlatChecked ((address00012 i).matrix Labels00012) s) :
    CheckedProfileTicket Labels00012 (stableIndex00012.symm i) (pivots00012 i) :=
  ⟨address00012 i,by rw [stableIndex00012_actor]; exact address00012_read i,s,p,h⟩

/-- Requires the two actual flat proof objects and no numerical subtotal premise. -/
theorem ordinary00012_from_tickets
    (tickets : ∀ i, CheckedProfileTicket Labels00012 (stableIndex00012.symm i) (pivots00012 i)) :
    Nat.card (OrdinaryFibre (printedProfile 3)) = 39375 := by
  have h := checked_profile_average Labels00012 stableIndex00012 pivots00012 tickets
  have n : (∑ i : Fin 2, (5:ℕ)^(25-(pivots00012 i).length)) = 78750 := by decide
  rw [n,read_printed_palette] at h
  exact Nat.mul_left_cancel (by decide : 0 < 2) h.symm

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
