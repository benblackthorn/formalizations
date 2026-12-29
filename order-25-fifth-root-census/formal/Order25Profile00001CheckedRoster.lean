module

public import Order25Profile00001FlatReader
import Order25PrintedProfileCoverage
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Order25LinesMoments

/-! Index the stabilizer of 00001 by the verified list of substitutions. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open ProfileData (Actor aligned pull)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- No independent numeric result enters a checked ticket. -/
structure CheckedPivot00001 (i : Fin 16) where
  /-- The encoded row and fibre map and its elimination steps for profile 00001. -/
  ticket : Flat00001
  address : sameTicket ticket i
  checked : FlatChecked (rawGauge00001 (tickets00001 i)) ticket.steps

theorem CheckedPivot00001.raw_rank {i : Fin 16} (c : CheckedPivot00001 i) :
    (rawGauge00001 (tickets00001 i)).rank = (tickets00001 i).pivots.length :=
  flat_rank00001 c.ticket i c.address c.checked

/-- The five images of the row labels in residue order. -/
abbrev RowWord00001 := Fin 5 → F
/-- Record the images of 0 through 4 under the row permutation. -/
@[expose] def actorWord (r : Equiv.Perm F) : RowWord00001 := fun s => r (s.val : ℕ)

private def stableSector (a b : F) : Finset RowWord00001 :=
  if ha : a ≠ 0 then
    ((permsOfFinset (Finset.univ : Finset F)).filter
      (fun r => computedPull (r,⟨a,ha⟩,b) (printedInput 1) = printedInput 1)).image actorWord
  else ∅

private def ticketSector (a b : F) : Finset RowWord00001 :=
  ((Finset.univ : Finset (Fin 16)).filter
    (fun i => (tickets00001 i).scale=a ∧ (tickets00001 i).shift=b)).image
      (fun i => (tickets00001 i).rowMap)

-- Each nonzero-slope check visits 120 row permutations, not all profile words.
private theorem exactSectors (a b : F) : stableSector a b = ticketSector a b := by
  rcases LegendrePairs.Order25.Lines.residues a with rfl|rfl|rfl|rfl|rfl <;>
    rcases LegendrePairs.Order25.Lines.residues b with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem uniqueTickets : ∀ i j : Fin 16,
    (tickets00001 i).rowMap = (tickets00001 j).rowMap →
    (tickets00001 i).scale = (tickets00001 j).scale →
    (tickets00001 i).shift = (tickets00001 j).shift → i=j := by decide

private theorem stable_word (g : Actor) :
    aligned (pull g (printedProfile 1)) (printedProfile 1) ↔
      computedPull g (printedInput 1) = printedInput 1 := by
  rw [aligned_iff_word, computedPull_eq, ← printed_input_read 1, wordPull_read]

/-- Exactly one ticket for every stable actor, in the original row/key conventions. -/
theorem stable_actor_tickets00001 (g : Actor)
    (hg : aligned (pull g (printedProfile 1)) (printedProfile 1)) :
    ∃! i : Fin 16, (tickets00001 i).rowMap = actorWord g.1 ∧
      (tickets00001 i).scale=g.2.1.val ∧ (tickets00001 i).shift=g.2.2 := by
  rcases g with ⟨r,a,b⟩
  have take : actorWord r ∈ stableSector a.val b := by
    unfold stableSector
    rw [dite_eq_left a.property]
    apply Finset.mem_image.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨?_, (stable_word _).mp hg⟩, rfl⟩
    simp [mem_perms_of_finset_iff]
  rw [exactSectors] at take
  obtain ⟨i,hi,hword⟩ := Finset.mem_image.mp take
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hi
  refine ⟨i,⟨hword,ha,hb⟩,?_⟩
  rintro j ⟨wj,aj,bj⟩
  exact uniqueTickets j i (wj.trans hword.symm) (aj.trans ha.symm) (bj.trans hb.symm)

/-- A listed ticket cannot stand for a nonstable or out-of-fibre actor. -/
theorem ticket_has_stable00001 (i : Fin 16) :
    ∃ g : Actor, aligned (pull g (printedProfile 1)) (printedProfile 1) ∧
      (tickets00001 i).rowMap = actorWord g.1 ∧
      (tickets00001 i).scale=g.2.1.val ∧ (tickets00001 i).shift=g.2.2 := by
  let t := tickets00001 i
  have hs : t.scale ≠ 0 := (show ∀ j : Fin 16, (tickets00001 j).scale ≠ 0 by decide) i
  have hit : t.rowMap ∈ ticketSector t.scale t.shift :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩,rfl⟩
  rw [← exactSectors] at hit
  unfold stableSector at hit
  rw [dite_eq_left hs] at hit
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hit
  exact ⟨(r,⟨t.scale,hs⟩,t.shift),(stable_word _).mpr (Finset.mem_filter.mp hr).2,
    he.symm,rfl,rfl⟩

private theorem actorWord_injective : Function.Injective actorWord := by
  intro p q h
  apply Equiv.ext
  intro s
  rcases LegendrePairs.Order25.Lines.residues s with rfl|rfl|rfl|rfl|rfl
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3
  · exact congrFun h 4

/-- Changes of row and fibre labels that preserve 00001 up to affine output changes. -/
abbrev Stable00001 :=
  {g : Actor // aligned (pull g (printedProfile 1)) (printedProfile 1)}

private def ticketOf (g : Stable00001) : Fin 16 :=
  Classical.choose (stable_actor_tickets00001 g.val g.property).exists

private theorem ticketOf_spec (g : Stable00001) :
    (tickets00001 (ticketOf g)).rowMap = actorWord g.val.1 ∧
    (tickets00001 (ticketOf g)).scale=g.val.2.1.val ∧
    (tickets00001 (ticketOf g)).shift=g.val.2.2 :=
  Classical.choose_spec (stable_actor_tickets00001 g.val g.property).exists

/-- True stabilizer cardinality, with no transpose or discarded actor entries. -/
def stableTicketEquiv00001 : Stable00001 ≃ Fin 16 := by
  apply Equiv.ofBijective ticketOf
  constructor
  · intro x y h
    have px := ticketOf_spec x
    have py := ticketOf_spec y
    rw [h] at px
    apply Subtype.ext
    exact Prod.ext (actorWord_injective (px.1.symm.trans py.1))
      (Prod.ext (Subtype.ext (px.2.1.symm.trans py.2.1)) (px.2.2.symm.trans py.2.2))
  · intro i
    obtain ⟨g,hg,hi⟩ := ticket_has_stable00001 i
    let x : Stable00001 := ⟨g,hg⟩
    have p := ticketOf_spec x
    exact ⟨x,uniqueTickets _ _ (p.1.trans hi.1.symm)
      (p.2.1.trans hi.2.1.symm) (p.2.2.trans hi.2.2.symm)⟩

/-- The equivalence reads the exact ticket at each original actor address,
not merely one of the same cardinality or the same matrix rank. -/
theorem stableTicketAddress00001 (g : Stable00001) :
    (tickets00001 (stableTicketEquiv00001 g)).rowMap = actorWord g.val.1 ∧
    (tickets00001 (stableTicketEquiv00001 g)).scale = g.val.2.1.val ∧
    (tickets00001 (stableTicketEquiv00001 g)).shift = g.val.2.2 :=
  ticketOf_spec g

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
