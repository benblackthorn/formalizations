module

public import Cyc22EraseLiveThreeReflection

public section

/- Fixed-key tests on the rows alone. The two distinguished keys actually
   belong to M; the other two or three are in increasing order. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment LiveThree.Order Lifts

/-- Three nonvanishing conditions on the higher power moment minors. -/
@[expose] def Next (M : Finset Axis) : Prop :=
  grid M (0,1,3) ≠ 0 ∧
  grid M (0,1,4) - 2*grid M (0,2,3) ≠ 0 ∧
  2*grid M (0,1,5) - 5*grid M (0,2,4) + 20*grid M (1,2,3) ≠ 0

/-- Nine times the sum of the selected keys. -/
@[expose] def middle (M : Finset Axis) : Axis := 9*∑ x ∈ M, x

/-- Higher minor conditions or a translated square arc when the first minor vanishes. -/
@[expose] def Profile (M : Finset Axis) : Prop :=
  grid M (0,1,2) = 0 →
    Next M ∨ M = Half.arc (middle M) 1 ∨ M = Half.arc (middle M) (-1)

/-- Decision procedure for the higher minor and arc alternatives. -/
local instance rowTest (M : Finset Axis) : Decidable (Profile M) := by
  unfold Profile Next
  infer_instance

/-- Profile condition on four-key sets containing zero and one with ordered final pair. -/
@[expose] def Cut4 (a : Axis) : Prop :=
  ∀ b : Axis, a.val < b.val → Profile {0,1,a,b}
/-- Profile condition on five-key sets containing zero and one with ordered final triple. -/
@[expose] def Cut5 (a : Axis) : Prop :=
  ∀ b c : Axis, a.val < b.val → b.val < c.val → Profile {0,1,a,b,c}

theorem ordered : ∀ a : Axis, 1 < a.val → Cut4 a ∧ Cut5 a := by
  have two : Cut4 2 ∧ Cut5 2 := by unfold Cut4 Cut5; decide
  have three : Cut4 3 ∧ Cut5 3 := by unfold Cut4 Cut5; decide
  have four : Cut4 4 ∧ Cut5 4 := by unfold Cut4 Cut5; decide
  have five : Cut4 5 ∧ Cut5 5 := by unfold Cut4 Cut5; decide
  have six : Cut4 6 ∧ Cut5 6 := by unfold Cut4 Cut5; decide
  have seven : Cut4 7 ∧ Cut5 7 := by unfold Cut4 Cut5; decide
  have eight : Cut4 8 ∧ Cut5 8 := by unfold Cut4 Cut5; decide
  have nine : Cut4 9 ∧ Cut5 9 := by unfold Cut4 Cut5; decide
  have ten : Cut4 10 ∧ Cut5 10 := by unfold Cut4 Cut5; decide
  have split : ∀ a : Axis, 1 < a.val →
      a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by decide
  intro a h
  rcases split a h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem profile {M : Finset Axis} (size : M.card=4 ∨ M.card=5)
    (zero : 0 ∈ M) (one : 1 ∈ M) : Profile M := by
  let U := (M.erase 0).erase 1
  have h : (1:Axis) ∈ M.erase 0 := Finset.mem_erase.mpr ⟨by decide,one⟩
  have card : U.card + 2 = M.card := by
    unfold U
    have h₀ := Finset.card_erase_add_one zero
    have h₁ := Finset.card_erase_add_one h
    exact (congrArg Nat.succ h₁).trans h₀
  have high (a : Axis) (f : a ∈ U) : 1 < a.val := by
    have k : ∀ x : Axis, x ≠ 1 → x ≠ 0 → 1 < x.val := by decide
    obtain ⟨n,j⟩ := Finset.mem_erase.mp f
    exact k a n (Finset.mem_erase.mp j).1
  have eq : M = insert 0 (insert 1 U) := by
    unfold U
    rw [Finset.insert_erase h,Finset.insert_erase zero]
  rw [eq]
  rcases size with sz|sz
  · obtain ⟨⟨a,b⟩,_,e,p⟩ := increasing_pair U (Nat.succ.inj (Nat.succ.inj (card.trans sz)))
    have ha := high a (by rw [p]; simp [Triple.pair])
    rw [p]
    exact (ordered a ha).1 b e
  obtain ⟨⟨a,b,c⟩,_,ord,p⟩ := increasing_three U (Nat.succ.inj (Nat.succ.inj (card.trans sz)))
  have ha := high a (by rw [p]; simp [Triple.triple])
  rw [p]
  exact (ordered a ha).2 b c ord.1 ord.2

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
