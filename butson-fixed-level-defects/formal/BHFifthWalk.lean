module

public import BHFifthTables

/-! Rotation cycles and the shorter mixed-word paths are checked in the same
block-zero coordinates. Distinct rotation leaders cannot meet off the section,
since returning to block zero takes a multiple of five ordinary steps. -/

public section

namespace Butson.Fifth.Orbit

open DirectionLaw DirectionLaw.Optimizer
open DirectionLaw.Exceptional.PowerTrace
open BHT11FifthGap (Base)
local notation "Z" => ZMod 5

noncomputable section

variable {π : Family 5} {h : Z} {s : Table}

/-- Advance between successive visits to the section. -/
@[expose] def next (s : Table) (x : Base) := (s x).target

/-- The table's iterates are exactly the successive returns of the physical action. -/
theorem iterate (v : Valid π h s) (k : ℕ) (x : Base) :
    (turn π)^[5*k] (atZero h x) = atZero h ((next s)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih,
      Function.iterate_succ_apply' (next s)]
    exact (v _ _).1

/-- Any equality of the two block labels in nonzero height forces five to divide the time. -/
theorem return_time (hh : h ≠ 0) {n : ℕ} {x y : Base}
    (e : (turn π)^[n] (atZero h x) = atZero h y) : 5 ∣ n := by
  have k := (clock π n (atZero h x)).1
  rw [e] at k
  change (0 : Z) = 0 - (n : Z)*h at k
  have t : ∀ h u : Z, h ≠ 0 → 0 = 0-u*h → u = 0 := by decide
  exact (ZMod.natCast_eq_zero_iff _ _).mp (t _ _ hh k)

private theorem follow (v : Valid π h s) (x : Base) :
    ∃ p : ↥(leaders s), Reach (powers π) (atZero h x) (atZero h p.val) := by
  induction x using WellFounded.induction (measure (fun x => (s x).depth)).wf with
  | h x ih =>
    by_cases e : x = (s x).leader
    · exact ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩, (cycle π).refl _⟩
    obtain ⟨p,hp⟩ := ih (s x).target ((v x.1 x.2).2.2.1 e)
    exact ⟨p,(cycle π).trans ⟨_,⟨5,rfl⟩,(v x.1 x.2).1⟩ hp⟩

private theorem leader_at (v : Valid π h s) (k : ℕ) (x : Base) :
    (s ((next s)^[k] x)).leader = (s x).leader := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact (v _ _).2.1

/-- A rotation leader from each checked cycle is a complete transversal. -/
def realSection (v : Valid π h s) (hh : h ≠ 0) :
    Section (powers π) h ↥(leaders s) where
  point := Subtype.val
  cover := follow v
  apart := by
    rintro i j ⟨_,⟨n,rfl⟩,he⟩
    obtain ⟨k,rfl⟩ := return_time (π := π) hh he
    change (turn π)^[5*k] (atZero h i.val) = atZero h j.val at he
    rw [iterate v] at he
    have eq : (next s)^[k] i.val = j.val :=
      congrArg (fun z : Address => (z.1,z.2.2.2)) he
    have a := leader_at v k i.val
    rw [eq] at a
    exact Subtype.ext (((Finset.mem_filter.mp i.property).2.trans a.symm).trans
      (Finset.mem_filter.mp j.property).2.symm)

private theorem move (π : Family 5) (u : Zˣ) (x : Address) :
    Reach (image π) x (act π u x) := by
  let e := Modes.Quintic.physicalUnit
  refine ⟨_,⟨[e.symm u],rfl⟩,?_⟩
  change act π (e (e.symm u)) x = act π u x
  rw [Equiv.apply_symm_apply]

private theorem bridge_word (π : Family 5) (k : ℕ) (x : Address) :
    Reach (image π) x (bridge π k x) := by
  have add (u : Zˣ) {y : Address} (h : Reach (image π) x y) :
      Reach (image π) x (act π u y) := (all π).trans h (move π u y)
  unfold bridge
  split
  · exact add 1 (add 1 (add three (move π 1 x)))
  split
  · exact add 1 (add three (add 1 (move π 1 x)))
  · exact add 1 (add two (move π 1 x))

private def anchor : Option Z → Base
  | some t => (t,0)
  | none => (0,1)

private theorem connected (v : Valid π h s) (x : Base) :
    ∃ i, Reach (image π) (atZero h x) (atZero h (anchor i)) := by
  induction x using WellFounded.induction (measure (fun x => (s x).depth)).wf with
  | h x ih =>
    by_cases e : x = (s x).leader
    · rcases (v x.1 x.2).2.2.2 e with a | b | ⟨a,b⟩
      · exact ⟨some x.1, (show x = anchor (some x.1) from Prod.ext rfl a) ▸
          (all π).refl _⟩
      · exact ⟨none, by rw [show x = (0,1) from b]; exact (all π).refl _⟩
      obtain ⟨p,hp⟩ := ih (s x).landing b
      have he := bridge_word π (s x).twist (atZero h x)
      rw [show bridge π (s x).twist (atZero h x) = _ from a] at he
      exact ⟨p,(all π).trans he hp⟩
    obtain ⟨p,hp⟩ := ih (s x).target ((v x.1 x.2).2.2.1 e)
    exact ⟨p,(all π).trans ⟨_,included π ⟨5,rfl⟩,(v x.1 x.2).1⟩ hp⟩

private theorem zero (π : Family 5) (t l h : Z) (y : Address)
    (r : Reach (image π) (t,l,h,0) y) : y.1 = t ∧ y.2.2.2 = 0 := by
  obtain ⟨_,⟨xs,rfl⟩,rfl⟩ := r
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons w xs ih =>
    simp only [word, act, Modes.sendT, Modes.sendD, ih.1, ih.2, mul_zero,
      sub_zero, Equiv.symm_apply_apply, sub_self, and_self]

/-- The mixed paths coalesce all nonzero frequencies but leave five separate zero modes. -/
def jointSection (v : Valid π h s) : Section (image π) h (Option Z) where
  point := anchor
  cover := connected v
  apart := by
    rintro (_|t) (_|u) e
    · rfl
    · exact False.elim ((by decide : (1 : Z) ≠ 0) (zero π u 0 h _ ((all π).symm e)).2)
    · exact False.elim ((by decide : (1 : Z) ≠ 0) (zero π t 0 h _ e).2)
    · exact congrArg some (zero π t 0 h _ e).1.symm

end

end Butson.Fifth.Orbit
