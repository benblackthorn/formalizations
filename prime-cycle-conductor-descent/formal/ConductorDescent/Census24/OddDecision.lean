module

public import ConductorDescent.Census24.OddTest

/-!
# Applying the parity comparison to inventory lists

A surviving comparison must be represented by the continuation
predicate. When no pair survives the continuation is constantly
false and this ends the proof for that multiplier.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

namespace Parity

/-- A test on the pairs retained for the next stage. -/
abbrev Keep := Template → Meeting → Meeting → Bool

/-- All successful comparisons for a single inventory are accounted for. -/
@[expose]
def checked (q : ℕ) (s : Parameters) (keep : Keep) (z : Template) : Bool :=
  let ms := meetings q z.1 z.2
  ms.all fun m => ms.all fun n => !(passes q s m n) || keep z m n

/-- Apply the comparison to a list of inventories. -/
@[expose]
def accepts (q : ℕ) (s : Parameters) (keep : Keep) (ts : List Template) :=
  ts.all (checked q s keep)

/-- No meetings are to be retained. -/
@[expose]
def none : Keep := fun _ _ _ => false

variable {q : ℕ} {s : Parameters} {keep : Keep} {ts : List Template}

theorem split (i : ℕ) (h : accepts q s keep (ts.take i) = true)
    (k : accepts q s keep (ts.drop i) = true) : accepts q s keep ts = true := by
  unfold accepts at *
  simpa only [List.all_append, h, k, Bool.and_self] using
    (congrArg (List.all · (checked q s keep)) (List.take_append_drop i ts)).symm

/-- The remaining data of an impure lift on a specified pair of meetings. -/
@[expose]
def Remains (hq : q.Coprime 5) (z : Template) (m n : Meeting) : Prop :=
  ∃ u v : Word q, Complete u ∧ Complete v ∧ Pooled u v ∧
    ¬(Pentagon.Pure u ∧ Pentagon.Pure v) ∧
    (∃ xs ys, Listed u xs ∧ Listed v ys ∧
      xs.map ZMod.val = z.1 ∧ ys.map ZMod.val = z.2) ∧
    Profile (reduce q ∘ u) ∧ Profile (reduce q ∘ v) ∧
    Occurs hq u v 1 m ∧ Occurs hq u v 2 n

variable [Fact q.Prime]

theorem exclude (hq : q.Coprime 5) (hd : q ∣ Linear.base) (hc : BaseBound) (hs : s.Good q)
    (ha : accepts q s keep ts = true)
    (endgame : ∀ z m n, keep z m n = true → ¬Remains hq z m n) :
    NoInventory q ts := by
  intro z hz ht
  obtain ⟨u,v,hu,hv,hp,hf,hl,h₁,h₂,m,hm,n,hn,h₃,h₄⟩ := cover hq hd hc ht
  have h := List.all_eq_true.mp ha z hz
  unfold checked at h
  have he := List.all_eq_true.mp (List.all_eq_true.mp h m hm) n hn
  rw [pass hs hu hv hp h₁ h₂ h₃ h₄, Bool.not_true, Bool.false_or] at he
  exact endgame z m n he ⟨u,v,hu,hv,hp,hf,hl,h₁,h₂,h₃,h₄⟩

theorem closed (hq : q.Coprime 5) (hd : q ∣ Linear.base) (hc : BaseBound) (hs : s.Good q)
    (ha : accepts q s none ts = true) : NoInventory q ts :=
  exclude hq hd hc hs ha fun _ _ _ h => by contradiction

end Parity

end ConductorDescent.Census24.OddLabels
