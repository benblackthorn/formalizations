module

public import ConductorDescent.Applications.ArcConclusion
public import ConductorDescent.Applications.PentagonSquare
import ConductorDescent.Applications.ArcSigns

/-!
# Transferring the finer columns to the parity representatives

Undo the common alphabet rotation on the eight time columns,
then apply each row's own reflection and translation. The two
folds commute with these operations. The resulting parents
are the certified parity representatives.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- The conditions to be used when a pair of reports is examined. -/
structure Eligible (x y : ℕ) : Prop where
  left : Good (read x)
  right : Good (read y)
  joint : Linked (read x) (read y)
  extra : Restricted (stock (read x)) (stock (read y))

/-- Two matched refinements of the indicated parity records. -/
@[expose]
def Continues (x y : ℕ) : Prop :=
  ∃ F G : Frame 5 8, Matches False F G ∧ Matches False (parent (m := 4) F) (parent (m := 4) G) ∧
    parent (m := 2) (parent (m := 4) F) = read x ∧
    parent (m := 2) (parent (m := 4) G) = read y

variable {m a : ℕ}

private def recover (a : ℕ) (u t : Bool) (F : Frame 5 m) :=
  shift u t (spin (20-a) F)

private theorem fold (hm : m = 2 ∨ m = 4) (a : ℕ) (u t : Bool) (F : Frame 5 (2*m)) :
    parent (recover a u t F) = recover a u t (parent F) := by
  rw [recover, recover, shift_parent hm, spin_parent]

private theorem restore (ha : a < 10) (u t : Bool) (F : Row) :
    recover a u t (image a u t F) = F := by
  rw [recover, image, spin_add, show 20-a+a = 20 by omega, spin_period, shift_twice]

private theorem move [NeZero m] (a : ℕ) (u t v w : Bool) {F G : Frame 5 m}
    (h : Matches False F G) : Matches False (recover a u t F) (recover a v w G) := by
  refine ⟨⟨shift_size _ _ (size_spin _ h.left.size), False.elim⟩,
    ⟨shift_size _ _ (size_spin _ h.right.size), False.elim⟩, ?_⟩
  simpa only [recover, Linked, charge_shift] using link_spin (20-a) h.linked

private theorem retained_extra (a : ℕ) (u t v w : Bool) {F G : Row}
    (h : Restricted (stock F) (stock G)) :
    Restricted (stock (recover a u t F)) (stock (recover a v w G)) :=
  ⟨thick_shift (thick_spin h.1 _) _ _ _ _, blocked_shift (blocked_spin h.2 _) _ _ _ _⟩

theorem normalized {F G : Frame 5 8} (h : Third False Restricted F G) :
    ∃ x ∈ reports.flatten, ∃ y ∈ reports.flatten, Eligible x y ∧ Continues x y := by
  have hh := h.second.first
  obtain ⟨x,hx,y,hy,hu,hv,hm,a,ha,u,t,v,w,hf,hg⟩ := parity _ _
    ⟨hh.matched.left.size,hh.initial.left⟩ ⟨hh.matched.right.size,hh.initial.right⟩
    hh.matched.linked
  have he := retained_extra a u t v w hh.initial.more
  rw [← hf, ← hg, restore ha, restore ha] at he
  refine ⟨x,hx,y,hy,⟨hu,hv,hm,he⟩,_,_,move a u t v w h.matched,?_,?_,?_⟩
  · rw [fold (Or.inr rfl), fold (Or.inr rfl)]
    exact move a u t v w h.second.matched
  · rw [fold (Or.inr rfl), fold (Or.inl rfl), ← hf, restore ha]
  rw [fold (Or.inr rfl), fold (Or.inl rfl), ← hg, restore ha]

end ConductorDescent.Pentagon.Parity
