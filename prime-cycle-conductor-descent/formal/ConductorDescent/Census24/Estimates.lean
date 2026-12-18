module

public import ConductorDescent.Census24.Motions

/-!
# Adding upper bounds after the symmetry reduction

An estimate specifies a node and an upper bound on its fibre.
A check for one list of motions verifies every target and adds
the estimates with the multiplicities induced by that list.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- A node together with a proposed bound. -/
abbrev Estimate := Node × ℕ

/-- All bounds in the list hold at the given level. -/
@[expose]
def Bounds (r : ℕ) (es : List Estimate) : Prop :=
  ∀ e ∈ es, (atNode r e.1).card ≤ e.2

/-- The high field selects an estimate. The ten low bits describe
the motion sending the supplied node to that estimate. -/
@[expose]
def reduced (es : List Estimate) : List Node → List ℕ → Option ℕ
  | [], [] => some 0
  | p::ps, i::is => do
    let e ← es[i/1024]?
    if motion p (i%1024) != e.1 then none
    else return e.2 + (← reduced es ps is)
  | _, _ => none

variable {r n : ℕ} {es : List Estimate} {ps : List Node} {is : List ℕ}

theorem Bounds.nil (r : ℕ) : Bounds r [] := by simp [Bounds]

theorem Bounds.reduced_le (h : Bounds 3 es) (he : reduced es ps is = some n) :
    total 3 ps ≤ n := by
  induction ps generalizing is n with
  | nil =>
    cases is <;> simp [reduced, total] at he ⊢
  | cons p ps ih =>
    cases is with
    | nil => simp [reduced] at he
    | cons i is =>
      cases ha : es[i/1024]? with
      | none => simp [reduced, ha] at he
      | some e =>
        cases hb : reduced es ps is with
        | none => simp [reduced, ha, hb] at he
        | some m =>
          by_cases hc : motion p (i%1024) = e.1
          · simp [reduced, ha, hb, hc] at he
            subst n
            have hp := motion_bound p (i%1024)
            rw [hc] at hp
            exact Nat.add_le_add (hp.trans (h e (List.mem_of_getElem? ha))) (ih hb)
          simp [reduced, ha, hc] at he

end ConductorDescent.Census24
