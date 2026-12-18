module

public import ConductorDescent.Census24.Estimates
public import ConductorDescent.Census24.Descendants
public import ConductorDescent.Census24.WindowExclusion

/-!
# Passing upper bounds from one level to the preceding level

Each child has a sixteen-bit reference. A zero high byte selects
an active estimate. Other high bytes select windows with empty
fibres. The low byte is the index inside the selected list.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Proposed active estimates, empty windows and child references. -/
abbrev Layer := List Estimate × List Windows.Batch × List ℕ

/-- All active and empty bounds at a level. -/
@[expose]
def Ready (r : ℕ) (l : Layer) : Prop :=
  Bounds r l.1 ∧ ∀ ps ∈ l.2.1, Windows.Excluded r ps

/-- Read the target of one reference. -/
@[expose]
def lookup (l : Layer) (k : ℕ) : Option Estimate :=
  if k/256 = 0 then l.1[k%256]?
  else do
    let ps ← l.2.1[k/256-1]?
    let t ← ps[k%256]?
    return (t.2,0)

/-- Expand references, requiring each node to match, and add the bounds. -/
@[expose]
def account (l : Layer) : List Node → ℕ → Option ℕ
  | [], _ => some 0
  | p::ps, k => do
    let e ← lookup l (Nat.mod k 65536)
    if p != e.1 then none
    else return e.2 + (← account l ps (Nat.div k 65536))

/-- At the final refinement each full table costs at most one. -/
@[expose]
def charge (r : ℕ) (l : Layer) (ps : List Node) (k : ℕ) :=
  if r = 12 then some ps.length else account l ps k

/-- Verify one scalar comparison and its cost. -/
@[expose]
def accepts (r : ℕ) (l : Layer) (e : Estimate) (k : ℕ) (q : Report) : Bool :=
  audit (2*r) (binary r (columns e.1.1)) (binary r (columns e.1.2)) q.2 q.1 &&
    match charge r l (descendants r e.1 q.2) k with
    | some n => Nat.ble (Nat.mul 4 n) e.2
    | none => false

/-- A parent bound conditional on the next layer. -/
@[expose]
def Reduced (r : ℕ) (l : Layer) (e : Estimate) : Prop :=
  Ready (2*r) l → (atNode r e.1).card ≤ e.2

variable {r k n : ℕ} {l : Layer} {e : Estimate} {ps : List Node} {q : Report}

theorem Ready.lookup_le (h : Ready r l) (he : lookup l k = some e) :
    (atNode r e.1).card ≤ e.2 := by
  unfold lookup at he
  split at he
  · exact h.1 e (List.mem_of_getElem? he)
  cases hx : l.2.1[k/256-1]? with
  | none => simp [hx] at he
  | some ws =>
    cases hy : ws[k%256]? with
    | none => simp [hx, hy] at he
    | some t =>
      simp [hx, hy] at he
      subst e
      exact le_of_eq (h.2 ws (List.mem_of_getElem? hx) t (List.mem_of_getElem? hy))

theorem Ready.account_le (h : Ready r l) (he : account l ps k = some n) :
    total r ps ≤ n := by
  induction ps generalizing n k with
  | nil => simp [total]
  | cons p ps ih =>
    cases hx : lookup l (Nat.mod k 65536) with
    | none => simp [account, hx] at he
    | some e =>
      by_cases hp : p = e.1
      · cases hy : account l ps (Nat.div k 65536) with
        | none => simp [account, hx, hp, hy] at he
        | some m =>
          simp [account, hx, hp, hy] at he
          subst p n
          exact Nat.add_le_add (h.lookup_le hx) (ih hy)
      simp [account, hx, hp] at he

theorem Ready.charge_le (h : Ready (2*r) l) (he : charge r l ps k = some n) :
    total (2*r) ps ≤ n := by
  unfold charge at he
  split at he
  · subst r
    rw [← Option.some.inj he]
    exact leaf_total ps
  exact h.account_le he

theorem accepts_bound (hr : Step r) (h : accepts r l e k q = true) : Reduced r l e := by
  rw [accepts, Bool.and_eq_true] at h
  obtain ⟨ha,hc⟩ := h
  intro hl
  cases he : charge r l (descendants r e.1 q.2) k with
  | none => simp [he] at hc
  | some n =>
    rw [he] at hc
    exact (split_bound (p := e.1) hr q ha rfl (hl.charge_le he)).trans (Nat.ble_eq.mp hc)

end ConductorDescent.Census24
