module

public import ConductorDescent.Applications.PanelSigns
public import ConductorDescent.Applications.CircleKeys

/-!
# Covering pairs of reported codes

A panel has two lists, one for each side of a comparison.
Check every pair of reports in the window. Whenever the keys
are opposite and the inventory tests pass, some panel contains
the two rows on opposite sides.
-/

public section

namespace ConductorDescent.Pentagon.Panels

export Packed (Group)

/-- The two rows occur on opposite sides in at least one order. -/
@[expose]
def Across (g : Group) (x y : ℕ) : Prop :=
  (x ∈ g.1 ∧ y ∈ g.2) ∨ (y ∈ g.1 ∧ x ∈ g.2)

/-- A list of comparisons covering the necessary matches in an interval. -/
@[expose]
def Covers (lo hi : ℕ) (xs : List ℕ) (gs : List Group) : Prop :=
  (∀ x ∈ xs, lo ≤ Parity.lower (Parity.read x) ∧ Parity.lower (Parity.read x) < hi) ∧
    ∀ x ∈ xs, ∀ y ∈ xs, Parity.Eligible x y → ∃ g ∈ gs, Across g x y

/-- Search the proposed comparisons for the pair. -/
@[expose]
def includes (gs : List Group) (x y : ℕ) :=
  gs.any fun g => (g.1.contains x && g.2.contains y) || (g.1.contains y && g.2.contains x)

/-- Opposite keys and both inventory restrictions. -/
@[expose]
def possible (x y : ℕ) :=
  Circle.code x false == Circle.code y true &&
  Circle.code x true == Circle.code y false && passes x y

/-- All reported rows lie inside the interval, with no necessary comparison missing. -/
@[expose]
def check (lo hi : ℕ) (xs : List ℕ) (gs : List Group) :=
  xs.all fun x =>
    let a := min (Circle.code x false) (Circle.code x true)
    decide (lo ≤ a ∧ a < hi) &&
      xs.all (fun y => !possible x y || includes gs x y)

private theorem required {x y : ℕ} (h : Parity.Eligible x y) : possible x y = true := by
  simp only [possible, Circle.code_eq, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨Parity.key_link h.left h.right h.joint false,
    Parity.key_link h.left h.right h.joint true⟩, passed h⟩

theorem covered {lo hi : ℕ} {xs : List ℕ} (gs : List Group)
    (h : check lo hi xs gs = true) : Covers lo hi xs gs := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  constructor
  · intro x hx
    simpa only [Circle.code_eq, Parity.lower] using (h x hx).1
  intro x hx y hy he
  have hv := (h x hx).2 y hy
  simp only [required he, Bool.not_true, Bool.false_or, includes, List.any_eq_true,
    Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hv
  exact hv

end ConductorDescent.Pentagon.Panels
