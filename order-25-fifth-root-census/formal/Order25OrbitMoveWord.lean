module

public import Order25LabelsGuard

public section

/- Each step on labelled exponent tables uses Move and Reads. Transposition exchanges the two
site indices. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.TransposeJoin

/-- Exchange the two site indices of an exponent table. -/
@[expose]
def T (A : Table) : Table := fun i j => A j i
/-- Exchange the permutations and phase corrections of a move when transposing a table. -/
@[expose]
def flip (m : Move) : Move := ⟨m.cols,m.rows,m.g,m.f⟩

/-- First m, then n. These are pullbacks, so the input row is m(n(i)). -/
@[expose]
def chain (m n : Move) : Move :=
  ⟨n.rows.trans m.rows, n.cols.trans m.cols,
    fun i => m.f (n.rows i) + n.f i, fun j => m.g (n.cols j) + n.g j⟩

/-- Undo a move by pulling its negated phase corrections back along the inverse permutations. -/
@[expose]
def back (m : Move) : Move :=
  ⟨m.rows.symm, m.cols.symm,
    fun i => -m.f (m.rows.symm i), fun j => -m.g (m.cols.symm j)⟩

variable {A B C : Table} {m n : Move}

theorem flipped (h : Reads m A B) : Reads (flip m) (T A) (T B) := by
  intro i j
  exact (h j i).trans (add_right_comm _ _ _)

theorem chained (a : Reads m A B) (b : Reads n B C) : Reads (chain m n) A C := by
  intro i j
  change C i j = A (m.rows (n.rows i)) (m.cols (n.cols j)) +
    (m.f (n.rows i) + n.f i) + (m.g (n.cols j) + n.g j)
  rw [b i j, a (n.rows i) (n.cols j)]
  ring

theorem reversed (h : Reads m A B) : Reads (back m) B A := by
  intro i j
  change A i j = B (m.rows.symm i) (m.cols.symm j) +
    (-m.f (m.rows.symm i)) + (-m.g (m.cols.symm j))
  rw [h (m.rows.symm i) (m.cols.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ring

/-- Separate permutations and phase shifts of the rows and columns carry one table to the other. -/
@[expose]
def Ordinary (A B : Table) : Prop := ∃ m, Reads m A B

theorem stay (A : Table) : Ordinary A A := by
  refine ⟨⟨Equiv.refl Site, Equiv.refl Site, fun _ => 0, fun _ => 0⟩, ?_⟩
  intro i j
  change A i j = A i j + 0 + 0
  rw [add_zero, add_zero]

theorem undo (a : Ordinary A B) : Ordinary B A := by
  obtain ⟨m,h⟩ := a
  exact ⟨back m, reversed h⟩

theorem append (a : Ordinary A B) (b : Ordinary B C) : Ordinary A C := by
  obtain ⟨m,h⟩ := a
  obtain ⟨n,k⟩ := b
  exact ⟨chain m n, chained h k⟩

theorem exchange (a : Ordinary A B) : Ordinary (T A) (T B) := by
  obtain ⟨m,h⟩ := a
  exact ⟨flip m, flipped h⟩

theorem ordinary_equivalence : Equivalence Ordinary := ⟨stay, undo, append⟩

/-- A generated word. No direct two-case definition of reachability. -/
inductive Word (A : Table) : Table → Prop where
  | start : Word A A
  | step {B C : Table} (m : Move) (prev : Word A B) (last : Reads m B C) : Word A C
  | turn {B : Table} (prev : Word A B) : Word A (T B)

theorem normal : Word A B ↔ Ordinary A B ∨ Ordinary (T A) B := by
  constructor
  · intro w
    induction w with
    | start => exact Or.inl (stay A)
    | step m _ last ih =>
      rcases ih with a | a
      · exact Or.inl (append a ⟨m,last⟩)
      · exact Or.inr (append a ⟨m,last⟩)
    | turn _ ih =>
      rcases ih with a | a
      · exact Or.inr (exchange a)
      · exact Or.inl (exchange (A := T A) a)
  · intro either
    rcases either with ⟨m,h⟩ | ⟨m,h⟩
    · exact Word.step m Word.start h
    · exact Word.step m (Word.turn Word.start) h

theorem word_equivalence : Equivalence Word := by
  constructor
  · intro A
    exact Word.start
  · intro A B w
    apply normal.mpr
    rcases normal.mp w with a | a
    · exact Or.inl (undo a)
    · exact Or.inr (exchange (B := T A) (undo a))
  · intro A B C ab bc
    induction bc with
    | start => exact ab
    | step m _ last ih => exact Word.step m ih last
    | turn _ ih => exact Word.turn ih

/-- Both normal forms reach the same target iff the source is fixed
    under transpose in the ordinary quotient. No fixed count is inferred. -/
theorem both_forms (w : Word A B) :
    Ordinary A B ∧ Ordinary (T A) B ↔ Ordinary A (T A) := by
  constructor
  · intro h
    exact append h.1 (undo h.2)
  · intro fixed
    rcases normal.mp w with a | a
    · exact ⟨a, append (undo fixed) a⟩
    · exact ⟨append fixed a, a⟩

end LegendrePairs.QuinticTranslation.LabelGuard.TransposeJoin
