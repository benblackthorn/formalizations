module

public import Order25TableABCIndexedRows
public import Order25ProjectiveKernelStatement

/-! Recover the projective kernel orders from the shifts preserving each representative. -/

public section

namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.TableProjective

theorem anchor_eq_iff (v w : Word) :
    anchor v = anchor w ↔ ∃ d : F, ∀ j, w j = v j + d := by
  constructor
  · intro h
    refine ⟨w (0,0) - v (0,0), fun j => ?_⟩
    have hj := congrFun h j
    change v j - v (0,0) = w j - w (0,0) at hj
    calc
      w j = (w j - w (0,0)) + w (0,0) := by ring
      _ = (v j - v (0,0)) + w (0,0) := by rw [hj]
      _ = v j + (w (0,0) - v (0,0)) := by ring
  · rintro ⟨d, h⟩
    funext j
    change v j - v (0,0) = w j - w (0,0)
    rw [h j, h (0,0)]
    ring

private theorem anchor_zero (v : Word) : anchor v (0,0) = 0 :=
  sub_self _

private theorem anchor_fixed {v : Word} (hv : v (0,0) = 0) :
    anchor v = v := by
  funext j
  change v j - v (0,0) = v j
  rw [hv, sub_zero]

private theorem read_class (v : Word) :
    readWord (wordClass v) = anchor v := rfl

private theorem class_read (q : ProjectiveWord) :
    wordClass (readWord q) = q := by
  refine Quotient.inductionOn q ?_
  intro v
  change wordClass (anchor v) = wordClass v
  apply Quotient.sound
  change anchor (anchor v) = anchor v
  exact anchor_fixed (anchor_zero v)

private theorem normalized_hit (v w : Word) (q : ProjectiveWord) :
    wordClass w = wordClass (fun j => v j + readWord q j) →
      ∀ j, anchor w j = anchor v j + readWord q j := by
  intro h j
  have e : anchor w = anchor (fun k => v k + readWord q k) :=
    Quotient.exact h
  have z : readWord q (0,0) = 0 := by
    refine Quotient.inductionOn q ?_
    intro u
    exact anchor_zero u
  calc
    anchor w j = anchor (fun k => v k + readWord q k) j :=
      congrFun e j
    _ = anchor v j + readWord q j := by
      change (v j + readWord q j) - (v (0,0) + readWord q (0,0)) =
        (v j - v (0,0)) + readWord q j
      rw [z]
      ring

private theorem projective_hit {v w u : Word} (z : u (0,0) = 0)
    (h : ∀ j, anchor w j = anchor v j + u j) :
    wordClass w = wordClass (fun j => v j + readWord (wordClass u) j) := by
  rw [read_class, anchor_fixed z]
  apply Quotient.sound
  change anchor w = anchor (fun j => v j + u j)
  funext j
  rw [h j]
  change (v j - v (0,0)) + u j = (v j + u j) - (v (0,0) + u (0,0))
  rw [z]
  ring

private theorem move_zero (word : Axis → Word) {u : Word}
    (h : literalMoves (fun i => anchor (word i)) u) :
    u (0,0) = 0 := by
  obtain ⟨l, e⟩ := h.1 (0,0)
  have at_zero := e (0,0)
  simp only [anchor_zero, zero_add] at at_zero
  exact at_zero.symm

/-- Identify projective shifts with literal shifts of the words normalized at the origin. -/
def movesEquiv (word : Axis → Word) :
    {q : ProjectiveWord // Moves word q} ≃
      {v : Word // literalMoves (fun i => anchor (word i)) v} where
  toFun x := ⟨readWord x.val, by
    constructor
    · intro i
      obtain ⟨l, h⟩ := x.property.1 i
      exact ⟨l, normalized_hit _ _ _ h⟩
    · intro l
      obtain ⟨i, h⟩ := x.property.2 l
      exact ⟨i, normalized_hit _ _ _ h⟩⟩
  invFun x := ⟨wordClass x.val, by
    have z := move_zero word x.property
    constructor
    · intro i
      obtain ⟨l, h⟩ := x.property.1 i
      exact ⟨l, projective_hit z h⟩
    · intro l
      obtain ⟨i, h⟩ := x.property.2 l
      exact ⟨i, projective_hit z h⟩⟩
  left_inv x := Subtype.ext (class_read x.val)
  right_inv x := Subtype.ext (anchor_fixed (move_zero word x.property))

theorem table_abc_projective_kernel_cards (n : Fin 6) :
    Nat.card {q : ProjectiveWord // Moves (SixTables.member n) q} =
      tableKernelSize n ∧
    Nat.card {q : ProjectiveWord //
      Moves (fun i j => SixTables.member n j i) q} = tableKernelSize n := by
  have h := table_abc_indexed_row n
  constructor
  · refine (Nat.card_congr (movesEquiv (SixTables.member n))).trans ?_
    change Nat.card {v : Word // literalMoves (tableMemberRow n) v} =
      tableKernelSize n
    exact h.2.1
  · refine (Nat.card_congr (movesEquiv (fun i j => SixTables.member n j i))).trans ?_
    change Nat.card {v : Word // literalMoves (tableMemberCol n) v} =
      tableKernelSize n
    exact h.2.2.1

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.TableProjective
