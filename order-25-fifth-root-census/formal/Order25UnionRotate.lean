module

public import Order25UnionCode

/-! Relate transpose-fixed classes in the union to fixed classes on the row side. -/

public section

noncomputable section
namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (PhysicalOrd)
open LegendrePairs.Order25.Lines.Orbit (Deck Classes tag)

/-- Choose a matrix in the union representing the specified ordinary class. -/
def lift (x : OrdCode) : UnionDeck := Classical.choose (onto x)

theorem code_lift (x : OrdCode) : code (lift x) = x :=
  Classical.choose_spec (onto x)

/-- Take the ordinary class of the transpose of a chosen representative. -/
def rotate (x : OrdCode) : OrdCode := code (turn (lift x))

theorem rotate_code (H : UnionDeck) : rotate (code H) = code (turn H) :=
  (code_eq (turn (lift (code H))) (turn H)).mpr
    (ordinary_flip ((code_eq (lift (code H)) H).mp (code_lift _)))

theorem rotate_twice (x : OrdCode) : rotate (rotate x) = x := by
  obtain ⟨H,rfl⟩ := onto x
  rw [rotate_code,rotate_code,turn_turn]

theorem fixed_code (H : UnionDeck) :
    rotate (code H) = code H ↔ PhysicalOrd (flip H.val) H.val := by
  rw [rotate_code]
  exact code_eq (turn H) H

theorem rotate_lone (c : Lone) : rotate (Sum.inr c) = Sum.inl c.val := by
  obtain ⟨H,e⟩ := represented c.val
  rw [← exhibit c e,rotate_code,turn_turn,code_embed,e]

/-- The orientation is transpose of H as the source and H as the target. -/
theorem fixed_left (c : Classes) :
    rotate (Sum.inl c) = Sum.inl c ↔
      ∃ H : Deck, tag H = c ∧ PhysicalOrd (flip H.val) H.val := by
  constructor
  · intro h
    obtain ⟨H,rfl⟩ := represented c
    rw [← code_embed] at h
    exact ⟨H,rfl,(fixed_code (embed H)).mp h⟩
  · rintro ⟨H,rfl,h⟩
    rw [← code_embed]
    exact (fixed_code (embed H)).mpr h

/-- Ordinary classes in the union fixed by transposition. -/
abbrev Immobile := {x : OrdCode // rotate x = x}
/-- Row classes with a representative ordinarily equivalent to its transpose. -/
abbrev FixedRows :=
  {c : Classes // ∃ H : Deck, tag H = c ∧ PhysicalOrd (flip H.val) H.val}

/-- Include a transpose-stable row class among the fixed classes in the union. -/
def fixedMap (c : FixedRows) : Immobile :=
  ⟨Sum.inl c.val,(fixed_left c.val).mpr c.property⟩

/-- Fixed classes in the union correspond bijectively to transpose-stable row classes. -/
def fixedEquiv : FixedRows ≃ Immobile :=
  Equiv.ofBijective fixedMap (by
    constructor
    · intro c d e
      apply Subtype.ext
      have h : (Sum.inl c.val : OrdCode) = Sum.inl d.val := congrArg Subtype.val e
      exact Sum.inl.inj h
    · rintro ⟨(c | c),h⟩
      · exact ⟨⟨c,(fixed_left c).mp h⟩,rfl⟩
      · rw [rotate_lone] at h
        cases h)

end Order25.RowIncidence.Physical
