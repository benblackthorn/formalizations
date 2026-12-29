module

public import RFT31NamedQuotient

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine

/-- Decomposition of inputs into ternary indices, circle choices and the rigid case. -/
def rawKinds : Input ≃ (Fin 32 ⊕ ((Fin 29 × Fin 6) ⊕ Unit)) where
  toFun
    | .ternary i => .inl i
    | .circle p u => .inr (.inl (p,u))
    | .rigid => .inr (.inr ())
  invFun
    | .inl i => .ternary i
    | .inr (.inl (p,u)) => .circle p u
    | .inr (.inr _) => .rigid
  left_inv := by intro r; cases r <;> rfl
  right_inv := by
    rintro (i | (⟨p,u⟩ | ⟨⟩)) <;> rfl

theorem rawCount : Nat.card Input = 207 := by
  rw [Nat.card_congr rawKinds, Nat.card_sum, Nat.card_sum, Nat.card_prod,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, Nat.card_unique]

/-- Reindex a half-open interval of roster indices starting at zero. -/
def enumerateBand (lo hi : ℕ) (h : hi ≤ 49) : band lo hi ≃ Fin (hi - lo) where
  toFun x := ⟨x.val.val - lo, by have := x.property; omega⟩
  invFun i := ⟨⟨lo + i.val, by omega⟩, by dsimp; omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change lo + (x.val.val - lo) = x.val.val
    have := x.property
    omega
  right_inv i := by
    apply Fin.ext
    change lo + i.val - lo = i.val
    omega

theorem bandCount (lo hi : ℕ) (h : hi ≤ 49) : Nat.card (band lo hi) = hi - lo :=
  (Nat.card_congr (enumerateBand lo hi h)).trans (Nat.card_fin _)

/-- Insert a gap at index nine. -/
def skipNine (x : ℕ) : ℕ := if x < 9 then x else x + 1
/-- Close the gap left by removing index nine. -/
def packNine (x : ℕ) : ℕ := if x < 9 then x else x - 1

/-- Enumeration of the first 32 indices with nine omitted. -/
def enumerateSmall : smallGood ≃ Fin 31 where
  toFun x := ⟨packNine x.val.val, by have := x.property; unfold packNine; split <;> omega⟩
  invFun i := ⟨⟨skipNine i.val, by unfold skipNine; split <;> omega⟩,
    by change skipNine i.val < 32 ∧ skipNine i.val ≠ 9; unfold skipNine; split <;> omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change skipNine (packNine x.val.val) = x.val.val
    have := x.property
    unfold skipNine packNine
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    change packNine (skipNine i.val) = i.val
    unfold packNine skipNine
    split_ifs <;> omega

theorem counted : readerCounts :=
  ⟨rawCount, classCount, bandCount 0 32 (by decide),
    (Nat.card_congr enumerateSmall).trans (Nat.card_fin 31),
    bandCount 32 48 (by decide), bandCount 48 49 (by decide), bandCount 32 49 (by decide)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine
