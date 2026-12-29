module

public import RFT31TernCounts

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26

theorem checked22 : checkedKey 22 := by
  constructor
  · intro b
    cases b
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
        ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩,
        ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
        ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩,
        ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩
  · intro j
    fin_cases j <;> rfl

theorem checked23 : checkedKey 23 := by
  constructor
  · intro b
    cases b
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
        ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩,
        ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
        ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl⟩,
        ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩
  · intro j
    fin_cases j <;> rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26
