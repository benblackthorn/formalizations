module

public import RFT31TernCounts

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26

theorem checked06 : checkedKey 6 := by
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

theorem checked07 : checkedKey 7 := by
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
