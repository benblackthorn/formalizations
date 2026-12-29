module

public import RFT31NineReaderDefinitions
public import RFT31TriCounts

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

theorem cells42A : accepted (key 42 false) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩

theorem cells42B : accepted (key 42 true) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl⟩, rfl, rfl⟩

theorem cells42 (b : Bool) : accepted (key 42 b) := by
  cases b
  · exact cells42A
  · exact cells42B

theorem cells43A : accepted (key 43 false) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩

theorem cells43B : accepted (key 43 true) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl⟩, rfl, rfl⟩

theorem cells43 (b : Bool) : accepted (key 43 b) := by
  cases b
  · exact cells43A
  · exact cells43B

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
