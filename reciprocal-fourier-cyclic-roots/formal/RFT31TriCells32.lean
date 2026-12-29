module

public import RFT31NineReaderDefinitions
public import RFT31TriCounts

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

theorem cells32A : accepted (key 32 false) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩

theorem cells32B : accepted (key 32 true) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩

theorem cells32 (b : Bool) : accepted (key 32 b) := by
  cases b
  · exact cells32A
  · exact cells32B

theorem cells33A : accepted (key 33 false) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl⟩, rfl, rfl⟩

theorem cells33B : accepted (key 33 true) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩

theorem cells33 (b : Bool) : accepted (key 33 b) := by
  cases b
  · exact cells33A
  · exact cells33B

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
