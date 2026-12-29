module

public import RFT31NineReaderDefinitions
public import RFT31TriCounts

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

theorem cells46A : accepted (key 46 false) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl⟩, rfl, rfl⟩

theorem cells46B : accepted (key 46 true) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩

theorem cells46 (b : Bool) : accepted (key 46 b) := by
  cases b
  · exact cells46A
  · exact cells46B

theorem cells47A : accepted (key 47 false) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩

theorem cells47B : accepted (key 47 true) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl⟩, rfl, rfl⟩

theorem cells47 (b : Bool) : accepted (key 47 b) := by
  cases b
  · exact cells47A
  · exact cells47B

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
