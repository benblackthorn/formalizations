module

public import RFT31NineReaderDefinitions
public import RFT31TriCounts

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

theorem cells36A : accepted (key 36 false) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩

theorem cells36B : accepted (key 36 true) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl⟩, rfl, rfl⟩

theorem cells36 (b : Bool) : accepted (key 36 b) := by
  cases b
  · exact cells36A
  · exact cells36B

theorem cells37A : accepted (key 37 false) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩

theorem cells37B : accepted (key 37 true) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl⟩, rfl, rfl⟩

theorem cells37 (b : Bool) : accepted (key 37 b) := by
  cases b
  · exact cells37A
  · exact cells37B

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
