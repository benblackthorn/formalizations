module

public import RFT31NineReaderDefinitions
public import RFT31TriCounts

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

theorem cells48A : accepted (key 48 false) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl⟩, rfl, rfl⟩

theorem cells48B : accepted (key 48 true) := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl⟩, rfl, rfl⟩

theorem cells48 (b : Bool) : accepted (key 48 b) := by
  cases b
  · exact cells48A
  · exact cells48B

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
