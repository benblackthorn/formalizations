module

public import RFT31T39ReaderStatement
public import RFT31T39ReaderClass
import RFT31NamedResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre NinthRoster.NinthFibre
open NinthRoster.RigidTrace NinthRoster.LaurentImages T39Parity T39Channels T39Word

variable {ω u ξ : ℂ} {d : Bool} {x y : Pair} {g : Move}

open NamedNine

theorem atKey (k : Index) (y : Pair) (h : ReaderSame (key k) y) :
    allConductors y ∧ fixedClass y := by
  obtain ⟨ht,hf⟩ := byKey k y h
  refine ⟨ht,?_⟩
  by_cases he : k.val = 9
  · have hk : k = 9 := Fin.ext he
    rw [hk] at h
    exact exceptionalClass h
  exact hf he

theorem atInput (r : Input) (y : Pair) (h : ReaderSame (entry r) y) :
    allConductors y ∧ fixedClass y := by
  obtain ⟨ht,hf⟩ := byEntry r y h
  refine ⟨ht,?_⟩
  by_cases he : r = .ternary 9
  · subst r
    exact exceptionalClass h
  exact hf he

/-- No exceptional index remains in either quantifier. -/
theorem fullNamedNinth : allNamed :=
  ⟨finiteNamedNinth.1,finiteNamedNinth.2.1,finiteNamedNinth.2.2.1,atKey,atInput⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader
