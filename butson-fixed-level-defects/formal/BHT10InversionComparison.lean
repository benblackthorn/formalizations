module

public import BHT10InversionStatement
public import BHT10OrderedSpan

public section

noncomputable section
namespace BHT10Inversion

theorem comparison : numerical := by
  intro p pp hp
  have h := BHT10.inversion_core p hp
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,BHT10.Ordered.readout p hp⟩

-- The true formula includes the initial gcd(0,4), not just i = 1,2,3.
theorem zero_slot :
    Nat.gcd 0 4 = 4 ∧ gamma 4 = 8 ∧
    full Complex.ofRealHom (seed 5) = 29 ∧
    full Complex.ofRealHom (seed 5) ≠
      (9*5-3)/2 + (gamma 4 - Nat.gcd 0 4) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have e : full Complex.ofRealHom (seed 5) = (9*5-3)/2 + gamma 4 :=
    (comparison 5 (by decide)).2.2.2.2.1
  rw [e]
  decide

end BHT10Inversion
