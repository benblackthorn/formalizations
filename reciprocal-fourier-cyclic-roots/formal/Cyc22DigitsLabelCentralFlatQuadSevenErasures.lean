module

public import Cyc22DigitsLabelCentralFlatQuadSevenTwoProjections

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Low

variable {N : Keys}

theorem omit_one (L : Keys) (hn : N.card = 2) (g : F → F → F) :
    (∑ x ∈ N, roots L x * g x (x^2)) =
      ∑ v ∈ N, weight L (N.erase v) * g (Low.total (N.erase v)) (Low.second (N.erase v)) := by
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp hn
  have ea : ({a,b}:Keys).erase a = {b} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have eb : ({a,b}:Keys).erase b = {a} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have ha : a ∉ ({b}:Keys) := by simpa using ab
  simp only [Finset.sum_insert ha,Finset.sum_singleton,ea,eb,weight_one,Low.total,Low.second]
  rw [add_comm]

/-- The ordered two-variable sum is *minus* twice the omitted-node
sum. The two orders give a factor two; weight_two gives the sign. -/
theorem omit_two (L : Keys) (hn : N.card = 3) (g : F → F → F) :
    (∑ x ∈ N, ∑ v ∈ N, roots L x * roots L v *
      ((x-v)^2 * g (x+v) (x^2+v^2))) =
      -2 * ∑ v ∈ N, weight L (N.erase v) *
        g (Low.total (N.erase v)) (Low.second (N.erase v)) := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp hn
  have ea : ({a,b,c}:Keys).erase a = {b,c} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have eb : ({a,b,c}:Keys).erase b = {a,c} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have ec : ({a,b,c}:Keys).erase c = {a,b} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have ha : a ∉ ({b,c}:Keys) := by simp [ab,ac]
  have hab : a ∉ ({b}:Keys) := by simpa using ab
  have hac : a ∉ ({c}:Keys) := by simpa using ac
  have hb : b ∉ ({c}:Keys) := by simpa using bc
  simp only [Finset.sum_insert ha,Finset.sum_insert hb,Finset.sum_insert hab,
    Finset.sum_insert hac,Finset.sum_singleton,ea,eb,ec,weight_two L ab,
    weight_two L ac,weight_two L bc,Low.total,Low.second]
  rw [add_comm b a,add_comm c a,add_comm c b,add_comm (b^2) (a^2),
    add_comm (c^2) (a^2),add_comm (c^2) (b^2)]
  ring

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
