module

public import Cyc22DigitsLabelCentralFlatJetDuoIsolation

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

variable {g : Slope} {x a b : F}

theorem zero_pair (ha : g.pol x = 0) (hb : g.pol a = 0) (hn : x ≠ a) :
    x+a = g.beta := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  calc
    _ = g.pol x-g.pol a := by unfold Slope.pol; ring
    _ = _ := by rw [ha,hb,sub_self,mul_zero]

/-- The signed three-point Hankel determinant does not vanish.
No division by a fibre denominator is made at this stage. -/
theorem Slope.Exact.regular (e : g.Exact N h k) (hc : N.card = 3)
    (m : Duo 1 (-1) h k N) : g.det ≠ 0 := by
  intro hz
  obtain ⟨x,a,b,hx,hy,ha,hN⟩ := Finset.card_eq_three.mp hc
  have hp (r : F) (hr : r ∈ N) : g.pol r = 0 := (e.isolate hc m hr).2 hz
  have he := hp x (by rw [hN]; simp)
  have hf := hp a (by rw [hN]; simp)
  have hg := hp b (by rw [hN]; simp)
  exact ha (add_left_cancel ((zero_pair he hf hx).trans (zero_pair he hg hy).symm))

theorem Slope.Exact.fibre (e : g.Exact N h k) (hc : N.card = 3)
    (m : Duo 1 (-1) h k N) (hx : x ∈ N) :
    g.pol x ≠ 0 ∧ g.key x = ∑ a ∈ N, a := by
  have hr := (e.isolate hc m hx).1
  have hp : g.pol x ≠ 0 := fun he => e.regular hc m (by rw [hr,he,zero_mul])
  have hf : fastRatio g.det (g.pol x) = x+g.beta-∑ a ∈ N, a := by
    apply mul_right_cancel₀ hp
    rw [fast_right hp,hr,mul_comm (g.pol x)]
  exact ⟨hp,by rw [Slope.key,hf]; ring⟩

/-- Fibre of the rational key excluding four marks and all denominator zeros. -/
abbrev Slope.cell (g : Slope) (h k e : F) : Keys :=
  Finset.univ.filter fun x =>
    x ≠ 1 ∧ x ≠ -1 ∧ x ≠ h ∧ x ≠ k ∧ g.pol x ≠ 0 ∧ g.key x = e

theorem Slope.Exact.subset (e : g.Exact N h k) (hc : N.card = 3)
    (m : Duo 1 (-1) h k N) : N ⊆ g.cell h k (∑ a ∈ N, a) := by
  intro x hx
  obtain ⟨a,b,c,d⟩ := m.distinct hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,a,b,c,d,e.fibre hc m hx⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
