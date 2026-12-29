module

public import Cyc22DigitsLabelCentralFlatJetDuoSeeds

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

/-- Alternating sum over the six permutations of a triple of coefficients. -/
abbrev lineTest (g : CoeffRow) (y : Labels) (u v a : F) : ℤ :=
  g (dotAt y u v a) + g (dotAt y v a u) + g (dotAt y a u v) -
    (g (dotAt y u a v) + g (dotAt y a v u) + g (dotAt y v u a))

/-- Nested alternating line tests for two label triples. -/
abbrev productTest (g : CoeffRow) (y t : Labels) (u v h k a : F) : ℤ :=
  lineTest (fun i => lineTest (fun j => g (i+j)) (-t) h k a) y u v a

theorem pair_line (g : CoeffRow) (y t : Labels) (u v h k a : F) :
    pairWith g (joinedOrbit y t u v h k a) = productTest g y t u v h k a := by
  rw [joinedOrbit,nested_pair]
  simp only [orbit_at,productTest,lineTest]

theorem line_total (f : F → CoeffRow) (y : Labels) (u v : F) (L : ℤ)
    (hf : ∀ (j : Fin 3) (c : F), (∑ a, f a (c+a*y j)) = L) :
    (∑ a, lineTest (f a) y u v a) = 0 := by
  have a₀ (s r : F) : (∑ a, f a (dotAt y a s r)) = L := by
    refine Eq.trans ?_ (hf 0 (s*y 1+r*y 2))
    refine Finset.sum_congr rfl fun a _ => ?_
    apply congrArg (f a)
    unfold dotAt
    ring
  have a₁ (s r : F) : (∑ a, f a (dotAt y s a r)) = L := by
    refine Eq.trans ?_ (hf 1 (s*y 0+r*y 2))
    refine Finset.sum_congr rfl fun a _ => ?_
    apply congrArg (f a)
    unfold dotAt
    ring
  have a₂ (s r : F) : (∑ a, f a (dotAt y s r a)) = L := hf 2 (s*y 0+r*y 1)
  simp only [lineTest,Finset.sum_sub_distrib,Finset.sum_add_distrib,a₀,a₁,a₂,sub_self]

/-- This cancellation is integral. For each pair of row
keys the coefficient of a is yᵢ−tⱼ, never zero. Each
unsigned term runs through every residue exactly once. -/
theorem complete_total (g : CoeffRow) (ha : Disjoint (Sites y) (Sites t))
    (u v h k : F) : (∑ a, productTest g y t u v h k a) = 0 := by
  unfold productTest
  refine line_total (fun a i => lineTest (fun j => g (i+j)) (-t) h k a) y u v 0 ?_
  intro i c
  refine line_total (fun a z => g (c+a*y i+z)) (-t) h k (∑ x, g x) ?_
  intro j r
  have hn : y i-t j ≠ 0 :=
    sub_ne_zero.mpr fun e => Finset.disjoint_left.mp ha (in_sites y i)
      (by rw [e]; exact in_sites t j)
  refine Eq.trans ?_ (Equiv.sum_comp (changeEquiv (c+r) hn) g)
  refine Finset.sum_congr rfl fun a _ => ?_
  apply congrArg g
  change c+a*y i+(r+a*(-t j)) = changeKey (c+r) (y i-t j) a
  unfold changeKey
  ring

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
