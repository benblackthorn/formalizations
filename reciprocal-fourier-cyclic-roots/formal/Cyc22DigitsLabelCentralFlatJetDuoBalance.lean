module

public import Cyc22DigitsLabelCentralFlatJetDuoQuartic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming rootProduct → rootOf

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

theorem four_balance (u v h k : F) {P : Keys} (hp : P.card = 4) :
    InkBalance ∅ 1 (fun x => fourRoot u v h k x * rootOf P x) := by
  obtain ⟨a,b,c,d,ha,hb,hc,rfl⟩ := four_labels hp
  have e : (fun x => fourRoot u v h k x * rootOf {a,b,c,d} x) =
      (fun x => fourRoot u v h k x * (x-a)*(x-b)*(x-c)*(x-d)) := by
    funext x
    rw [rootOf,Finset.prod_insert ha,Finset.prod_insert hb,
      Finset.prod_insert (show c ∉ ({d} : Keys) by simp [hc]),Finset.prod_singleton]
    ring
  rw [e]
  exact ink_step (ink_step (ink_step (ink_step (ink_four ∅ u v h k) a) b) c) d

/-- The second weight is obtained without taking reciprocals.
The complete degree-eight or degree-nine sum vanishes, and
every site outside the original three-set contributes zero. -/
theorem second_moment (m : Duo u v h k N) (hc : N.card = 3)
    {i : ℕ} (hi : i ≤ 1) :
    (∑ x ∈ N, fourRoot u v h k x*rootOf (positiveKeys u v h k N) x*x^i) = 0 := by
  have he := four_balance u v h k (m.four hc) i hi
  simp only [fieldInk,ink,Finset.notMem_empty,ite_false,Int.cast_one,one_mul,
    Finset.sum_empty,mul_zero] at he
  refine Eq.trans ?_ he
  refine Finset.sum_subset (Finset.subset_univ N) ?_
  intro x _ hx
  rw [joined_support hx,zero_mul]

/-- Vanishing total and vanishing first moment over the given keys. -/
abbrev PairZero (N : Keys) (f : F → F) :=
  (∑ x ∈ N, f x) = 0 ∧ (∑ x ∈ N, f x*x) = 0

theorem quartic_zero (m : Duo u v h k N) (hc : N.card = 3) :
    PairZero N (fun x => fourRoot u v h k x*rootOf (positiveKeys u v h k N) x) := by
  constructor
  · simpa only [pow_zero,mul_one] using second_moment m hc (by decide : 0 ≤ 1)
  simpa only [pow_one] using second_moment m hc (by decide : 1 ≤ 1)

theorem pair_zero {P : Keys} (f : F → F) {a b c : F}
    (ha : a ∉ ({b,c} : Keys)) (hb : b ≠ c) (hp : P = {a,b,c})
    (he : PairZero P f) :
    f a+f b+f c = 0 ∧ f a*a+f b*b+f c*c = 0 := by
  simpa only [PairZero,hp,Finset.sum_insert ha,Finset.sum_pair hb,add_assoc] using he

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
