module

public import Cyc22DigitsLabelCentralFlatQuadSevenRows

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

namespace Low

variable {q : C22ProjectiveRoot} {x y : ℂ}

/-- Integer combinations of the original eleventh-root phases.
Neither division by two nor a reduced finite-field rank is used. -/
@[expose] def Whole (q : C22ProjectiveRoot) (x : ℂ) : Prop :=
  ∃ a : CoeffRow, priceAt q 1 a = x

/-- A single integer coefficient on the original exponent axis. -/
@[expose] def atom (i : F) : CoeffRow := fun j => if j = i then 1 else 0

theorem atom_price (q : C22ProjectiveRoot) (i : F) :
    priceAt q 1 (atom i) = capWave q i := by
  rw [priceAt,pair_eval]
  simp [atom]

theorem Whole.wave (q : C22ProjectiveRoot) (d : F) : Whole q (capWave q d) :=
  ⟨atom d,atom_price q d⟩

theorem Whole.zero (q : C22ProjectiveRoot) : Whole q 0 :=
  ⟨0,map_zero _⟩

theorem Whole.one (q : C22ProjectiveRoot) : Whole q 1 := by
  simpa only [capWave_zero] using Whole.wave q 0

theorem Whole.add (hx : Whole q x) (hy : Whole q y) : Whole q (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,map_add _ _ _⟩

theorem Whole.sub (hx : Whole q x) (hy : Whole q y) : Whole q (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,map_sub _ _ _⟩

theorem Whole.mul (hx : Whole q x) (hy : Whole q y) : Whole q (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨conv a b,price_conv q a b⟩

theorem Whole.eleven (q : C22ProjectiveRoot) : Whole q 11 := by
  refine ⟨multiple 11 (atom 0),?_⟩
  rw [price_multiple,atom_price,capWave_zero,mul_one]
  norm_num

theorem Whole.sum {I : Type} (S : Finset I) (f : I → ℂ)
    (hf : ∀ x ∈ S, Whole q (f x)) : Whole q (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Whole.zero q
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
