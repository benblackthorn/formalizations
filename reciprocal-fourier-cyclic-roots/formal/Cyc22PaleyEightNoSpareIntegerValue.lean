module

public import Cyc22PaleyEightNoSpareSeven

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

/-- Evaluation at q, recording the mass at the trivial character.
The coefficient row is integral, including for signed determinants. -/
abbrev IntegralAt (q : C22ProjectiveRoot) (x : ℂ) (n : ℤ) :=
  ∃ r : CoeffRow, priceAt q 1 r = x ∧ massAt r = n

variable {q : C22ProjectiveRoot} {x y : ℂ} {n m : ℤ}

theorem IntegralAt.add (h : IntegralAt q x n) (k : IntegralAt q y m) :
    IntegralAt q (x+y) (n+m) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a+b,map_add _ _ _,map_add _ _ _⟩

theorem IntegralAt.sub (h : IntegralAt q x n) (k : IntegralAt q y m) :
    IntegralAt q (x-y) (n-m) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a-b,map_sub _ _ _,map_sub _ _ _⟩

theorem IntegralAt.mul (h : IntegralAt q x n) (k : IntegralAt q y m) :
    IntegralAt q (x*y) (n*m) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨conv a b,price_conv q a b,mass_conv a b⟩

theorem IntegralAt.neg (h : IntegralAt q x n) : IntegralAt q (-x) (-n) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨-a,map_neg _ _,map_neg _ _⟩

theorem integral_zero (q : C22ProjectiveRoot) : IntegralAt q 0 0 :=
  ⟨0,map_zero _,map_zero _⟩

theorem integral_wave (q : C22ProjectiveRoot) (u : F) : IntegralAt q (capWave q u) 1 :=
  ⟨spot u,by rw [priceAt,pair_spot,one_mul],pair_spot _ _⟩

theorem integral_int (q : C22ProjectiveRoot) (n : ℤ) : IntegralAt q (n : ℂ) n := by
  obtain ⟨a,he,hm⟩ := integral_wave q 0
  exact ⟨multiple n a,by rw [price_multiple,he,capWave_zero,mul_one],
    by rw [mass_multiple,hm,mul_one]⟩

theorem integral_minor (q : C22ProjectiveRoot) (y : CentralFold.TripleJets.Labels) (a b c : F) :
    IntegralAt q (minor q y a b c) 0 :=
  ⟨orbit y a b c,rfl,orbit_mass _ _ _ _⟩

theorem IntegralAt.massLead (h : IntegralAt q x 0) (k : IntegralAt q y n) :
    IntegralAt q (x*y) 0 := by simpa only [zero_mul] using h.mul k

theorem IntegralAt.massTrail (h : IntegralAt q x n) (k : IntegralAt q y 0) :
    IntegralAt q (x*y) 0 := by simpa only [mul_zero] using h.mul k

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
