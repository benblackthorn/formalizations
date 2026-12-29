module

public import Cyc22PlaneCharacter
public import Cyc22DigitsLabelCentralFlatJetTransfer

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

open C22Digits.Center (sign gauss gauss_eval scale)

/-- One integer word, all square units. This predicate does not
postulate field automorphisms or unchanged choices of a kernel. -/
abbrev Steady (q : C22ProjectiveRoot) (z : ℂ) :=
  ∃ a : CoeffRow, ∀ k : F, k^5 = 1 → priceAt q k a = z

/-- Steadiness at each of the three vector coordinates. -/
abbrev SteadyVec (q : C22ProjectiveRoot) (b : Vec ℂ) :=
  ∀ i, Steady q (b i)

variable {q : C22ProjectiveRoot} {x y : ℂ}

theorem Steady.add (hx : Steady q x) (hy : Steady q y) : Steady q (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,fun k hk => by rw [map_add,ha k hk,hb k hk]⟩

theorem Steady.sub (hx : Steady q x) (hy : Steady q y) : Steady q (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,fun k hk => by rw [map_sub,ha k hk,hb k hk]⟩

theorem Steady.mul (hx : Steady q x) (hy : Steady q y) : Steady q (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨conv a b,fun k hk => by rw [product_price,ha k hk,hb k hk]⟩

theorem steady_one (q : C22ProjectiveRoot) : Steady q 1 := by
  refine ⟨spot 0,fun k _ => ?_⟩
  rw [priceAt,pair_spot,mul_zero,capWave_zero]

/-- Integer character value zero, one or minus one from the fifth power. -/
@[expose] def intTone :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane.tone

theorem intTone_cast (x : F) : (intTone x : ℂ) = sign x := by
  by_cases hz : x = 0 <;> by_cases hu : x^5 = 1 <;> simp [intTone,sign,AdjFold.Plane.tone,hz,hu]

theorem steady_sign (q : C22ProjectiveRoot) (x : F) : Steady q (sign x) := by
  refine ⟨multiple (intTone x) (spot 0),fun k _ => ?_⟩
  rw [priceAt,multiple_at,pair_spot,mul_zero,capWave_zero,mul_one,intTone_cast]

theorem steady_gauss (q : C22ProjectiveRoot) : Steady q (gauss q) := by
  refine ⟨intTone,fun k hk => ?_⟩
  have hp : sign k = 1 := by rw [sign,ite_eq_right (square_key hk),ite_eq_left hk]
  calc
    _ = ∑ i, sign i * capWave q (i*k) := by
      rw [priceAt,pair_eval]
      exact Finset.sum_congr rfl fun i _ => by rw [intTone_cast,mul_comm k i]
    _ = _ := by rw [gauss_eval,hp,one_mul]

theorem steady_scale (q : C22ProjectiveRoot) (a : F) : Steady q (scale q a) :=
  Steady.mul (steady_sign q a) (steady_gauss q)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
