module

public import Cyc22BalancedSecondPanel

/-!
# Normalize at the sixth moment, keeping both actual evaluation sets
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Full, short, and their coefficient tables. The short table is doubled:
off zero the signed model has values ±2, not ±1. -/
@[expose] noncomputable def H (h : Tab) (j m : ℕ) : F :=
  (mom h 1 6 0)⁻¹ * mom h 1 j m

/-- Signed mixed moment normalized by the unsigned sixth moment. -/
@[expose] noncomputable def J (P : Panel) (h : Tab) (j m : ℕ) : F :=
  (2*(mom h 1 6 0)⁻¹) * mom h P.cut.sign j m

/-- Scaled unsigned moment at complementary indices. -/
@[expose] noncomputable def Uc (h : Tab) (n j : ℕ) : F := fi j * H h j (n-j)

/-- Scaled signed moment at complementary indices. -/
@[expose] noncomputable def Vc (P : Panel) (h : Tab) (n j : ℕ) : F :=
  fi j * J P h j (n-j)

/-- Constancy of a field function on a prescribed set. -/
abbrev ConstantOn (T : Finset F) (f : F → F) : Prop :=
  ∃ b : F, ∀ d ∈ T, f d = b

variable {P : Panel} {h : Tab}

theorem H6 (s : Lift P.cut h) : H h 6 0 = 1 := inv_mul_cancel₀ (pivot s)

theorem Hlow (s : Lift P.cut h) {j m : ℕ} (hj : j+m ≤ 5) : H h j m = 0 := by
  rw [H,zero_low s hj,mul_zero]

theorem long_scaled (h : Tab) (n : ℕ) (x : F) :
    poly (Uc h n) n x = (mom h 1 6 0)⁻¹ * poly (coeff h 1 n) n x := by
  rw [poly,poly,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Uc,H,coeff]
  ring

theorem short_scaled (P : Panel) (h : Tab) (n : ℕ) (x : F) :
    poly (Vc P h n) n x = 2*(mom h 1 6 0)⁻¹ * poly (coeff h P.cut.sign n) n x := by
  rw [poly,poly,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Vc,J,coeff]
  ring

theorem Ulow (s : Lift P.cut h) {n : ℕ} (hn : n < 10) (d : F) (hd : d ∈ P.C) :
    poly (Uc h n) n d = 0 := by
  rw [long_scaled,s.long_low hn d hd,mul_zero]

theorem Uflat (s : Lift P.cut h) {n : ℕ} (hn : n ≤ 10) :
    ConstantOn P.C (poly (Uc h n) n) := by
  rcases eq_or_lt_of_le hn with rfl | ht
  · obtain ⟨b,_,hb⟩ := s.long_top
    refine ⟨(mom h 1 6 0)⁻¹ * (fi 10 * (-1 * (b : F))),?_⟩
    intro d hd
    rw [long_scaled,hb d hd]
  · exact ⟨0,Ulow s ht⟩

theorem Vflat (s : Lift P.cut h) {n : ℕ} (hn : n ≤ 10) :
    ConstantOn P.D (poly (Vc P h n) n) := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < P.D.card by rw [P.nd]; decide)
  refine ⟨poly (Vc P h n) n e,?_⟩
  intro d hd
  rw [short_scaled,short_scaled,s.short_eq hn d hd e he]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
