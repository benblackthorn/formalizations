module

public import Cyc22DigitsLabelCentralFlatQuadPhysical
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

/-- Steadiness of the distinguished entry and the remaining vector. -/
abbrev Steady4 (q : C22ProjectiveRoot) (z : Four ℂ) :=
  Steady q z.1 ∧ SteadyVec q z.2

theorem square_word (q : C22ProjectiveRoot) (y : Quartet) (v : F) (hs : Steady4 q z) :
    ∃ a : CoeffRow, ∀ k : F, k^5 = 1 → priceAt q k a = wave4 q y z (k*v) := by
  obtain ⟨a,ha⟩ := hs.1
  obtain ⟨b,hb⟩ := travel q y.2 v hs.2
  refine ⟨conv (spot (v*y.1)) a + b,fun k hk => ?_⟩
  rw [map_add,product_price,ha k hk,hb k hk]
  simp only [priceAt,pair_spot,wave4,mul_assoc]

theorem square_zeros (q : C22ProjectiveRoot) (y : Quartet) (hs : Steady4 q z)
    (hz : train4 q h y z r = 0) :
    Zeros (changeKeys h (r-h) squares11) (ft q (plain4B q h y z)) := by
  obtain ⟨a,ha⟩ := square_word q y (r-h) hs
  have hw : priceAt q 1 a = 0 := by
    rw [ha 1 (one_pow _),one_mul]
    exact hz
  intro t ht
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
  have h₅ : k^5 = 1 := (colour_mem (d := true)).mp hk
  rw [plain4B,ft_synth,train4,changeKey,add_comm h,add_sub_cancel_right,mul_comm _ k,
    ← ha k h₅,transfer q hw (square_key h₅),mul_zero]

/-- The whole original five-site orbit would be killed by a
four-site nonzero signal. This uses the existing prime_cut,
not the three-term arithmetic progression test. -/
theorem train4_zero (hy : Separated y) (hz : z ≠ 0) (hs : Steady4 q z) (h r : F) :
    train4 q h y z r = 0 ↔ total4 z = 0 ∧ r = h := by
  by_cases he : r = h
  · rw [he,train_center4]
    exact (and_iff_left rfl).symm
  refine iff_of_false (fun hw => ?_) (fun hh => he hh.2)
  have hl : (changeKeys h (r-h) squares11).card = 5 := by
    rw [changeKeys,Finset.card_image_of_injective _ (change_inj h (sub_ne_zero.mpr he)),
      squares11,colour_size]
  exact live_any q h hy hz (prime_cut (live_four q h y z) (square_zeros q y hs hw)
    (by rw [four_sites hy,hl]; decide))

open Classical in
theorem live_wave4 (hy : Separated y) (hz : z ≠ 0) (hs : Steady4 q z) (h : F) :
    live (train4 q h y z) =
      if total4 z = 0 then Finset.univ.erase h else Finset.univ := by
  classical
  ext r
  rw [live_mem]
  by_cases he : total4 z = 0
  · rw [ite_eq_left he,Finset.mem_erase]
    simp only [Ne,train4_zero hy hz hs,he,true_and,Finset.mem_univ,and_true]
  rw [ite_eq_right he]
  simp only [Ne,train4_zero hy hz hs,he,false_and,not_false_eq_true,Finset.mem_univ]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
