module

public import Cyc22DigitsLabelCentralFlatQuadBracket
import Mathlib.Tactic.IntervalCases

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

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

variable {l m : Four ℤ} {δ ν : F} {α β : ℂ}

/-- Set of powers from the zeroth through the third. -/
abbrev initialPowers (a : F) : Keys := {1,a,a^2,a^3}

theorem initial_four (ha : a ≠ 0) (hp : a ≠ 1) (hm : a ≠ -1) :
    (initialPowers a).card = 4 := by
  have hh := ZMod.val_lt a
  revert ha hp hm
  rw [← ZMod.natCast_zmod_val a]
  generalize a.val = n at hh ⊢
  interval_cases n <;> decide

theorem ratio_transit (ht : Separated t) (hg : contrast q t l m (-δ) δ ≠ 0)
    (hv : v ≠ 0) (hu : contrast q t l m u v = 0)
    (hh : contrast q t l m v δ = 0) : contrast q t l m u δ = 0 := by
  have he : evaluate4 q t l v * contrast q t l m u δ =
      evaluate4 q t l δ * contrast q t l m u v +
      evaluate4 q t l u * contrast q t l m v δ := by unfold contrast; ring
  rw [hu,hh,mul_zero,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left (first_live ht hg hv)

/-- A second zero forces a geometric progression of zeros. No
complex division at a possibly zero denominator is needed. -/
theorem ratio_cycle (ht : Separated t) (hd : δ ≠ 0)
    (hg : contrast q t l m (-δ) δ ≠ 0) (ha : a ≠ 0)
    (he : contrast q t l m (a*δ) δ = 0) (n : ℕ) :
    contrast q t l m (a^n * δ) δ = 0 := by
  induction n with
  | zero => rw [pow_zero,one_mul,contrast,mul_comm,sub_self]
  | succ n ih =>
    apply ratio_transit ht hg (mul_ne_zero (pow_ne_zero n ha) hd) _ ih
    rw [pow_succ,mul_assoc]
    exact contrast_move (pow_ne_zero n ha) he

theorem ratio_loud (ht : Separated t) (hd : δ ≠ 0) (hv : ν ≠ 0) (hn : ν ≠ δ)
    (hg : contrast q t l m (-δ) δ ≠ 0) : contrast q t l m ν δ ≠ 0 := by
  intro he
  let a := ν / δ
  have ha : a ≠ 0 := div_ne_zero hv hd
  have hh : a*δ = ν := div_mul_cancel₀ ν hd
  have hp : a ≠ 1 := by
    intro h
    rw [h,one_mul] at hh
    exact hn hh.symm
  have hm : a ≠ -1 := by
    intro h
    rw [h,neg_one_mul] at hh
    rw [← hh] at he
    exact hg he
  have hw := ratio_cycle ht hd hg ha (by rw [hh]; exact he)
  have h₄ : (changeKeys 0 δ (initialPowers a)).card = 4 := by
    rw [changeKeys,Finset.card_image_of_injective _ (change_inj 0 hd),initial_four ha hp hm]
  have hz : Zeros (changeKeys 0 δ (initialPowers a))
      (ft q (plain4B q 0 t (crossWord q t l m δ))) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    rw [plain4B,ft_synth,train4,sub_zero,cross_value,changeKey,zero_add,mul_comm δ s]
    apply mul_eq_zero.mpr
    right
    simp only [initialPowers,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · simpa only [pow_zero] using hw 0
    · simpa only [pow_one] using hw 1
    · exact hw 2
    exact hw 3
  exact live_any q 0 ht (cross_ne hg)
    (prime_cut (live_four q 0 _ _) hz (by rw [four_sites ht,h₄]))

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
