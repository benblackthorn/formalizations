module

public import Cyc22DigitsLabelCentralFlatQuadFuse
import Mathlib.Data.Finset.BooleanAlgebra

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

theorem pulse_mix (ht : Separated t) (hd : δ ≠ 0)
    (hg : contrast q t l m (-δ) δ ≠ 0) (d : Bool) (ha : a ≠ 0)
    (x y i j : ℤ) (hp : ¬ (x = 0 ∧ y = 0 ∧ i = 0 ∧ j = 0)) :
    -(ink q d a * runPair q t l m δ x y) + runPair q t l m δ i j ≠ 0 := by
  have he :
      -(ink q d a * runPair q t l m δ x y) + runPair q t l m δ i j =
      runPair q t l m δ (mix (ink q d a) i (-x)) (mix (ink q d a) j (-y)) := by
    simp only [runPair,mix,Int.cast_neg]
    ring
  intro hz
  rw [he,runPair,split_price ht hd hg (ink_steady q d a i (-x))
    (ink_steady q d a j (-y)),ink_zero q d ha,ink_zero q d ha,neg_eq_zero,neg_eq_zero] at hz
  exact hp ⟨hz.1.2,hz.2.2,hz.1.1,hz.2.1⟩

theorem fuse_pulses (q : C22ProjectiveRoot) (hn : h ≠ k) (r : F) (ha : a ≠ 0)
    (ht : Separated t) {j : ℕ} (hh : Fuse t y l m j) :
    let z := crossWord q (shift4 r a t) l m (k-h)
    let w := corner4 q h k r a t y l m
    w + total4 z ≠ 0 ∧ w - total4 z ≠ 0 := by
  have hd := sub_ne_zero.mpr hn.symm
  have hx := pulse_mix (shift_clean r ha ht) hd (shifted_gap q r ha hh.1 hd)
    (choiceAt h k) ha (signedAt t l y.1) (signedAt t m y.1)
  dsimp only
  rw [cross_sum,corner4]
  refine ⟨hx _ _ hh.2.2.1,?_⟩
  have hp : ¬ (signedAt t l y.1 = 0 ∧ signedAt t m y.1 = 0 ∧
      -mass4 l = 0 ∧ -mass4 m = 0) := by
    rw [neg_eq_zero,neg_eq_zero]
    exact hh.2.2.1
  have he : -runPair q (shift4 r a t) l m (k-h) (mass4 l) (mass4 m) =
      runPair q (shift4 r a t) l m (k-h) (-mass4 l : ℤ) (-mass4 m : ℤ) := by
    simp only [runPair,Int.cast_neg]
    ring
  rw [sub_eq_add_neg,he]
  exact hx _ _ hp

theorem fuse_second (q : C22ProjectiveRoot) (hn : h ≠ k) (r : F) (ha : a ≠ 0)
    (ht : Separated t) {j : ℕ} (hh : Fuse t y l m j) :
    let X := shift4 r a t
    let z := crossWord q X l m (k-h)
    let w := corner4 q h k r a t y l m
    (channelBin q (voidA q h k w X z) (plain4B q h X z)).2 = 0 := by
  have hd := sub_ne_zero.mpr hn.symm
  have hp := fuse_pulses q hn r ha ht hh
  have H := impulse_frequencies q (M := train4 q h (shift4 r a t)
    (crossWord q (shift4 r a t) l m (k-h))) (τ := corner4 q h k r a t y l m) hn
    (by rw [train_center4]; exact hp.1)
    (by rw [train_center4]; exact hp.2)
    (fuse_word q hn r ha ht hh).twin
    (fun x h₁ h₂ => by
      rw [train4,cross_value]
      exact ratio_loud (shift_clean r ha ht) hd (sub_ne_zero.mpr h₁)
        (fun e => h₂ (by simpa only [sub_add_cancel] using congrArg (fun z => z+h) e))
        (shifted_gap q r ha hh.1 hd))
  have h₀ := (cut_band hn).toMarks.un
  dsimp only
  unfold channelBin voidA plain4B
  simp only [H.1,H.2,dark,Finset.card_insert_of_notMem h₀,cut_card hn,Finset.card_compl,
    fullSet,palette_size,ZMod.card]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
