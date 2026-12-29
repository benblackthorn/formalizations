module

public import Cyc22DigitsLabelCentralFlatQuadNeedle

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

/-- Negated scaled pair evaluation at the gap between the two marked keys. -/
abbrev corner4 (q : C22ProjectiveRoot) (h k r a : F) (t y : Quartet)
    (l m : Four ℤ) :=
  -(ink q (choiceAt h k) a *
    runPair q (shift4 r a t) l m (k-h) (signedAt t l y.1) (signedAt t m y.1))

/-- Common level set of two signed words based at the distinguished site. -/
abbrev pairZeros (t y : Quartet) (l m : Four ℤ) : Keys :=
  Finset.univ.filter fun x =>
    signedAt t l x = signedAt t l y.1 ∧ signedAt t m x = signedAt t m y.1

/-- Nonvanishing of at least one signed reading or one total. -/
abbrev pulses (t y : Quartet) (l m : Four ℤ) :=
  ¬ (signedAt t l y.1 = 0 ∧ signedAt t m y.1 = 0 ∧ mass4 l = 0 ∧ mass4 m = 0)

/-- Nonzero gap with pair level set exactly the given quartet. -/
abbrev Fuse (t y : Quartet) (l m : Four ℤ) (j : ℕ) :=
  LitGap t l m ∧ pairZeros t y l m = positions y ∧ pulses t y l m ∧ used4 l m + j = 4

theorem close_label (q : C22ProjectiveRoot) (hn : h ≠ k) (r : F) (ha : a ≠ 0)
    (ht : Separated t) {j : ℕ} (hh : Fuse t y l m j) (x : F) :
    lamp q h k * row4 (shift4 r a t) (crossWord q (shift4 r a t) l m (k-h))
      (changeKey r a x) + corner4 q h k r a t y l m = 0 ↔ x ∈ positions y := by
  have hd := sub_ne_zero.mpr hn.symm
  have hg := shifted_gap q r ha hh.1 hd
  rw [cross_row,corner4,← hh.2.1,pairZeros,Finset.mem_filter,
    and_iff_right (Finset.mem_univ _)]
  have he (u v w e : ℤ) :
      lamp q h k * (sign a * runPair q (shift4 r a t) l m (k-h) u v) +
        -(ink q (choiceAt h k) a * runPair q (shift4 r a t) l m (k-h) w e) =
      ink q (choiceAt h k) a *
        runPair q (shift4 r a t) l m (k-h) (u-w : ℤ) (v-e : ℤ) := by
    simp only [lamp,ink,runPair,Int.cast_sub]
    ring
  rw [he,mul_eq_zero,or_iff_right (ink_ne q _ ha),run_int (shift_clean r ha ht) hd hg,
    sub_eq_zero,sub_eq_zero]

theorem fuse_off (q : C22ProjectiveRoot) (hn : h ≠ k) (r : F) (ha : a ≠ 0)
    (ht : Separated t) {j : ℕ} (hh : Fuse t y l m j) (x : F) :
    lamp q h k * row4 (shift4 r a t) (crossWord q (shift4 r a t) l m (k-h)) x +
      corner4 q h k r a t y l m = 0 ↔ x ∈ positions (shift4 r a y) := by
  obtain ⟨s,hs⟩ := (changeEquiv r ha).surjective x
  change changeKey r a s = x at hs
  rw [← hs,shift_sites,change_mem r ha,close_label q hn r ha ht hh]

theorem fuse_word (q : C22ProjectiveRoot) (hn : h ≠ k) (r : F) (ha : a ≠ 0)
    (ht : Separated t) {j : ℕ} (hh : Fuse t y l m j) :
    HWord q h k (shift4 r a t) (positions (shift4 r a y))
      (crossWord q (shift4 r a t) l m (k-h)) (corner4 q h k r a t y l m) := by
  refine ⟨cross_ne (shifted_gap q r ha hh.1 (sub_ne_zero.mpr hn.symm)),?_,
    fun x hx => (fuse_off q hn r ha ht hh x).mpr hx⟩
  rw [cross_value,contrast,mul_comm,sub_self]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
