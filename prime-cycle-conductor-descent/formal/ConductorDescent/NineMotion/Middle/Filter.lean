module

public import ConductorDescent.NineMotion.Middle.Caps
public import ConductorDescent.NineMotion.Middle.Signed
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A necessary test before choosing the five-element mask

Add the two halves of the spectrum. Test all fourteen
inequalities in the resulting word.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

open Lanes Pentagon.Binary Finset Triples

/-- The seed mask’s autocorrelation score in direction k. -/
@[expose] def lower (i : ℕ) (k : ℕ) := energy (alone (seed i)) (lag k)

/-- Pack the fourteen lower bounds in 22-bit fields. -/
@[expose] def minimum (i : ℕ) := word 14 22 (lower i)

/-- Read the energies in opposite directions before comparing. -/
@[expose] def possible (i z : ℕ) : Bool :=
  let x := low z
  let t := ((piece x 0 (14*22) : ℤ) + (x >>> (14*22)))
  signs 14 22 (2*t - 3*minimum i) == stripe 14 22

private theorem halves {f : ℕ → ℤ} {n w : ℕ} (h : fits (n+n) w f) (hw : 0 < w) :
    let x := (word (n+n) w f).toNat
    (piece x 0 (n*w) : ℤ) + (x >>> (n*w)) =
      word n w (fun k => f k + f (n+k)) := by
  have h₁ : fits n w f := fun i hi => h i (by omega)
  have h₂ : fits n w (fun k => f (n+k)) := fun i hi => h _ (by omega)
  have he : word (n+n) w f =
      word n w f + (2:ℤ)^(n*w) * word n w (fun k => f (n+k)) := by
    rw [word,sum_range_add,word,word,mul_sum]
    simp only [Nat.add_mul,pow_add,mul_assoc]
  dsimp only
  have hx : (word (n+n) w f).toNat =
      (word n w f).toNat + 2^(n*w) * (word n w (fun k => f (n+k))).toNat := by
    apply Int.ofNat_inj.mp
    simp only [Int.toNat_of_nonneg (natural h),Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,Int.toNat_of_nonneg (natural h₁),Int.toNat_of_nonneg (natural h₂)]
    exact he
  rw [hx,first_field (short hw h₁),divide (short hw h₁),Int.toNat_of_nonneg (natural h₁),
    Int.toNat_of_nonneg (natural h₂),plus]

theorem Match.first_pass {i r : ℕ} {d : Site} {T U V : Mask} (h : Match i r d T U V) :
    possible i (target r d.val U.card) = true := by
  let f := fun k => 2 * (spectrum r d k + spectrum r d (14+k)) - 3 * lower i k
  have hb (k : ℕ) (hk : k < 14) : 0 ≤ f k ∧ f k ≤ 2048000 := by
    have ht := lag_ne hk
    have := h.initial ht
    have := h.limits ht
    have := h.limits (neg_ne_zero.mpr ht)
    have := first_range h.seed_lt ht
    simp only [f,spectrum,frequency,ite_eq_left hk,ite_eq_right (show ¬14+k < 14 by omega),
      Nat.add_sub_cancel_left,lower]
    omega
  have hr : room 14 22 f := by
    intro k hk
    have := hb k hk
    omega
  unfold possible minimum
  dsimp only
  rw [h.read_low,halves (n := 14) h.spec_fit (by decide),times,times,minus,beq_iff_eq]
  change signs 14 22 (word 14 22 f) = _
  apply Nat.cast_injective (R := ℤ)
  rw [sign_word (by decide) hr,stripe_word _ (by decide)]
  exact word_congr fun k hk => by rw [flag,decide_eq_true (hb k hk).1]; rfl

end ConductorDescent.NineMotion.Middle.Pairs
