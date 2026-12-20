module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

public section

/-! An inert prime can exclude all cyclic ternary mates of a single word. -/

namespace TernaryMate

open Finset
open scoped BigOperators QuadraticAlgebra

/-- The quadratic algebra with the Eisenstein multiplication law. -/
abbrev Eis (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) (-1)

/-- The exact three Eisenstein letters, indexed by their exponents. -/
@[expose] def letter {R : Type*} [CommRing R] (e : ZMod 3) : Eis R :=
  if e = 0 then 1 else if e = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

/-- Periodic correlation with conjugation on the later site. -/
@[expose] def lag {G R : Type*} [Fintype G] [AddCommGroup G] [CommRing R]
    (w : G → ZMod 3) (s : G) : Eis R :=
  ∑ j, letter (w j) * star (letter (w (j+s)))

/-- Ordinary ternary Legendre equations, in the basis 1 and a primitive cube root. -/
@[expose] def IsPair {G : Type*} [Fintype G] [AddCommGroup G] (a b : G → ZMod 3) : Prop :=
  ∀ s : G, s ≠ 0 → lag (R := ℤ) a s + lag (R := ℤ) b s = -2

private def reduceEis (R : Type*) [CommRing R] : Eis ℤ →+* Eis R where
  toFun x := ⟨x.re, x.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

private theorem reduce_letter {R : Type*} [CommRing R] (e : ZMod 3) :
    reduceEis R (letter e) = letter e := by
  unfold letter
  split_ifs <;> ext <;> simp [reduceEis]

private theorem reduce_star {R : Type*} [CommRing R] (x : Eis ℤ) :
    reduceEis R (star x) = star (reduceEis R x) := by
  rcases x with ⟨a,b⟩
  ext <;> simp [reduceEis, QuadraticAlgebra.star_mk]

private theorem reduce_lag {G R : Type*} [Fintype G] [AddCommGroup G] [CommRing R]
    (w : G → ZMod 3) (s : G) : reduceEis R (lag w s) = lag (R := R) w s := by
  unfold lag
  simp only [map_sum, map_mul, reduce_star, reduce_letter]

private theorem letter_unit {R : Type*} [CommRing R] (e : ZMod 3) :
    letter (R := R) e * star (letter e) = 1 := by
  unfold letter
  split_ifs <;> ext <;> simp [QuadraticAlgebra.star_mk]

/-- Every ternary letter contributes a unit to the zero-lag sum. -/
theorem lag_zero {G R : Type*} [Fintype G] [AddCommGroup G] [CommRing R] (w : G → ZMod 3) :
    lag (R := R) w 0 = Fintype.card G := by
  simp [lag, letter_unit]

/-- Fourier evaluation in the Eisenstein algebra of the coefficient ring. -/
@[expose] def eval {G R : Type*} [Fintype G] [CommRing R] (w : G → ZMod 3) (χ : G → Eis R) :
    Eis R := ∑ j, letter (w j) * χ j

private theorem spectral_identity {G R : Type*} [Fintype G] [AddCommGroup G] [CommRing R]
    (w : G → ZMod 3) (χ : G → Eis R) (hc : ∀ j s, χ j * star (χ (j+s)) = star (χ s)) :
    eval w χ * star (eval w χ) = ∑ s, lag w s * star (χ s) := by
  classical
  unfold eval lag
  simp only [star_sum, star_mul, sum_mul, mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp (Equiv.addLeft j) (fun k => letter (w j) * χ j *
      (star (χ k) * star (letter (w k))))]
  apply sum_congr rfl
  intro s _
  change letter (w j) * χ j * (star (χ (j+s)) * star (letter (w (j+s)))) = _
  rw [show letter (w j) * χ j * (star (χ (j+s)) * star (letter (w (j+s)))) =
      (letter (w j) * star (letter (w (j+s)))) * (χ j * star (χ (j+s))) by ring, hc]

/-- Every true pair has pooled power 2(|G|+1) at a nonprincipal unitary character. -/
theorem pooled_norm {G R : Type*} [Fintype G] [AddCommGroup G] [CommRing R]
    {a b : G → ZMod 3} (h : IsPair a b) (χ : G → Eis R)
    (hc : ∀ j s, χ j * star (χ (j+s)) = star (χ s))
    (h0 : χ 0 = 1) (hsum : ∑ s, χ s = 0) :
    (eval a χ).norm + (eval b χ).norm = 2 * (Fintype.card G + 1 : R) := by
  classical
  have lags (s : G) : lag (R := R) a s + lag b s =
      -2 + (if s=0 then 2*((Fintype.card G : Eis R)+1) else 0) := by
    by_cases hs : s=0
    · subst s
      simp [lag_zero]; ring
    · have he := congrArg (reduceEis R) (h s hs)
      simp only [map_add, map_neg, map_ofNat, reduce_lag] at he
      simpa [hs] using he
  apply (QuadraticAlgebra.algebraMap_inj (a := (-1:R)) (b := -1)).mp
  simp only [map_add, map_mul, map_ofNat, map_natCast, map_one,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rw [spectral_identity a χ hc, spectral_identity b χ hc, ← sum_add_distrib]
  simp_rw [← add_mul, lags, add_mul]
  have hs : ∑ s, star (χ s) = 0 := by rw [← star_sum, hsum, star_zero]
  simp [sum_add_distrib, ← mul_sum, hs, ite_mul, h0]

private theorem zero_norm_mod_prime {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    {x y : ZMod p} (h : x*x - x*y + y*y = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst y
    simpa using h
  have hx : x ≠ 0 := by
    rintro rfl
    simp [hy] at h
  let t := -x / y
  have ht : t*t + t + 1 = 0 := by
    dsimp [t]
    field_simp
    linear_combination h
  have ht3 : t^3=1 := by linear_combination (t-1)*ht
  have htn : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx) hy
  have ht1 := ZMod.pow_card_sub_one_eq_one htn
  rw [show p-1 = 3*(p/3)+1 by omega, pow_succ, pow_mul, ht3, one_pow, one_mul] at ht1
  rw [ht1] at ht
  have h3 : (3 : ZMod p) = 0 := by linear_combination ht
  have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h3)
  have hpp := Fact.out (p := p.Prime)
  have : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left hpp.ne_one
  omega

/-- A norm divisible by an inert prime is zero modulo the square of that prime. -/
theorem inert_norm {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    (v : Eis (ZMod (p*p)))
    (hz : ZMod.castHom (dvd_mul_right p p) (ZMod p) v.norm = 0) : v.norm = 0 := by
  have pp : p.Prime := Fact.out
  have : NeZero (p*p) := ⟨Nat.mul_ne_zero pp.ne_zero pp.ne_zero⟩
  set x : ℤ := (v.re.val : ℤ)
  set y : ℤ := (v.im.val : ℤ)
  have hx : (x : ZMod (p*p)) = v.re := by simp [x]
  have hy : (y : ZMod (p*p)) = v.im := by simp [y]
  have hN : v.norm = ((x*x-x*y+y*y : ℤ) : ZMod (p*p)) := by
    push_cast
    rw [hx,hy,QuadraticAlgebra.norm_def]
    ring
  rw [hN, map_intCast] at hz
  push_cast at hz
  obtain ⟨hxp,hyp⟩ := zero_norm_mod_prime hp hz
  obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hxp
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hyp
  rw [hN]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  refine ⟨i*i-i*j+j*j, ?_⟩
  rw [hi,hj]; push_cast; ring

/-- A single frequency whose residual is divisible by p exactly once excludes every mate. -/
theorem no_mate {G : Type*} [Fintype G] [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 2) (a : G → ZMod 3) (χ : G → Eis (ZMod (p*p)))
    (hc : ∀ j s, χ j * star (χ (j+s)) = star (χ s))
    (h0 : χ 0 = 1) (hsum : ∑ s, χ s = 0)
    (hz : ZMod.castHom (dvd_mul_right p p) (ZMod p)
      (2*(Fintype.card G+1) - (eval a χ).norm) = 0)
    (hn : 2*(Fintype.card G+1) - (eval a χ).norm ≠ 0) :
    ¬ ∃ b, IsPair a b := by
  rintro ⟨b,h⟩
  have eqn := pooled_norm h χ hc h0 hsum
  have e : 2*(Fintype.card G+1) - (eval a χ).norm = (eval b χ).norm := by
    rw [← eqn, add_sub_cancel_left]
  rw [e] at hz hn
  exact hn (inert_norm hp _ hz)

/-- A root of unity gives the required character on the ordinary cyclic clock. -/
theorem cyclic_no_mate {n p : ℕ} [NeZero n] [Fact p.Prime] (hp : p % 3 = 2)
    (a : ZMod n → ZMod 3) (z : Eis (ZMod (p*p))) (hnth : z^n=1)
    (hu : z * star z = 1) (hs : ∑ j : ZMod n, z^j.val = 0)
    (hz : ZMod.castHom (dvd_mul_right p p) (ZMod p)
      (2*(n+1) - (eval a (fun j => z^j.val)).norm) = 0)
    (hn : 2*(n+1) - (eval a (fun j => z^j.val)).norm ≠ 0) :
    ¬ ∃ b, IsPair a b := by
  refine no_mate hp a (fun j => z^j.val) ?_ (by simp) hs ?_ ?_
  · intro j s
    have ha : z^(j+s).val = z^j.val*z^s.val := by
      rw [ZMod.val_add, ← pow_eq_pow_mod _ hnth, pow_add]
    rw [ha, star_mul, star_pow, star_pow]
    calc z^j.val * (star z^s.val * star z^j.val) =
          (z^j.val * star z^j.val) * star z^s.val := by ring
         _ = _ := by rw [← mul_pow, hu, one_pow, one_mul]
  · simpa only [ZMod.card] using hz
  · simpa only [ZMod.card] using hn

end TernaryMate
