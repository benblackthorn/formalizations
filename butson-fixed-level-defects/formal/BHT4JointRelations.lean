module

public import BHT4CyclicMonomial
public import BHT4JointSplitting
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/- The two triples belong to the same splitting field.
   The conclusion concerns that field, not a chosen complex representation. -/
namespace BHP3CRT.Cubic

open BHP3CRT.Rotations

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    [Algebra K L] {t : K} {r s : Label → L}

private theorem no_integral_half {x : L} (h : 2*x = 1) (ix : IsIntegral ℤ x) : False := by
  let f := Rat.castHom L
  have he : (2 : L) * f (1/2) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg f (show (2 : ℚ) * (1/2) = 1 by rw [mul_one_div, div_self two_ne_zero])
  have ex : f (1/2) = x := mul_left_cancel₀ two_ne_zero (he.trans h.symm)
  have iq : IsIntegral ℤ (1/2 : ℚ) := by
    apply (isIntegral_algHom_iff f.toIntAlgHom f.injective).mp
    rw [RingHom.toIntAlgHom_apply, ex]
    exact ix
  let : IsIntegrallyClosed ℤ := Quintic.integers_closed
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
  change Int.castRingHom ℚ n = 1/2 at hn
  have e : Int.castRingHom ℚ (2*n) = Int.castRingHom ℚ 1 := by
    rw [map_mul, map_ofNat, hn, map_one]
    rw [mul_one_div, div_self two_ne_zero]
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have impossible : (2 : ℤ)*n = 1 := inj e
  omega

omit [CharZero K] [CharZero L] in
private theorem fifth_map (h : phi t = 0) : (algebraMap K L t)^5 = 1 := by
  have fifth : t^5 = 1 := by
    calc
      _ = 1 + (t-1)*phi t := by unfold phi; ring
      _ = 1 := by rw [h, mul_zero, add_zero]
  rw [← map_pow, fifth, map_one]

omit [CharZero K] [CharZero L] in
public theorem triple_product_ten (h : phi t = 0) (T : tripleAt t r) :
    (r .o * r .a * r .b)^10 = 1 := by
  unfold tripleAt at T
  have hp := T.prodEq
  rw [map_pow] at hp
  have e : r .o * r .a * r .b = -(algebraMap K L t)^3 := by rw [hp, neg_neg]
  calc
    _ = ((algebraMap K L t)^5)^6 := by rw [e]; ring
    _ = 1 := by rw [fifth_map h, one_pow]

/-- The trace is (t+t²)/2 and the inverse of t+t² is -(1+t²).
    Thus integrality of the trace would make 1/2 integral. -/
public theorem trace_not_integral (h : phi t = 0) (T : tripleAt t r) :
    ¬IsIntegral ℤ (r .o + r .a + r .b) := by
  unfold tripleAt at T
  let u := algebraMap K L t
  have tr : 2*(r .o + r .a + r .b) = u + u^2 := by
    calc
      _ = -(2*algebraMap K L (-(t+t^2)/2)) := by rw [T.sumEq]; ring
      _ = algebraMap K L (-(2*(-(t+t^2)/2))) := by rw [map_neg, map_mul, map_ofNat]
      _ = _ := by rw [show -(2*(-(t+t^2)/2)) = t+t^2 by ring, map_add, map_pow]
  have ih : IsIntegral ℤ u := IsIntegral.of_pow (n := 5) (by decide)
    (by change IsIntegral ℤ ((algebraMap K L t)^5); rw [fifth_map h]; exact isIntegral_one)
  have inv : IsIntegral ℤ (-(1 + u*u)) :=
    ((isIntegral_one : IsIntegral ℤ (1 : L)).add (ih.mul ih)).neg
  have ph : phi u = 0 := by
    simpa only [phi, map_add, map_pow, map_one, map_zero] using congrArg (algebraMap K L) h
  intro it
  refine no_integral_half ?_ (it.mul inv)
  calc
    _ = (u+u^2)*(-(1+u*u)) := by rw [← mul_assoc, tr]
    _ = 1 - phi u := by unfold phi; ring
    _ = 1 := by rw [ph, sub_zero]

public theorem first_not_torsion (h : phi t = 0) (T : tripleAt t r)
    (σ : L ≃+* L) (go : σ (r .o) = r .a) (ga : σ (r .a) = r .b)
    (n : ℕ) (hn : 0 < n) : r .o ^ n ≠ 1 := by
  intro ho
  have ha : r .a ^ n = 1 := by rw [← go, ← map_pow, ho, map_one]
  have hb : r .b ^ n = 1 := by rw [← ga, ← map_pow, ha, map_one]
  have integral {x : L} (e : x^n = 1) : IsIntegral ℤ x :=
    IsIntegral.of_pow hn (by rw [e]; exact isIntegral_one)
  exact trace_not_integral h T (((integral ho).add (integral ha)).add (integral hb))

/-- Laurent monomial on the three labeled roots with integer exponents. -/
@[expose] public def mono (r : Label → L) (a b c : ℤ) : L :=
  r .o ^ a * r .a ^ b * r .b ^ c

private theorem flat_first (h : phi t = 0) (T : tripleAt t r)
    (move : realizes K r s Move.turn Move.stay)
    (a b c d e f : ℤ) {n : ℕ} (hn : 0 < n)
    (hm : (mono r a b c * mono s d e f)^n = 1) : a = b ∧ b = c := by
  obtain ⟨g,gr,gs⟩ := move
  let σ := g.toRingEquiv
  have go : σ (r .o) = r .a := gr .o
  have ga : σ (r .a) = r .b := gr .a
  have gb : σ (r .b) = r .o := gr .b
  have keep : σ (mono s d e f) = mono s d e f := by
    have eq (i : Label) : σ (s i) = s i := gs i
    simp only [mono, map_mul, map_zpow₀, eq]
  exact BHP3CRT.Cyclic.flat σ go ga gb keep (triple_product_ten h T)
    (first_not_torsion h T σ go ga) a b c hn hm

omit [CharZero K] [CharZero L] in
private theorem flat_killed (h : phi t = 0) (T : tripleAt t r) (a : ℤ) :
    (mono r a a a)^10 = 1 := by
  unfold mono
  rw [← mul_zpow, ← mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm a,
    zpow_mul, zpow_natCast, triple_product_ten h T, one_zpow]

/-- The full signed exponent lattice modulo torsion on the two triples. -/
public theorem relation_iff (h : phi t = 0) (k : phi (t^2) = 0)
    (T : tripleAt t r) (U : tripleAt (t^2) s)
    (moves : realizes K r s Move.turn Move.stay ∧ realizes K r s Move.stay Move.turn)
    (a b c d e f : ℤ) :
    (∃ n : ℕ, 0 < n ∧ (mono r a b c * mono s d e f)^n = 1) ↔
      (a = b ∧ b = c) ∧ (d = e ∧ e = f) := by
  constructor
  · rintro ⟨n,hn,hm⟩
    have other : realizes K s r Move.turn Move.stay := by
      obtain ⟨g,gr,gs⟩ := moves.2
      exact ⟨g,gs,gr⟩
    exact ⟨flat_first h T moves.1 a b c d e f hn hm,
      flat_first k U other d e f a b c hn (by rw [mul_comm]; exact hm)⟩
  · rintro ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    exact ⟨10,by decide, by rw [mul_pow, flat_killed h T, flat_killed k U, one_mul]⟩

namespace Quintic

public theorem joint_relations :
    ∃ r s : Label → Joint, tripleAt z r ∧ tripleAt (z^2) s ∧
      ∀ a b c d e f : ℤ,
        (∃ n : ℕ, 0 < n ∧ (mono r a b c * mono s d e f)^n = 1) ↔
          (a = b ∧ b = c) ∧ (d = e ∧ e = f) := by
  obtain ⟨r,s,T,U,moves⟩ := labelled_joint
  have k : phi (z^2) = 0 := by
    rw [← rotates]
    simpa only [phi, map_add, map_pow, map_one, map_zero] using congrArg rotation equation
  exact ⟨r,s,T,U,relation_iff equation k T U moves⟩

end Quintic
end BHP3CRT.Cubic
