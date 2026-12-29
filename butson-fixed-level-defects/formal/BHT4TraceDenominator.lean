module

public import BHT4QuarticRotation
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/- A four-term expansion and a rotation are supplied, not a
   guessed concrete implementation of a cyclotomic number field. -/
namespace BHP3CRT.Cubic

variable {K : Type*} [Field K] {z : K}

/-- Explicit sum of four images; no installed field-trace conventions needed. -/
@[expose] public def trace4 (σ : K ≃+* K) (x : K) : K :=
  x + σ x + σ (σ x) + σ (σ (σ x))

section Words

variable {R : Type*} [CommRing R] (i : R →+* K) (σ : K ≃+* K)

/-- Evaluate a linear combination of 1, z, …, z⁴ with coefficients mapped from R. -/
private def word (z : K) (a b c d e : R) :=
  i a + i b*z + i c*z^2 + i d*z^3 + i e*z^4

private theorem spin (h : phi z = 0) (a b c d e : R) :
    word i z a b c d e * z = word i z e a b c d := by
  calc
    _ = word i z e a b c d + i e * (z^5-1) := by unfold word; ring
    _ = _ := by rw [fifth_eq h, sub_self, mul_zero, add_zero]

private theorem trace_word (h : phi z = 0) (hz : σ z = z^2)
    (hi : ∀ r, σ (i r) = i r) (a b c d e : R) :
    trace4 σ (word i z a b c d e) = i (4*a-b-c-d-e) := by
  have h2 : σ (z^2) = z^4 := by rw [map_pow, hz]; ring
  have h3 : σ (z^3) = z := by
    calc
      _ = z^5*z := by rw [map_pow, hz]; ring
      _ = _ := by rw [fifth_eq h, one_mul]
  have h4 : σ (z^4) = z^3 := by
    calc
      _ = z^5*z^3 := by rw [map_pow, hz]; ring
      _ = _ := by rw [fifth_eq h, one_mul]
  have step (u v w r s : R) :
      σ (word i z u v w r s) = word i z u r v s w := by
    unfold word
    simp only [map_add, map_mul, hi, hz, h2, h3, h4]
    ring
  calc
    _ = i (4*a-b-c-d-e) + (i b+i c+i d+i e)*phi z := by
      unfold trace4
      simp only [step, map_sub, map_mul, map_ofNat]
      unfold word phi
      ring
    _ = _ := by rw [h, mul_zero, add_zero]

/-- Read four coefficients by subtracting the fifth (absent) slot.
    The subtrahend is x*z, i.e. exponent -4 in the order-five group. -/
public theorem trace_digits (h : phi z = 0) (hz : σ z = z^2)
    (hi : ∀ r, σ (i r) = i r) {x : K} {a b c d : R}
    (e : x = i a + i b*z + i c*z^2 + i d*z^3) :
    trace4 σ x - trace4 σ (x*z) = i (5*a) ∧
    trace4 σ (x*z*z*z*z) - trace4 σ (x*z) = i (5*b) ∧
    trace4 σ (x*z*z*z) - trace4 σ (x*z) = i (5*c) ∧
    trace4 σ (x*z*z) - trace4 σ (x*z) = i (5*d) := by
  have ex : x = word i z a b c d 0 := by
    unfold word
    rw [map_zero, zero_mul, add_zero]
    exact e
  rw [ex]
  simp only [spin i h, trace_word i σ h hz hi]
  simp only [map_sub, map_mul, map_ofNat, map_zero]
  exact ⟨by ring, by ring, by ring, by ring⟩

end Words

private theorem rotate_integral (σ : K ≃+* K) {x : K} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (σ x) := by
  have comm : (algebraMap ℤ K).comp (RingHom.id ℤ) =
      σ.toRingHom.comp (algebraMap ℤ K) := by
    apply RingHom.ext
    intro n
    change (n : K) = σ (n : K)
    exact (map_intCast σ n).symm
  exact IsIntegral.map_of_comp_eq (RingHom.id ℤ) σ.toRingHom comm hx

private theorem trace_integral (σ : K ≃+* K) {x : K} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (trace4 σ x) := by
  have h1 := rotate_integral σ hx
  have h2 := rotate_integral σ h1
  exact ((hx.add h1).add h2).add (rotate_integral σ h2)

variable [CharZero K]

private theorem integer_image (closed : IsIntegrallyClosed ℤ)
    [IsScalarTower ℤ ℚ K] {q : ℚ} (hq : IsIntegral ℤ (Rat.castHom K q)) :
    ∃ n : ℤ, Rat.castHom K q = (n : K) := by
  have iq : IsIntegral ℤ q :=
    (isIntegral_ratCast_iff (R := ℤ) (K := K) (q := q)).mp hq
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
  change (n : ℚ) = q at hn
  exact ⟨n, by rw [← hn, map_intCast]⟩

/-- An integral element needs at most a single factor 5 to make all four
    coefficients integral. The hypotheses do not assert that 5 is necessary. -/
public theorem five_integral (closed : IsIntegrallyClosed ℤ)
    [IsScalarTower ℤ ℚ K] (σ : K ≃+* K) (h : phi z = 0) (hz : σ z = z^2)
    (span : FourTerm (Rat.castHom K) z) {x : K} (hx : IsIntegral ℤ x) :
    ∃ a b c d : ℤ, 5*x = (a : K) + (b : K)*z + (c : K)*z^2 + (d : K)*z^3 := by
  have iz : IsIntegral ℤ z :=
    IsIntegral.of_pow (x := z) (n := 5) (by decide) (by rw [fifth_eq h]; exact isIntegral_one)
  obtain ⟨a,b,c,d,ex⟩ := span x
  have hi (q : ℚ) : σ (Rat.castHom K q) = Rat.castHom K q := map_ratCast σ q
  obtain ⟨e0,e1,e2,e3⟩ := trace_digits (Rat.castHom K) σ h hz hi ex
  have h1 := hx.mul iz
  have h2 := h1.mul iz
  have h3 := h2.mul iz
  have h4 := h3.mul iz
  have digit {v : K} (hv : IsIntegral ℤ v) {q : ℚ}
      (eq : trace4 σ v - trace4 σ (x*z) = Rat.castHom K q) :
      ∃ n : ℤ, Rat.castHom K q = (n : K) := by
    apply integer_image closed
    rw [← eq]
    exact (trace_integral σ hv).sub (trace_integral σ h1)
  obtain ⟨A,hA⟩ := digit hx e0
  obtain ⟨B,hB⟩ := digit h4 e1
  obtain ⟨C,hC⟩ := digit h3 e2
  obtain ⟨D,hD⟩ := digit h2 e3
  refine ⟨A, B, C, D, ?_⟩
  rw [ex, ← hA, ← hB, ← hC, ← hD]
  simp only [map_mul, map_ofNat]
  ring

end BHP3CRT.Cubic
