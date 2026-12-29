module

public import BHT4CubicArithmetic

/- Caller supplies a field with its rational embedding,
   a four-term representative for EVERY element, and the stated rotation.
   No particular cyclotomic-field implementation or splitting field assumed. -/
namespace BHP3CRT.Cubic

variable {K : Type*} [Field K]

/-- Every element is a rational combination of the first four powers starting at one. -/
@[expose] public def FourTerm (i : ℚ →+* K) (z : K) : Prop :=
  ∀ y : K, ∃ a b c d : ℚ, y = i a + i b*z + i c*z^2 + i d*z^3

/-- The sum `1 + 2(z+z⁴)`, a square root of five when `z` is a primitive fifth root. -/
@[expose] public def tau (z : K) : K := 1 + 2*(z+z^4)

variable {z : K} (i : ℚ →+* K) (σ : K ≃+* K)

private theorem rotate_powers (h : phi z = 0) (hz : σ z = z^2) :
    σ (z^2) = z^4 ∧ σ (z^3) = z ∧ σ (z^4) = z^3 := by
  have h5 : z^5 = 1 := by
    calc
      _ = 1 + (z-1)*phi z := by unfold phi; ring
      _ = 1 := by rw [h, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_pow, hz]
    ring
  · calc
      _ = z^5*z := by rw [map_pow, hz]; ring
      _ = z := by rw [h5, one_mul]
  · calc
      _ = z^5*z^3 := by rw [map_pow, hz]; ring
      _ = z^3 := by rw [h5, one_mul]

public theorem fixed_rational (h : phi z = 0) (hz : σ z = z^2)
    (hi : ∀ q : ℚ, σ (i q) = i q) (span : FourTerm i z)
    {y : K} (hy : σ y = y) : ∃ q : ℚ, y = i q := by
  obtain ⟨a, b, c, d, rep⟩ := span y
  obtain ⟨h2, h3, h4⟩ := rotate_powers σ h hz
  let p (u v w r : ℚ) := i a + i u*z + i v*z^2 + i w*z^3 + i r*z^4
  have step {u v w r : ℚ} (e : y = p u v w r) : y = p w u r v := by
    calc
      y = σ y := hy.symm
      _ = σ (p u v w r) := congrArg σ e
      _ = p w u r v := by
        unfold p
        simp only [map_add, map_mul, hi, hz, h2, h3, h4]
        ring
  have e0 : y = p b c d 0 := by simpa [p] using rep
  have e1 := step e0
  have e2 := step e1
  have e3 := step e2
  have avg : 4*y = i (4*a-b-c-d) := by
    calc
      _ = p b c d 0 + p d b 0 c + p 0 d c b + p c 0 b d := by
        rw [← e0, ← e1, ← e2, ← e3]
        ring
      _ = i (4*a-b-c-d) + (i b+i c+i d)*phi z := by
        unfold p phi
        simp only [map_zero, map_sub, map_mul, map_ofNat]
        ring
      _ = _ := by rw [h, mul_zero, add_zero]
  have n4 : (4 : K) ≠ 0 := by
    intro e
    have ei : i 4 = i 0 := by simpa using e
    exact (by decide : (4 : ℚ) ≠ 0) (i.injective ei)
  refine ⟨(4*a-b-c-d)/4, ?_⟩
  apply mul_left_cancel₀ n4
  calc
    _ = i (4*a-b-c-d) := avg
    _ = i (4*((4*a-b-c-d)/4)) := congrArg i (by ring)
    _ = _ := by rw [map_mul, map_ofNat]

public theorem tau_square (h : phi z = 0) : tau z ^ 2 = 5 := by
  calc
    _ = 5 + 4*(1 + (z-1)*(2+z^3))*phi z := by
      unfold tau phi
      ring
    _ = _ := by rw [h, mul_zero, add_zero]

public theorem fixed_or_div_tau (h : phi z = 0) (hz : σ z = z^2)
    {x d : K} (hd : σ d = d) (hx : x^2 = d) :
    σ x = x ∨ σ (x / tau z) = x / tau z := by
  have ht : σ (tau z) = -tau z := by
    have h4 := (rotate_powers σ h hz).2.2
    calc
      _ = -tau z + 2*phi z := by
        unfold tau phi
        rw [map_add, map_one, map_mul, map_add, map_ofNat, hz, h4]
        ring
      _ = _ := by rw [h, mul_zero, add_zero]
  have prod : (σ x - x)*(σ x + x) = 0 := by
    calc
      _ = (σ x)^2 - x^2 := by ring
      _ = 0 := by rw [← map_pow, hx, hd, sub_self]
  rcases mul_eq_zero.mp prod with e | e
  · exact Or.inl (sub_eq_zero.mp e)
  · right
    have neg : σ x = -x := sub_eq_zero.mp (by rw [sub_neg_eq_add]; exact e)
    rw [map_div₀, neg, ht, neg_div_neg_eq]

public theorem norm_nonsquare (h : phi z = 0) (hz : σ z = z^2)
    (hi : ∀ q : ℚ, σ (i q) = i q) (span : FourTerm i z)
    (x : K) : x^2 ≠ 104945 := by
  intro hx
  have hd : σ 104945 = 104945 := map_ofNat σ 104945
  rcases fixed_or_div_tau σ h hz hd hx with e | e
  · obtain ⟨q, hq⟩ := fixed_rational i σ h hz hi span e
    apply (rational_obstruction q).1
    apply i.injective
    rw [map_pow, ← hq, hx, map_ofNat]
  · obtain ⟨q, hq⟩ := fixed_rational i σ h hz hi span e
    have n5 : (5 : K) ≠ 0 := by
      intro e5
      have ei : i 5 = i 0 := by simpa using e5
      exact (by decide : (5 : ℚ) ≠ 0) (i.injective ei)
    have ht : tau z ≠ 0 := by
      intro ez
      apply n5
      rw [← tau_square h, ez, pow_two, zero_mul]
    have back : 5*(x / tau z)^2 = x^2 := by
      calc
        _ = ((x / tau z)*tau z)^2 := by rw [← tau_square h]; ring
        _ = _ := by rw [div_mul_cancel₀ _ ht]
    apply (rational_obstruction q).2
    apply i.injective
    rw [map_mul, map_pow, ← hq]
    simpa using back.trans hx

end BHP3CRT.Cubic
