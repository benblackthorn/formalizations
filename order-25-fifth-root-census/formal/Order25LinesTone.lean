module

public import Order25LinesStatement
public import Order25FifthCharacter
import Order25LinesMoves

/-! Identify the basic character’s values with the fifth roots of unity and prove that each
nontrivial additive character sums to zero. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The primary primitive fifth root of unity exp(2πi/5). -/
@[expose]
noncomputable def fifth : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ))

/-- The value of the primary additive character on a field exponent. -/
noncomputable abbrev tone (x : F) : ℂ :=
  LegendrePairs.Order25.FifthCensus.GapData.phase x

theorem primitive : IsPrimitiveRoot fifth 5 :=
  Complex.isPrimitiveRoot_exp 5 (by decide)

theorem tone_zero : tone 0 = 1 := by
  change fifth ^ (0 : F).val = 1
  rw [show (0 : F).val = 0 by decide,pow_zero]

theorem tone_add (x y : F) : tone (x+y) = tone x * tone y := by
  have step : ∀ a b : F, (a+b).val = a.val+b.val ∨
      (a+b).val+5 = a.val+b.val := by decide
  change fifth ^ (x + y).val = fifth ^ x.val * fifth ^ y.val
  rw [← pow_add]
  rcases step x y with h|h
  · rw [h]
  · rw [← h,pow_add,primitive.pow_eq_one,mul_one]

theorem tone_inv (t : F) : tone t * tone (-t) = 1 := by
  rw [← tone_add,add_neg_cancel,tone_zero]

theorem tone_ne_zero (t : F) : tone t ≠ 0 := by
  intro h
  have hn := tone_inv t
  rw [h,zero_mul] at hn
  exact zero_ne_one hn

theorem tone_one {t : F} (h : tone t = 1) : t = 0 := by
  have ht : 5 ∣ t.val := primitive.dvd_of_pow_eq_one t.val h
  exact (by decide : ∀ t : F, 5 ∣ t.val → t = 0) t ht

theorem tone_inj : Function.Injective tone := by
  intro x y h
  apply sub_eq_zero.mp
  apply tone_one
  rw [sub_eq_add_neg,tone_add,h,tone_inv]

theorem tone_pow (n : ℕ) (t : F) : tone t ^ n = tone ((n : F)*t) := by
  induction n with
  | zero => simp [tone_zero]
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,tone_add]

theorem tone_fifth (t : F) : tone t ^ 5 = 1 := by
  rw [tone_pow,show ((5 : ℕ) : F) = 0 by decide,zero_mul,tone_zero]

theorem orth (d : F) (hd : d ≠ 0) : (∑ t : F, tone (d*t)) = 0 := by
  have shift : (∑ t : F, tone (d*(1*t+1))) = ∑ t : F, tone (d*t) :=
    Equiv.sum_comp (aff 1 1 one_ne_zero) (fun t => tone (d*t))
  have ht : (∑ t : F, tone (d*t)) * (tone d - 1) = 0 := by
    rw [mul_sub,mul_one,Finset.sum_mul]
    have h (t : F) : tone (d*t)*tone d = tone (d*(1*t+1)) := by
      rw [one_mul,mul_add,mul_one,tone_add]
    simp only [h,shift,sub_self]
  exact (mul_eq_zero.mp ht).resolve_right (fun h => hd (tone_one (sub_eq_zero.mp h)))

/-- Every fifth root occurs at a literal original residue. -/
theorem tone_onto (z : ℂ) (hz : z^5 = 1) : ∃ t, tone t = z := by
  by_contra hn
  let P := fun u : ℂ => 1+u+u^2+u^3+u^4
  have hp (t : F) : P (z*tone t) = 0 := by
    have hne : z*tone t - 1 ≠ 0 := by
      intro h
      apply hn
      refine ⟨-t,?_⟩
      apply mul_right_cancel₀ (tone_ne_zero t)
      rw [sub_eq_zero.mp h,mul_comm,tone_inv]
    have hd : (z*tone t - 1)*P (z*tone t) = 0 := by
      calc
        _ = (z*tone t)^5 - 1 := by unfold P; ring
        _ = 0 := by rw [mul_pow,hz,tone_fifth,one_mul,sub_self]
    exact (mul_eq_zero.mp hd).resolve_left hne
  have sums (n : ℕ) (h : (n : F) ≠ 0) : (∑ t : F, (z*tone t)^n) = 0 := by
    simp only [mul_pow,tone_pow,← Finset.mul_sum,orth _ h,mul_zero]
  have sum₁ : (∑ t : F, z*tone t) = 0 := by
    simpa only [pow_one] using sums 1 (by decide)
  have h5 : (5 : ℂ) = 0 := by
    calc
      _ = ∑ t : F, P (z*tone t) := by
        simp only [P,Finset.sum_add_distrib,sum₁,sums 2 (by decide),
          sums 3 (by decide),sums 4 (by decide),add_zero]
        simp [F,ZMod.card]
      _ = 0 := by simp [hp]
  exact (by norm_num : (5 : ℂ) ≠ 0) h5

end LegendrePairs.Order25.Lines
