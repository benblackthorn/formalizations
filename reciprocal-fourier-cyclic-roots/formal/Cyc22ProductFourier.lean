module

public import Cyc22ProductKernel

public section

/- Correlation is oriented k ↦ Σᵢ X(i+k) D(i). Only the constant 22
   is inverted, and its inverse is mapped from ℂ. -/
noncomputable section
namespace Cyc22.LengthInterface.Cycle
open scoped BigOperators Classical

variable {q : ℂ} {R : Type} [CommRing R] [Algebra ℂ R]

/-- Image of the reciprocal of twenty-two in the target algebra. -/
@[expose] def invOrder : R := algebraMap ℂ R ((22 : ℂ)⁻¹)
/-- Normalized reflected Fourier transform of the coordinate inverses. -/
@[expose] def backwards (q : ℂ) (D : G → R) (j : G) : R := invOrder * ft q D (-j)

theorem cancel_order (a : R) : invOrder * (22 * a) = a := by
  have he : (invOrder : R) * 22 = 1 := by
    have h := congrArg (algebraMap ℂ R) (inv_mul_cancel₀ (by norm_num : (22 : ℂ) ≠ 0))
    simpa only [invOrder, map_mul, map_one, map_ofNat] using h
  rw [← mul_assoc, he, one_mul]

theorem backwards_ft (hq : IsPrimitiveRoot q 22) (v : G → R) :
    backwards q (ft q v) = v := by
  funext i
  rw [backwards, twice hq, neg_neg, cancel_order]

theorem ft_backwards (hq : IsPrimitiveRoot q 22) (v : G → R) :
    ft q (backwards q v) = v := by
  funext i
  let e : G ≃ G := ⟨fun j => -j, fun j => -j, neg_neg, neg_neg⟩
  calc
    ft q (backwards q v) i =
        invOrder * (∑ j : G, ker q (-i) (-j) * ft q v (-j)) := by
      rw [Finset.mul_sum]
      change (∑ j : G, ker q i j * (invOrder * ft q v (-j))) = _
      apply Finset.sum_congr rfl
      intro j _
      rw [ker_neg hq]
      ring
    _ = invOrder * ft q (ft q v) (-i) :=
      congrArg (fun a : R => invOrder * a)
        (e.sum_comp (fun j => ker q (-i) j * ft q v j))
    _ = v i := by rw [twice hq, neg_neg, cancel_order]

theorem ft_injective (hq : IsPrimitiveRoot q 22) :
    Function.Injective (ft (R := R) q) :=
  (show Function.LeftInverse (backwards q) (ft (R := R) q) from
    backwards_ft hq).injective

/-- Cyclic correlation of a shifted position vector with the inverse vector. -/
@[expose] def corr (X D : G → R) (k : G) : R := ∑ i : G, X (i + k) * D i

theorem ft_corr (hq : IsPrimitiveRoot q 22) (X D : G → R) (j : G) :
    ft q (corr X D) j = ft q X j * ft q D (-j) := by
  change (∑ k : G, ker q j k * ∑ i : G, X (i + k) * D i) =
    ft q X j * ∑ i : G, ker q (-j) i * D i
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ k : G, (ker q j (i + k) * X (i + k)) * (ker q (-j) i * D i) := by
      apply Finset.sum_congr rfl
      intro k _
      have e := ker_merge (R := R) hq j (i + k) (-j) i j k (by ring)
      rw [← e]
      ring
    _ = ∑ m : G, (ker q j m * X m) * (ker q (-j) i * D i) :=
      sum_translate i (fun m => (ker q j m * X m) * (ker q (-j) i * D i))
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Function supported at zero with amplitude twenty-two. -/
@[expose] def impulse (k : G) : R := if k = 0 then 22 else 0

theorem ft_impulse (q : ℂ) (j : G) : ft q (impulse : G → R) j = 22 := by
  unfold ft
  rw [Finset.sum_eq_single_of_mem (0 : G) (Finset.mem_univ _)]
  · simp [impulse, ker, coeff]
  · intro i _ hi
    rw [impulse, ite_eq_right hi, mul_zero]

theorem corr_iff (hq : IsPrimitiveRoot q 22) (X D : G → R) :
    corr X D = impulse ↔ ∀ j, ft q X j * ft q D (-j) = 22 := by
  constructor
  · intro h j
    rw [← ft_corr hq, h, ft_impulse]
  · intro h
    apply ft_injective hq
    funext j
    rw [ft_corr hq, h, ft_impulse]

theorem pairing (q : ℂ) (X T : G → R) :
    (∑ i : G, X i * ft q T i) = ∑ j : G, ft q X j * T j := by
  unfold ft
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [ker_symm q i j]
  ring

end Cyc22.LengthInterface.Cycle
end
