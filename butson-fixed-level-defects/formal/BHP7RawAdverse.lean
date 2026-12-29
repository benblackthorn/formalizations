module

public import BHP7LiteralReadout

public section

/- Omit the first stripe cut, changing neither the matrix nor the fields.
   This control needs the positive readout; it is not another pivot proof. -/
noncomputable section

namespace Butson.EightGap.Spin.Digits.Six.NoCut
open BHP3Rect Butson.LinearDephase
open scoped ComplexConjugate

variable {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]

/-- Product using the order-six matrix evaluated directly from its exponent table. -/
@[expose] def product (K : Matrix J J ℝ) :=
  ordered K (Digits.input table literalRoot)

omit [Nonempty J] in
private theorem off_diagonal (K : Matrix J J ℝ) (hk : RealHadamard K)
    (x y : J × Fin 6) (hne : x ≠ y) :
    (∑ z, product K x z * conj (product K y z)) = 0 := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨k,b⟩
  let H := Digits.input table literalRoot
  have left : (∑ j, (K i j : ℂ) * conj (K k j : ℂ)) =
      if i = k then (Fintype.card J : ℂ) else 0 := by
    have e := congrArg (fun t : ℝ => Complex.ofRealHom t) (hk.rows i k)
    rw [map_sum] at e
    by_cases h : i = k <;> simpa [h] using e
  have right : (∑ c, H a c * conj (H b c)) =
      if a = b then (Fintype.card (Fin 6) : ℂ) else 0 :=
    (physical literalRoot_primitive).rows a b
  rw [Fintype.sum_prod_type]
  trans (∑ j, (K i j : ℂ) * conj (K k j : ℂ)) * (∑ c, H a c * conj (H b c))
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    change ((K i j : ℂ) * H a c) * conj ((K k j : ℂ) * H b c) = _
    rw [map_mul]
    ring
  rw [left,right]
  by_cases h : i = k
  · have h' : a ≠ b := fun e => hne (Prod.ext h e)
    rw [ite_eq_right h',mul_zero]
  · rw [ite_eq_right h,zero_mul]

omit [Nonempty J] in
private theorem stripes (K : Matrix J J ℝ) (hk : RealHadamard K)
    {F : Type} [Field F] (σ : F →+* ℂ) :
    gauge (J × Fin 6) F ≤ Numbered.rows σ (product K) := by
  rintro X ⟨r,c,rfl⟩ i k h
  change (∑ j, product K i j * conj (product K k j) *
    (σ (r i + c j) - σ (r k + c j))) = 0
  have sub (j : J × Fin 6) : σ (r i + c j) - σ (r k + c j) = σ (r i) - σ (r k) := by
    rw [map_add,map_add]
    ring
  simp only [sub]
  rw [← Finset.sum_mul,off_diagonal K hk i k h,zero_mul]

/-- Ordered pair of full real and rational dimensions before removing the gauge. -/
@[expose] def raw (K : Matrix J J ℝ) : ℕ × ℕ :=
  (Module.finrank ℝ (Numbered.rows Complex.ofRealHom (product K)),
   Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) (product K)))

private theorem counts (m e j E Q : ℕ) (hm : 0 < m)
    (he : e = 10*m^2-7*m+1) (hj : j = 7*m^2-7*m+1)
    (hr : E = 2*(6*m)-1 + e) (hq : Q = 2*(6*m)-1 + j) :
    E = 12*m-1 + e ∧ Q = 12*m-1 + j ∧
    E = 10*m^2+5*m ∧ Q = 7*m^2+5*m ∧ E-Q = e-j ∧
    E ≠ 10*m^2-7*m+1 ∧ Q ≠ 7*m^2-7*m+1 := by
  have sq : m ≤ m^2 := by
    simpa only [pow_two,mul_one] using Nat.mul_le_mul_left m (show 1 ≤ m from hm)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem raw_vs_marked (K : Matrix J J ℝ) (hk : RealHadamard K) (a : J × Fin 6) :
    let m := Fintype.card J
    let d := Numbered.defects (product K) a
    let v := raw K
    v.1 = 12*m-1 + d.1 ∧ v.2 = 12*m-1 + d.2 ∧
    v.1 = 10*m^2+5*m ∧ v.2 = 7*m^2+5*m ∧ v.1-v.2 = d.1-d.2 ∧
    v.1 ≠ 10*m^2-7*m+1 ∧ v.2 ≠ 7*m^2-7*m+1 := by
  have h := literal_readout.1 K hk
  have n : Fintype.card (J × Fin 6) = 6 * Fintype.card J := h.2.1
  have d := h.2.2 a
  have er := (tangent_finrank a _ (stripes K hk Complex.ofRealHom)).1
  have eq := (tangent_finrank a _ (stripes K hk (Rat.castHom ℂ))).1
  rw [n] at er eq
  exact counts (Fintype.card J) (Numbered.defects (product K) a).1
    (Numbered.defects (product K) a).2 (raw K).1 (raw K).2
    Fintype.card_pos d.1 d.2.1 er eq

end Butson.EightGap.Spin.Digits.Six.NoCut
