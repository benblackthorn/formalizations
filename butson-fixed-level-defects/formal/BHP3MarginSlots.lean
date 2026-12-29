module

public import BHP3MarginBasis
public import BHP3CenterConjugate

public section

/- These entries are ordered pairs of genuinely nongauge indices.
There is no quotient by transpose or by the mate involution. -/
namespace BHP3Rect.Spectrum.Listed

theorem off_card : Fintype.card OffSlot = 81 := by
  have h := Fintype.card_subtype_compl (fun i : Pack => addressOf i = gauge)
  rw [gauge_card, show Fintype.card Pack = 100 by decide] at h
  exact h

/-- Listed eigenvalues on the complement of the gauge positions. -/
@[expose] noncomputable def offTable (v : Point → ℂ) : Matrix OffSlot OffSlot ℂ :=
  restrictedD (fun j => v (addressOf j))

theorem outside_iff {v : Point → ℂ} (hi : Function.Injective v)
    (T : Matrix OffSlot OffSlot ℂ) :
    T ∈ commuting (offTable v) ↔
      ∀ i j : OffSlot, addressOf j.val ≠ addressOf i.val → T i j = 0 := by
  change offTable v * T = T * offTable v ↔ _
  constructor
  · intro h i j hne
    have e := congrArg (fun B : Matrix OffSlot OffSlot ℂ => B i j) h
    change (offTable v * T) i j = (T * offTable v) i j at e
    rw [offTable, restrictedD, Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    have q : T i j * (v (addressOf j.val) - v (addressOf i.val)) = 0 := by
      rw [mul_sub, ← e, mul_comm (T i j) (v (addressOf i.val)), sub_self]
    exact (mul_eq_zero.mp q).resolve_right (sub_ne_zero.mpr (fun h => hne (hi h)))
  · intro h
    apply Matrix.ext
    intro i j
    rw [offTable, restrictedD, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases he : addressOf j.val = addressOf i.val
    · rw [he, mul_comm]
    · rw [h i j he, mul_zero, zero_mul]

/-- Insert an entry at each equal-label pair outside the gauge and zero elsewhere. -/
noncomputable def putOutside (f : OutsidePairs → ℂ) : Matrix OffSlot OffSlot ℂ :=
  Matrix.of fun i j => if h : addressOf j.val = addressOf i.val then
    f ⟨(i.val,j.val),i.property,h⟩ else 0

/-- Restrict the centered matrix to ordered pairs of positions with equal labels. -/
noncomputable def getOutside (T : Matrix OffSlot OffSlot ℂ) : OutsidePairs → ℂ :=
  fun p => T ⟨p.val.1,p.property.1⟩
    ⟨p.val.2,fun h => p.property.1 (p.property.2.symm.trans h)⟩

/-- Parameterize the centered diagonal commutant by its equal-label entries. -/
noncomputable def outsideSpace {v : Point → ℂ} (hi : Function.Injective v) :
    commuting (offTable v) ≃ₗ[ℂ] (OutsidePairs → ℂ) where
  toFun T := getOutside T.val
  invFun f := ⟨putOutside f,(outside_iff hi _).mpr (by
    intro i j h
    simp [putOutside,h])⟩
  left_inv T := by
    apply Subtype.ext
    change putOutside (getOutside T.val) = T.val
    apply Matrix.ext
    intro i j
    by_cases h : addressOf j.val = addressOf i.val
    · simp [putOutside, h, getOutside]
    · rw [(outside_iff hi _).mp T.property i j h]
      simp [putOutside, h]
  right_inv f := by
    change getOutside (putOutside f) = f
    funext p
    rcases p with ⟨⟨i,j⟩,h⟩
    change addressOf i ≠ gauge ∧ addressOf j = addressOf i at h
    simp [getOutside, putOutside, h.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BHP3Rect.Spectrum.Listed
