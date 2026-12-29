module

public import BHP3CenterConjugate
public import BHP3DiagonalPairs
public import Mathlib.Data.Matrix.Diagonal

public section

/- Equal repeated labels, rather than equal positions in the original
matrix, determine the free entries. Both off-diagonal orders are kept. -/
namespace BHP3Rect.Spectrum.Listed

/-- Diagonal matrix repeating each spectral value at every slot with its label. -/
@[expose] noncomputable def tableOf (v : Point → ℂ) : Matrix Pack Pack ℂ :=
  Matrix.diagonal (fun i => v (addressOf i))

theorem entry_iff {v : Point → ℂ} (hi : Function.Injective v) (T : Matrix Pack Pack ℂ) :
    T ∈ commuting (tableOf v) ↔ ∀ i j, addressOf j ≠ addressOf i → T i j = 0 := by
  change tableOf v * T = T * tableOf v ↔ _
  constructor
  · intro h i j hne
    have e := congrArg (fun B : Matrix Pack Pack ℂ => B i j) h
    change (tableOf v * T) i j = (T * tableOf v) i j at e
    rw [tableOf, Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    have q : T i j * (v (addressOf j) - v (addressOf i)) = 0 := by
      rw [mul_sub, ← e, mul_comm (T i j) (v (addressOf i)), sub_self]
    exact (mul_eq_zero.mp q).resolve_right (sub_ne_zero.mpr (fun h => hne (hi h)))
  · intro h
    apply Matrix.ext
    intro i j
    rw [tableOf, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases he : addressOf j = addressOf i
    · rw [he, mul_comm]
    · rw [h i j he, mul_zero, zero_mul]

/-- Place coefficients on equal-label pairs and set the remaining entries to zero. -/
noncomputable def insertEntries (f : EqualPairs → ℂ) : Matrix Pack Pack ℂ :=
  Matrix.of fun i j => if h : addressOf j = addressOf i then f ⟨(i,j),h⟩ else 0

/-- Read matrix entries within the diagonal blocks of equal spectral labels. -/
noncomputable def readEntries (T : Matrix Pack Pack ℂ) : EqualPairs → ℂ :=
  fun p => T p.val.1 p.val.2

/-- Coordinates for the diagonal commutant when distinct labels have distinct eigenvalues. -/
noncomputable def diagonalSpace {v : Point → ℂ} (hi : Function.Injective v) :
    commuting (tableOf v) ≃ₗ[ℂ] (EqualPairs → ℂ) where
  toFun T := readEntries T.1
  invFun f := ⟨insertEntries f, (entry_iff hi _).mpr (by
    intro i j h
    simp [insertEntries, h])⟩
  left_inv T := by
    apply Subtype.ext
    change insertEntries (readEntries T.1) = T.1
    apply Matrix.ext
    intro i j
    by_cases h : addressOf j = addressOf i
    · simp [insertEntries, h, readEntries]
    · rw [(entry_iff hi _).mp T.2 i j h]
      simp [insertEntries, h]
  right_inv f := by
    change readEntries (insertEntries f) = f
    funext p
    rcases p with ⟨⟨i,j⟩,h⟩
    change addressOf j = addressOf i at h
    simp [readEntries, insertEntries, h]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BHP3Rect.Spectrum.Listed
