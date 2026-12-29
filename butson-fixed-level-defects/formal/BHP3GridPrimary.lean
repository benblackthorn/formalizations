module

public import BHP3GridMap

public section

/- Every proposed singleton entry commutes with every letter.
Between like triples the cross-character equation is a square
commutation equation on one common three-dimensional model. -/
namespace BHP3Rect.Paired
open Spectrum.Listed

private theorem stripe_value (χ : Phase ℂ) (v : F) {i j : Solo}
    (h : stripe i = stripe j) : soloVal χ v i = soloVal χ v j := by
  rcases i with (a|⟨k,s⟩) <;> rcases j with (b|⟨l,t⟩) <;>
    simp_all [stripe,soloVal]

private theorem lane_value (χ : Phase ℂ) (b : ℂ) (v : F) {i j : Wave}
    (h : lane i = lane j) : tripleMat χ b v i = tripleMat χ b v j := by
  unfold lane at h
  obtain ⟨hk, ht⟩ := Prod.mk.inj h
  rw [tripleMat, tripleMat, hk, ht]

variable (χ : Phase ℂ) (b : ℂ) (v : F) (x : Budget)

theorem exact_blocks :
    coded χ x ∈ endSpace (letter χ b v) ↔ ∀ p : Thick,
      tripleMat χ b v p.val.1 * boxAt χ x p = boxAt χ x p * tripleMat χ b v p.val.1 := by
  rw [coded_val,cross_iff]
  constructor
  · intro h p
    have e := h.2 p.val.1 p.val.2
    rw [getT χ x p, ← lane_value χ b v p.property] at e
    exact e
  · intro h
    constructor
    · intro i j
      by_cases e : stripe i = stripe j
      · rw [stripe_value χ v e, mul_comm]
      · simp [fillS,e]
    · intro i j
      by_cases e : lane i = lane j
      · rw [fillT, dite_eq_left e, ← lane_value χ b v e]
        exact h ⟨(i,j),e⟩
      · simp [fillT,e]

theorem first_eq (p : Thick) :
    tripleMat χ b 1 p.val.1 * boxAt χ x p = boxAt χ x p * tripleMat χ b 1 p.val.1 := by
  change ((5*b) • seedMat χ p.val.1) * boxAt χ x p =
    boxAt χ x p * ((5*b) • seedMat χ p.val.1)
  rw [Matrix.smul_mul, Matrix.mul_smul, boxAt, Wheel.form_commutes]

/-- Realize the polynomial block parameters in the untwisted centered commutant. -/
@[expose] noncomputable def assemble (χ : Phase ℂ) (b : ℂ) :
    Budget →ₗ[ℂ] endSpace (letter χ b 1) where
  toFun y := ⟨coded χ y,(exact_blocks χ b 1 y).mpr (first_eq χ b y)⟩
  map_add' y z := Subtype.ext (map_add (coded χ) y z)
  map_smul' c y := Subtype.ext (map_smul (coded χ) c y)

end BHP3Rect.Paired
