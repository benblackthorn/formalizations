module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADSlope
import Mathlib.Data.SetLike.Fintype

/-! Selecting a dense coset and obtaining slope after translation (Sections 5 and 8). -/

public section
noncomputable section

namespace ApproximateDuality

open Classical
variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Index the entire coset by elements of its direction. -/
theorem sum_coset {E : Type} [AddCommMonoid E] (w : G → E) (H : AddSubgroup G) (x : G) :
    (∑ z, if z - x ∈ H then w z else 0) = ∑ u : H, w (x + u) := by
  let s := Finset.univ.filter (fun z : G => z ∈ H)
  calc
    _ = ∑ z : G, if z ∈ H then w (x + z) else 0 :=
      (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun z => by simp)).symm
    _ = ∑ z ∈ s, w (x + z) := (Finset.sum_filter _ _).symm
    _ = _ := Finset.sum_subtype s (p := fun z => z ∈ H) (by simp [s]) (fun z => w (x + z))

/-- The mass of a coset is the sum of the translated mass function on its subgroup. -/
theorem cosetMass_translate (p : Law G) (H : AddSubgroup G) (x : G) :
    cosetMass p H x = ∑ u : H, p.mass (x + u) := sum_coset p.mass H x

/-- Condition on a coset with positive mass, translating its base point to zero. -/
@[expose] def pieceLaw (p : Law G) (H : AddSubgroup G) (x : G) (hx : 0 < cosetMass p H x) :
    Law H where
  mass u := p.mass (x + u) / cosetMass p H x
  nonneg u := div_nonneg (p.nonneg _) hx.le
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← cosetMass_translate, mul_inv_cancel₀ hx.ne']

/-- Lifting a coset test multiplies the conditional mass by the mass of the piece. -/
theorem pieceLaw_coset (p : Law G) (H : AddSubgroup G) (x : G) (hx : 0 < cosetMass p H x)
    (K : AddSubgroup H) (v : H) :
    cosetMass (pieceLaw p H x hx) K v =
      cosetMass p (K.map H.subtype) (x + v) / cosetMass p H x := by
  rw [cosetMass_translate, cosetMass_translate, div_eq_mul_inv, Finset.sum_mul]
  refine Fintype.sum_equiv (K.equivMapOfInjective H.subtype H.subtype_injective) _ _ ?_
  intro z
  simp [pieceLaw, add_assoc, div_eq_mul_inv]

/-- Maximizing mass times index to the power `a`, compared against a coset `y + V` of full
mass, supplies a piece with slope `a` and mass at least `|G : V|^a |G : H|^(-a)`. With
`V = ⊤` this is `exists_slope_piece`. -/
theorem exists_slope_piece_coset (p : Law G) (a : ℝ) (V : AddSubgroup G) (y : G)
    (hV : cosetMass p V y = 1) :
    ∃ (H : AddSubgroup G) (x : G) (hx : 0 < cosetMass p H x),
      (V.index : ℝ) ^ a * (H.index : ℝ) ^ (-a) ≤ cosetMass p H x ∧
        hasSlope (pieceLaw p H x hx) a := by
  let score := fun z : AddSubgroup G × G => cosetMass p z.1 z.2 * (z.1.index : ℝ) ^ a
  obtain ⟨⟨H, x⟩, _, h⟩ := Finset.exists_max_image Finset.univ score
    ⟨(V, y), Finset.mem_univ _⟩
  have hi : 0 < (H.index : ℝ) := by exact_mod_cast AddSubgroup.index_pos
  have hv : 0 < (V.index : ℝ) := by exact_mod_cast AddSubgroup.index_pos
  have hpow := Real.rpow_pos_of_pos hi a
  have hm : (V.index : ℝ) ^ a * (H.index : ℝ) ^ (-a) ≤ cosetMass p H x := by
    rw [Real.rpow_neg hi.le, ← div_eq_mul_inv, div_le_iff₀ hpow]
    simpa [score, hV] using h (V, y) (Finset.mem_univ _)
  have hx := (mul_pos (Real.rpow_pos_of_pos hv a) (Real.rpow_pos_of_pos hi (-a))).trans_le hm
  refine ⟨H, x, hx, hm, fun K v => ?_⟩
  have hf : 0 < (K.index : ℝ) := by exact_mod_cast AddSubgroup.index_pos
  have hs := h (K.map H.subtype, x + v) (Finset.mem_univ _)
  dsimp [score] at hs
  rw [K.index_map_of_injective H.subtype_injective, H.subtype_range, Nat.cast_mul,
    Real.mul_rpow hf.le hi.le, ← mul_assoc] at hs
  rw [pieceLaw_coset, Real.rpow_neg hf.le, div_le_iff₀ hx, mul_comm,
    ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hf a)]
  exact le_of_mul_le_mul_right hs hpow

/-- Maximizing mass times index to the power α supplies a piece with slope α. -/
theorem exists_slope_piece (p : Law G) (a : ℝ) :
    ∃ (H : AddSubgroup G) (x : G) (hx : 0 < cosetMass p H x),
      (H.index : ℝ) ^ (-a) ≤ cosetMass p H x ∧ hasSlope (pieceLaw p H x hx) a := by
  simpa using exists_slope_piece_coset p a ⊤ 0 (by simp [cosetMass, p.total])

end ApproximateDuality
