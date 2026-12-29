module

public import BHP7SeedCore
public import BHC5Rectangle
public import BHC5RationalRows

public section

/-! The 36 columns are the original ordered (i,j), never orbit classes.
A label must attach to every actual +il,−kl,+kj,−ij rectangle. -/

noncomputable section
open Butson.SheetMeasure
open scoped ComplexConjugate
namespace Butson.EightGap.Spin

/-- Complex matrices of order six for the eighth-root calculation. -/
abbrev Seed := Matrix (Fin 6) (Fin 6) ℂ
/-- A row and a column indexing one of the 36 phases. -/
abbrev Cell := Fin 6 × Fin 6

/-- Four-entry product specifying an unnormalized Berezin coefficient. -/
@[expose] def corner (H : Seed) (p q : Cell) : ℂ :=
  H p.1 q.2 * conj (H q.1 q.2) * H q.1 p.2 * conj (H p.1 p.2)

theorem corner_scale (H : Seed) (p q : Cell) :
    corner H p q = (6 : ℂ) * rectangle H p q := by
  change corner H p q =
    (6 : ℂ) * ((Fintype.card (Fin 6) : ℂ)⁻¹ * corner H p q)
  norm_num [← mul_assoc]

theorem corner_diag {H : Seed} (g : Physical.Balanced H) (p : Cell) :
    corner H p p = 1 := by
  rw [corner, g.flat, one_mul, g.flat]

/-- Exponents of a common phase base for all four-entry products. -/
structure Labels (H : Seed) (z : ℂ) where
  /-- Natural exponent assigned to each ordered pair of cells. -/
  code : Cell → Cell → ℕ
  /-- The assigned powers agree with the actual four-entry products. -/
  exact_code : ∀ p q, z ^ code p q = corner H p q

variable {H : Seed} {z : ℂ}

theorem Labels.twist_code (e : Labels H z) (u : (ZMod 8)ˣ) (p q : Cell) :
    Cyclo.conjugate z u ^ e.code p q = corner (Cyclo.twist H u) p q := by
  change (z ^ (u : ZMod 8).val) ^ e.code p q = _
  rw [← pow_mul, Nat.mul_comm _ (e.code p q), pow_mul, e.exact_code]
  simp only [corner, Cyclo.twist, Matrix.of_apply, map_pow, mul_pow]

/-- Select eigenvalue one for angular modes and minus one for radial modes. -/
@[expose] def sign (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

/-- Diagonal correction for the signed eigenvalue equation after multiplying by six. -/
@[expose] def weight (K : Type) [Field K] (b : Bool) (p q : Cell) : K :=
  if q = p then 1 - 6 * sign K b else 1

theorem cast_weight {K : Type} [Field K] (σ : K →+* ℂ) (b : Bool) (p q : Cell) :
    σ (weight K b p q) = weight ℂ b p q := by
  by_cases h : q = p <;> cases b <;> simp [weight, sign, h, map_ofNat]

end Butson.EightGap.Spin
end
