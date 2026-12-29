module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Finset.Card

public section

/-! One rational remainder basis for every positive modulus, including
composite q. A rational polynomial is tested at one primitive root, a
complex polynomial at the full set of distinct primitive powers. -/

noncomputable section
open Polynomial
namespace Butson.SheetMeasure.Cyclo

/-- Remainder of `X^e` modulo the cyclotomic polynomial of order `q`. -/
def piece (q e : ℕ) : ℚ[X] := X ^ e %ₘ cyclotomic q ℚ

theorem piece_degree (q e : ℕ) : (piece q e).degree < (Nat.totient q : WithBot ℕ) := by
  rw [← degree_cyclotomic q ℚ]
  exact degree_modByMonic_lt _ (cyclotomic.monic q ℚ)

variable {q : ℕ} [NeZero q] {ξ : ℂ}

theorem piece_eval (hz : IsPrimitiveRoot ξ q) (e : ℕ) :
    ((piece q e).map (algebraMap ℚ ℂ)).eval ξ = ξ ^ e := by
  have root : (cyclotomic q ℂ).eval ξ = 0 :=
    IsPrimitiveRoot.isRoot_cyclotomic (Nat.pos_of_ne_zero (NeZero.ne q)) hz
  rw [piece, modByMonic_eq_sub_mul_div, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_cyclotomic, eval_sub, eval_mul, root,
    zero_mul, sub_zero, eval_pow, eval_X]

theorem rat_zero (hz : IsPrimitiveRoot ξ q) {p : ℚ[X]}
    (d : p.degree < (Nat.totient q : WithBot ℕ))
    (e : (p.map (algebraMap ℚ ℂ)).eval ξ = 0) : p = 0 := by
  let : NeZero (q : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne q)⟩
  have ea : aeval ξ p = 0 := by rw [aeval_def, ← eval_map]; exact e
  have mp : cyclotomic q ℚ = minpoly ℚ ξ :=
    hz.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne q)))
  by_contra hp
  have low := minpoly.degree_le_of_ne_zero (A := ℚ) (x := ξ) hp ea
  rw [← mp, degree_cyclotomic] at low
  exact (not_le_of_gt d) low

/-- Root power selected by a unit modulo the order. -/
@[expose] def conjugate (ξ : ℂ) (u : (ZMod q)ˣ) : ℂ := ξ ^ (u : ZMod q).val

omit [NeZero q] in
theorem primitive (hz : IsPrimitiveRoot ξ q) (u : (ZMod q)ˣ) :
    IsPrimitiveRoot (conjugate ξ u) q :=
  hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)

theorem distinct (hz : IsPrimitiveRoot ξ q) :
    Function.Injective (conjugate (q := q) ξ) := by
  intro u v eq
  apply Units.ext
  apply ZMod.val_injective q
  exact hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) eq

theorem complex_zero (hz : IsPrimitiveRoot ξ q) {p : ℂ[X]}
    (d : p.degree < (Nat.totient q : WithBot ℕ))
    (e : ∀ u : (ZMod q)ˣ, p.eval (conjugate ξ u) = 0) : p = 0 := by
  classical
  by_contra hp
  let Z := Finset.univ.image (conjugate (q := q) ξ)
  have sub : Z.val ⊆ p.roots := by
    intro z hz'
    have mem : z ∈ Finset.univ.image (conjugate (q := q) ξ) := hz'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp mem
    exact (mem_roots hp).mpr (e u)
  have low : Z.card ≤ p.natDegree := card_le_degree_of_subset_roots sub
  have count : Z.card = Nat.totient q := by
    rw [show Z = Finset.univ.image (conjugate (q := q) ξ) from rfl,
      Finset.card_image_of_injective _ (distinct hz), Finset.card_univ,
      ZMod.card_units_eq_totient]
  rw [count] at low
  exact (not_le_of_gt ((natDegree_lt_iff_degree_lt hp).mpr d)) low

end Butson.SheetMeasure.Cyclo
end
