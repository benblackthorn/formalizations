module

public import BHC5RemainderStack
public import BHP3OrderedCells
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHC5RowIncidence
import Mathlib.Data.Nat.Totient

public section

/-! One physical H, all unit exponents on the entire ordered input,
and one common complex unknown. The base field argument uses only
the signed scalar rows of H, with Gal acting on coefficients. -/

noncomputable section
open BHP3Rect
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Cyclo

variable {I : Type} [Fintype I] {q : ℕ} [NeZero q] {ξ : ℂ}

/-- Entrywise unit power corresponding to a Galois twist of the matrix. -/
@[expose] def twist (H : Matrix I I ℂ) (u : (ZMod q)ˣ) : Matrix I I ℂ :=
  Matrix.of fun i j => H i j ^ (u : ZMod q).val

/-- Complex solutions common to the phase equations of every Galois twist. -/
@[expose] def stack (q : ℕ) (H : Matrix I I ℂ) : Submodule ℂ (Matrix I I ℂ) where
  carrier := {Y | ∀ u : (ZMod q)ˣ, Y ∈ Numbered.rows (RingHom.id ℂ) (twist H u)}
  zero_mem' := fun u => (Numbered.rows (RingHom.id ℂ) (twist H u)).zero_mem
  add_mem' := by
    intro A B ha hb u
    exact (Numbered.rows (RingHom.id ℂ) (twist H u)).add_mem (ha u) (hb u)
  smul_mem' := by
    intro c A ha u
    exact (Numbered.rows (RingHom.id ℂ) (twist H u)).smul_mem c (ha u)

omit [Fintype I] in
theorem signed_digits (hz : IsPrimitiveRoot ξ q) (H : Matrix I I ℂ)
    (hh : ∀ i j, H i j ^ q = 1) :
    ∃ e : I → I → I → ℕ, ∀ i k j, ξ ^ (e i k j) = H i j * conj (H k j) := by
  have ex (i k j : I) : ∃ n < q, ξ ^ n = H i j * conj (H k j) := by
    apply hz.eq_pow_of_pow_eq_one
    rw [mul_pow, ← map_pow, hh, hh, map_one, one_mul]
  exact ⟨fun i k j => (ex i k j).choose, fun i k j => (ex i k j).choose_spec.2⟩

omit [Fintype I] [NeZero q] in
theorem twisted_digit (H : Matrix I I ℂ) (u : (ZMod q)ˣ) (i k j : I)
    {e : ℕ} (h : ξ ^ e = H i j * conj (H k j)) :
    conjugate ξ u ^ e = twist H u i j * conj (twist H u k j) := by
  change (ξ ^ (u : ZMod q).val) ^ e =
    H i j ^ (u : ZMod q).val * conj (H k j ^ (u : ZMod q).val)
  rw [← pow_mul, Nat.mul_comm _ e, pow_mul, h, mul_pow, map_pow]

theorem rational_dimension (hz : IsPrimitiveRoot ξ q) (H : Matrix I I ℂ)
    (hh : ∀ i j, H i j ^ q = 1) :
    Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) H) =
    Module.finrank ℂ (stack q H) := by
  classical
  obtain ⟨e, he⟩ := signed_digits hz H hh
  let w : Fin (Nat.totient q) → I → I → I → ℚ :=
    fun n i k j => (piece q (e i k j)).coeff n.val
  refine transfer intoC w _ _ ?_ ?_
  · intro X
    rw [all_rows]
    refine forall_congr' (fun i => forall_congr' (fun k => ?_))
    have eq := rational_slots hz (e i k) (fun j => X i j - X k j)
    simp only [he, map_sub] at eq
    exact eq
  · intro Y
    change (∀ u : (ZMod q)ˣ, Y ∈ Numbered.rows (RingHom.id ℂ) (twist H u)) ↔ _
    constructor
    · intro hy i k
      apply (complex_slots hz (e i k) (fun j => Y i j - Y k j)).mp
      intro u
      have eq := (all_rows (RingHom.id ℂ) (twist H u) Y).mp (hy u) i k
      exact (Finset.sum_congr rfl (fun j _ => congrArg (fun z => z * (Y i j - Y k j))
        (twisted_digit H u i k j (he i k j)))).trans eq
    · intro hy u
      apply (all_rows (RingHom.id ℂ) (twist H u) Y).mpr
      intro i k
      have eq := (complex_slots hz (e i k) (fun j => Y i j - Y k j)).mpr (hy i k) u
      exact (Finset.sum_congr rfl (fun j _ => congrArg (fun z => z * (Y i j - Y k j))
        (twisted_digit H u i k j (he i k j)).symm)).trans eq

end Butson.SheetMeasure.Cyclo
end
