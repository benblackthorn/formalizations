module

public import BHCatalogueDigits

/-! Exact expansions for packed entries and for the signed test rows.
For fixed coefficients each term is an integer linear map on pairs,
so it commutes with the expansion even before any size bound is used. -/

public section

namespace BHCatalogue.Packing

/-- The two signed input coefficients stored at a particular pivot index. -/
@[expose] def digit (b : Blocks) (i j : I) (u : J) : Code :=
  (part ((b i j).1 / 131072 ^ u.val), part ((b i j).2 / 131072 ^ u.val))

/-- One split row evaluated on a single unpacked vector. -/
@[expose] def digitRow (real : Bool) (e : Board) (b : Blocks) (i k : I) (t : Fin 4)
    (u : J) : Code :=
  ∑ j, term real (coeff real t (e i j - e k j)) (digit b i j u - digit b k j u)

private theorem pack_eq (n x : ℕ) :
    pack n x = ∑ v : Fin n, modulus v.val * part (x / 131072 ^ v.val) := by
  induction n generalizing x with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, ih, Finset.mul_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, modulus, pow_zero, Nat.div_one, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ', pow_succ', mul_assoc]

/-- The input block at an entry is a sum over all 49 signed digit pairs. -/
theorem encode_digit (b : Blocks) (i j : I) : encode (digit b i j) = read b i j := by
  apply Prod.ext <;>
    simp only [encode, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, digit, read, pack_eq]

/-- A zero input remains zero at every digit. -/
theorem digit_zero {b : Blocks} {i j : I} (h : b i j = (0,0)) (u : J) :
    digit b i j u = 0 := by
  simp only [digit, h, Nat.zero_div]
  decide

private def termLinear (real : Bool) (c : Code) : Code →ₗ[ℤ] Code where
  toFun := term real c
  map_add' x y := by
    apply Prod.ext <;> simp only [term, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a x := by
    apply Prod.ext <;>
      simp only [term, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

/-- The integer test in the certificate evaluates all 49 individual tests at once. -/
theorem encode_row (real : Bool) (e : Board) (b : Blocks) (i k : I) (t : Fin 4) :
    encode (digitRow real e b i k t) = testRow real e b i k t := by
  simp only [encode, digitRow, testRow, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let L := termLinear real (coeff real t (e i j - e k j))
  change (∑ u, modulus u.val • L (digit b i j u - digit b k j u)) =
    L (read b i j - read b k j)
  rw [← encode_digit, ← encode_digit]
  simp only [encode, ← Finset.sum_sub_distrib, ← smul_sub, map_sum, map_smul]

end BHCatalogue.Packing
