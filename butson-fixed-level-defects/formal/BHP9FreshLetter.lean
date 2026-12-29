module

public import BHP9FreshProduct
public import BHP9FreshGram
public import BHT1LetterRanks

public section

/- The oriented D_u, not its transpose-conjugate. -/
namespace BHP9.Fresh.Scan
open Orbit
open Butson.TensorScale.Literal.Bridge (letters)
open scoped Matrix ComplexConjugate

/-- Crossed rectangle exponents on four representative rows of the phase matrix. -/
@[expose] def label : Fin 4 → Cell → ℕ :=
  fun a => match a.val with
  | 0 => tab6
      (s6 0 0 0 0 0 0)
      (s6 0 6 3 3 9 9)
      (s6 0 3 6 9 11 5)
      (s6 0 3 9 6 5 11)
      (s6 0 9 7 1 6 3)
      (s6 0 9 1 7 3 6)
  | 1 => tab6
      (s6 0 0 0 0 0 0)
      (s6 6 0 9 9 3 3)
      (s6 9 0 3 6 8 2)
      (s6 9 0 6 3 2 8)
      (s6 3 0 10 4 9 6)
      (s6 3 0 4 10 6 9)
  | 2 => tab6
      (s6 0 0 0 0 0 0)
      (s6 9 3 0 0 6 6)
      (s6 6 9 0 3 5 11)
      (s6 3 6 0 9 8 2)
      (s6 5 2 0 6 11 8)
      (s6 11 8 0 6 2 5)
  | _ => tab6
      (s6 0 9 6 3 1 7)
      (s6 0 3 9 6 10 4)
      (s6 0 0 0 0 0 0)
      (s6 0 0 3 9 6 6)
      (s6 0 6 1 4 7 10)
      (s6 0 6 7 10 4 1)

private theorem labels00 (j : Site) :
    label 0 (0,j) = (code (rep 0) (0,j)).val := by
  fin_cases j <;> decide

private theorem labels01 (j : Site) :
    label 0 (1,j) = (code (rep 0) (1,j)).val := by
  fin_cases j <;> decide

private theorem labels02 (j : Site) :
    label 0 (2,j) = (code (rep 0) (2,j)).val := by
  fin_cases j <;> decide

private theorem labels03 (j : Site) :
    label 0 (3,j) = (code (rep 0) (3,j)).val := by
  fin_cases j <;> decide

private theorem labels04 (j : Site) :
    label 0 (4,j) = (code (rep 0) (4,j)).val := by
  fin_cases j <;> decide

private theorem labels05 (j : Site) :
    label 0 (5,j) = (code (rep 0) (5,j)).val := by
  fin_cases j <;> decide

private theorem labels10 (j : Site) :
    label 1 (0,j) = (code (rep 1) (0,j)).val := by
  fin_cases j <;> decide

private theorem labels11 (j : Site) :
    label 1 (1,j) = (code (rep 1) (1,j)).val := by
  fin_cases j <;> decide

private theorem labels12 (j : Site) :
    label 1 (2,j) = (code (rep 1) (2,j)).val := by
  fin_cases j <;> decide

private theorem labels13 (j : Site) :
    label 1 (3,j) = (code (rep 1) (3,j)).val := by
  fin_cases j <;> decide

private theorem labels14 (j : Site) :
    label 1 (4,j) = (code (rep 1) (4,j)).val := by
  fin_cases j <;> decide

private theorem labels15 (j : Site) :
    label 1 (5,j) = (code (rep 1) (5,j)).val := by
  fin_cases j <;> decide

private theorem labels20 (j : Site) :
    label 2 (0,j) = (code (rep 2) (0,j)).val := by
  fin_cases j <;> decide

private theorem labels21 (j : Site) :
    label 2 (1,j) = (code (rep 2) (1,j)).val := by
  fin_cases j <;> decide

private theorem labels22 (j : Site) :
    label 2 (2,j) = (code (rep 2) (2,j)).val := by
  fin_cases j <;> decide

private theorem labels23 (j : Site) :
    label 2 (3,j) = (code (rep 2) (3,j)).val := by
  fin_cases j <;> decide

private theorem labels24 (j : Site) :
    label 2 (4,j) = (code (rep 2) (4,j)).val := by
  fin_cases j <;> decide

private theorem labels25 (j : Site) :
    label 2 (5,j) = (code (rep 2) (5,j)).val := by
  fin_cases j <;> decide

private theorem labels30 (j : Site) :
    label 3 (0,j) = (code (rep 3) (0,j)).val := by
  fin_cases j <;> decide

private theorem labels31 (j : Site) :
    label 3 (1,j) = (code (rep 3) (1,j)).val := by
  fin_cases j <;> decide

private theorem labels32 (j : Site) :
    label 3 (2,j) = (code (rep 3) (2,j)).val := by
  fin_cases j <;> decide

private theorem labels33 (j : Site) :
    label 3 (3,j) = (code (rep 3) (3,j)).val := by
  fin_cases j <;> decide

private theorem labels34 (j : Site) :
    label 3 (4,j) = (code (rep 3) (4,j)).val := by
  fin_cases j <;> decide

private theorem labels35 (j : Site) :
    label 3 (5,j) = (code (rep 3) (5,j)).val := by
  fin_cases j <;> decide

theorem labels : ∀ a q, label a q = (code (rep a) q).val := by
  rintro a ⟨i,j⟩
  fin_cases a <;> fin_cases i
  · exact labels00 j
  · exact labels01 j
  · exact labels02 j
  · exact labels03 j
  · exact labels04 j
  · exact labels05 j
  · exact labels10 j
  · exact labels11 j
  · exact labels12 j
  · exact labels13 j
  · exact labels14 j
  · exact labels15 j
  · exact labels20 j
  · exact labels21 j
  · exact labels22 j
  · exact labels23 j
  · exact labels24 j
  · exact labels25 j
  · exact labels30 j
  · exact labels31 j
  · exact labels32 j
  · exact labels33 j
  · exact labels34 j
  · exact labels35 j

/-- Exact unnormalized twist matrix reconstructed from the four representatives. -/
@[expose] def gen (u : ℕ) : Raw :=
  fun p q => Co.atom (u * label (which p) (turn (route p) q))

theorem gen_eq (u : ℕ) (p q : Cell) :
    gen u p q = Co.atom (u * (code p q).val) := by
  unfold gen
  rw [labels, ← covers p, unchanged]

theorem stable_gen (k : K) (u : ℕ) : stable (view k (gen u)) := by
  intro t p q
  simp only [view, Matrix.of_apply, gen_eq, unchanged]

/-- Evaluate a residue as a power of the chosen twelfth root. -/
noncomputable def tone (a : ZMod 12) : ℂ := z ^ a.val

theorem tone_nat (n : ℕ) : tone (n : ZMod 12) = z^n := by
  unfold tone
  rw [ZMod.val_natCast, ← z_reduce]

theorem tone_add (a b : ZMod 12) : tone (a+b) = tone a * tone b := by
  have h : ((a.val + b.val : ℕ) : ZMod 12) = a+b := by
    simp only [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [← h, tone_nat, pow_add]; rfl

theorem tone_neg (a : ZMod 12) : tone (-a) = conj (tone a) := by
  have h : tone a * tone (-a) = 1 := by
    rw [← tone_add, add_neg_cancel]
    simpa using tone_nat 0
  have g : tone a * conj (tone a) = 1 := by
    unfold tone
    rw [map_pow, ← mul_pow, z_flat, one_pow]
  calc
    _ = (tone a * conj (tone a)) * tone (-a) := by rw [g, one_mul]
    _ = (tone a * tone (-a)) * conj (tone a) := by ring
    _ = _ := by rw [h, one_mul]

theorem tone_mul (a b : ZMod 12) : tone (a*b) = tone b ^ a.val := by
  have h : ((b.val * a.val : ℕ) : ZMod 12) = a*b := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm b a]
  rw [← h, tone_nat, pow_mul]; rfl

theorem tone_entry (i j : Site) : tone (entry i j) = H i j := tone_nat _

theorem code_letter (v : (ZMod 12)ˣ) (p q : Cell) :
    tone ((v:ZMod 12)*code p q) = ((6:ℂ) • letters 12 H v) p q := by
  have hc : (Fintype.card Site : ℂ) = 6 := by rw [six]; norm_num
  let n := (v:ZMod 12).val
  change _ = 6 * ((Fintype.card Site : ℂ)⁻¹ *
    (H p.1 q.2 ^ n * conj (H q.1 q.2 ^ n) * H q.1 p.2 ^ n * conj (H p.1 p.2 ^ n)))
  rw [hc, ← mul_assoc, mul_inv_cancel₀ (show (6:ℂ) ≠ 0 by norm_num), one_mul]
  simp only [tone_mul, Orbit.code, sub_eq_add_neg, tone_add, tone_neg, tone_entry,
    mul_pow, map_pow, n]

theorem gen_read (k : K) (u : ℕ) (p q : Cell) :
    view k (gen u) p q = tone (((power k * u : ℕ):ZMod 12) * code p q) := by
  have h : (((power k * u * (code p q).val : ℕ) : ZMod 12)) =
      ((power k*u : ℕ):ZMod 12) * code p q := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [← h, tone_nat]
  simp only [view, Matrix.of_apply, gen_eq, read_atom, root, Nat.mul_assoc, pow_mul]

/-- The unit-twisted Berezin matrix with its denominator six removed. -/
@[expose] noncomputable def D (v : (ZMod 12)ˣ) : Mat := (6:ℂ) • letters 12 H v

theorem oriented (k : K) (u : ℕ) (v : (ZMod 12)ˣ)
    (hv : ((power k * u : ℕ):ZMod 12) = (v:ZMod 12)) :
    view k (gen u) = D v := by
  apply Matrix.ext
  intro p q
  rw [gen_read, hv, code_letter]; rfl

theorem reflected (k : K) (u : ℕ) (v : (ZMod 12)ˣ)
    (hv : ((power k * u : ℕ):ZMod 12) = -(v:ZMod 12)) :
    view k (gen u) = (D v)ᴴ := by
  apply Matrix.ext
  intro p q
  rw [gen_read, hv, neg_mul, tone_neg, symmetric p q, code_letter,
    Matrix.conjTranspose_apply, Complex.star_def]; rfl

end BHP9.Fresh.Scan
