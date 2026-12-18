module

public import ConductorDescent.SmallNorm.SeptViews
public import ConductorDescent.SmallNorm.SeptClock

/-!
# Reading two columns in a new clock

The two nine-bit fields for a lag are eighty-one bits apart.
The mask reads them at once. The digits are small enough that
the addition of two columns never carries to another field.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

variable {d : Bool} {v w : ℕ} {a b c e : Fin 9 → ℕ}

/-- Two columns of residues, each represented by nine digits. -/
structure Columns (v : ℕ) (a b : Fin 9 → ℕ) : Prop where
  eq : v = number 512 a + (number 512 b <<< 81)
  low : ∀ i, a i ≤ 4
  high : ∀ i, b i ≤ 4

private theorem mask (x : ℕ) :
    (x &&& (511 + (511 <<< 81))) = x % 512 + ((x / 2 ^ 81 % 512) <<< 81) := by
  let m : ℕ := 511 + (511 <<< 81)
  change (x &&& m) = _
  rw [← Nat.mod_add_div (x &&& m) (2 ^ 81), Nat.and_mod_two_pow,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    show m % 2 ^ 81 = 2 ^ 9 - 1 by decide, show m >>> 81 = 2 ^ 9 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 9 ∣ 2 ^ 81), Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, mul_comm (2 ^ 81)]
  rfl

private theorem read_low (h : Columns v a b) (i : Fin 9) :
    v / 512 ^ i.val % 512 = a i := by
  have low : ∀ i, a i < 512 := fun i => (h.low i).trans_lt (by decide)
  have div : 512 ^ i.val * 512 ∣ 2 ^ 81 := by
    rw [← pow_succ]
    exact pow_dvd_pow (512 : ℕ) (show i.val + 1 ≤ 9 from i.isLt)
  rw [h.eq, Nat.shiftLeft_eq, ← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd _ div,
    Nat.add_mul_mod_self_right, Nat.mod_mod_of_dvd _ div, Nat.mod_mul_right_div_self,
    read_number low i]

private theorem read_high (h : Columns v a b) (i : Fin 9) :
    v / 512 ^ i.val / 2 ^ 81 % 512 = b i := by
  have low : number 512 a < 2 ^ 81 :=
    number_lt (b := 512) fun i => (h.low i).trans_lt (by decide)
  rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul, h.eq, Nat.shiftLeft_eq,
    Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt low, zero_add,
    read_number (fun i => (h.high i).trans_lt (by decide)) i]

theorem Columns.read (h : Columns v a b) (i : Fin 9) :
    duo v i.val = a i + (b i <<< 81) := by
  rw [duo, mask, Nat.shiftRight_eq_div_pow, pow_mul, show (2 : ℕ) ^ 9 = 512 by decide,
    read_low h, read_high h]

private theorem view_number (d : Bool) (v g : ℕ) :
    view d g v = number 512 (fun i : Fin 9 => look d g v i.val) := by
  unfold view
  generalize look d g v = l
  simp [number, Fin.sum_univ_succ, Nat.shiftLeft_eq, add_assoc, mul_comm (l _)]

theorem Columns.view (h : Columns v a b) (g : Action d) :
    Columns (Seven.view d g v) (a ∘ lag g) (b ∘ lag g) := by
  refine ⟨?_, fun i => h.low _, fun i => h.high _⟩
  rw [view_number, Nat.shiftLeft_eq, mul_comm _ (2 ^ 81), number_mul, number_add]
  apply congrArg (number 512)
  funext i
  change duo v (lag g i).val = a (lag g i) + 2 ^ 81 * b (lag g i)
  rw [h.read, Nat.shiftLeft_eq, mul_comm _ (2 ^ 81)]

private theorem four (h : ∀ i, a i ≤ 4) (k : ∀ i, b i ≤ 4)
    (eq : number 512 (fun i => a i + b i) = top) (i : Fin 9) : a i + b i = 4 := by
  have bound (i : Fin 9) : a i + b i < 512 := by have := h i; have := k i; omega
  have digit := read_number (f := fun i => a i + b i) bound i
  rw [eq, top, units9_eq, number_mul, read_number (fun _ => by decide)] at digit
  exact digit.symm

theorem Columns.sum (p : Columns v a b) (q : Columns w c e) (eq : v + w = both)
    (i : Fin 9) : a i + c i = 4 ∧ b i + e i = 4 := by
  have small : number 512 (fun i => a i + c i) < 2 ^ 81 :=
    number_lt (b := 512) fun i => by have := p.low i; have := q.low i; omega
  have lt : top < 2 ^ 81 := by decide
  rw [p.eq, q.eq, add_add_add_comm, both] at eq
  simp only [Nat.shiftLeft_eq, ← add_mul, number_add] at eq
  exact ⟨four p.low q.low (by omega) i, four p.high q.high (by omega) i⟩

theorem Columns.scores (p : Columns v a b) (q : Columns w c e) (g h : Action d)
    (eq : Seven.view d g v + Seven.view d h w = both) (i : Fin 9) :
    score v (lag g i).val = score w (lag h i).val := by
  obtain ⟨x, y⟩ := (p.view g).sum (q.view h) eq i
  simp only [Function.comp_apply] at x y
  rw [score, score, p.read, q.read, min_comm]
  simp only [Nat.shiftLeft_eq]
  clear eq p q
  exact congrArg₂ min (by omega) (by omega)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
