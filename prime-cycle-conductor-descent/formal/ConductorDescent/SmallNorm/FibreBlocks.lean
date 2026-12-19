module

public import ConductorDescent.SmallNorm.Separation
public import ConductorDescent.SmallNorm.FibreDigits
public import ConductorDescent.SmallNorm.FibreClock

/-!
# Counts indexed by ordered pairs of cosets

A symbol is three times its coset number plus a residue modulo
three. For each ordered pair of cosets and each difference of
residues, store the nine lag counts in a block. No count can
exceed ten.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Finset

/-- The address of an ordered pair with a specified difference. -/
@[expose]
def address (a b c : ℕ) : ℕ := 3 * (4 * a + b) + c

/-- Block address of the two indicated symbols. -/
@[expose]
def edgeCode (x y : ℕ) : ℕ := address (x / 3) (y / 3) ((x + 12 - y) % 3)

/-- A word using at most four cosets. -/
@[expose]
def Small (w : ℕ) : Prop := ∀ i : Fin 10, Time.digit w i.val < 12

/-- A single lag, indexed by zero through eight. -/
@[expose]
def tally (d : Bool) (w e : ℕ) (r : Fin 9) : ℕ :=
  ∑ i : Fin 10,
    if e = edgeCode (Time.digit w i.val) (Time.digit w (move d i r.succ).val) then 1 else 0

theorem tally_le (d : Bool) (w e : ℕ) (r : Fin 9) : tally d w e r ≤ 10 := by
  rw [tally, ← card_filter]
  exact (card_filter_le _ _).trans (by simp)

/-- The lists of destinations for one right translation. -/
@[expose]
def destinations (d : Bool) (r : Fin 9) : ℕ :=
  number 16 (fun i : Fin 10 => (move d i r.succ).val)

/-- Contribution of an ordered pair of symbols, independent of its sites. -/
@[expose]
def pairBit (x y : ℕ) : ℕ :=
  dsimp% only [edgeCode, address, NatOps.add, NatOps.sub, NatOps.mul, NatOps.div,
      NatOps.mod, NatOps.shl]
    1 <<< (81 * edgeCode x y)

/-- A contribution to one of the forty-eight blocks. -/
@[expose]
def hit (w v i : ℕ) : ℕ :=
  dsimp% only [Time.digit, NatOps.mul, NatOps.mod, NatOps.shr]
    NatOps.atIndex (NatOps.atIndex pairBit (Time.digit w i)) (Time.digit w (Time.digit v i))

theorem hit_eq (w v i : ℕ) :
    hit w v i = 1 <<< (81 * edgeCode (Time.digit w i) (Time.digit w (Time.digit v i))) := by
  rw [hit, NatOps.atIndex_eq, NatOps.atIndex_eq]
  rfl

/-- One contribution from each site. -/
@[expose]
def line (w v : ℕ) : ℕ :=
  dsimp% only [NatOps.add]
    hit w v 0 + hit w v 1 + hit w v 2 + hit w v 3 + hit w v 4 +
    hit w v 5 + hit w v 6 + hit w v 7 + hit w v 8 + hit w v 9

/-- The count matrix of the word. -/
@[expose]
def record (d : Bool) (w : ℕ) : ℕ :=
  dsimp% only [NatOps.add, NatOps.shl]
    let s := fun r => line w (destinations d r)
    s 0 + (s 1 <<< 9) + (s 2 <<< 18) + (s 3 <<< 27) + (s 4 <<< 36) +
    (s 5 <<< 45) + (s 6 <<< 54) + (s 7 <<< 63) + (s 8 <<< 72)

/-- A single block of nine counts. -/
@[expose]
def block (p e : ℕ) : ℕ :=
  dsimp% only [NatOps.mul, NatOps.mod, NatOps.pow, NatOps.shr]
    (p >>> (81 * e)) % 2 ^ 81

private theorem one_hit (d : Bool) (w : ℕ) (i : Fin 10) (r : Fin 9) :
    hit w (destinations d r) i.val =
      (2 ^ 81) ^ edgeCode (Time.digit w i.val) (Time.digit w (move d i r.succ).val) := by
  have eq : Time.digit (destinations d r) i.val = (move d i r.succ).val := by
    rw [Time.digit, destinations, Nat.shiftRight_eq_div_pow, pow_mul]
    exact read_number (b := 16) (fun j => by omega) i
  rw [hit_eq]
  rw [eq, Nat.shiftLeft_eq, one_mul, pow_mul]

private theorem one_line (d : Bool) (w : ℕ) (r : Fin 9) :
    line w (destinations d r) = ∑ i : Fin 10,
      (2 ^ 81) ^ edgeCode (Time.digit w i.val) (Time.digit w (move d i r.succ).val) := by
  simp_rw [← one_hit]
  simp [Fin.sum_univ_succ, line, add_assoc]

theorem pack_nine (s : Fin 9 → ℕ) :
    s 0 + (s 1 <<< 9) + (s 2 <<< 18) + (s 3 <<< 27) + (s 4 <<< 36) +
      (s 5 <<< 45) + (s 6 <<< 54) + (s 7 <<< 63) + (s 8 <<< 72) = number 512 s := by
  simp [number, Fin.sum_univ_succ, Nat.shiftLeft_eq, add_assoc, mul_comm (s _)]

private theorem rows (d : Bool) (w : ℕ) :
    record d w = number 512 (fun r => line w (destinations d r)) :=
  pack_nine (fun r => line w (destinations d r))

theorem record_eq {w : ℕ} (d : Bool) (small : Small w) :
    record d w = number (2 ^ 81) (fun e : Fin 48 => number 512 (tally d w e.val)) := by
  rw [rows]
  simp only [number, one_line, tally, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 48)))]
  apply sum_congr rfl
  intro r _
  rw [sum_comm (s := (univ : Finset (Fin 48)))]
  apply sum_congr rfl
  intro i _
  let x := Time.digit w i.val
  let y := Time.digit w (move d i r.succ).val
  have bound : edgeCode x y < 48 := by
    have a : x < 12 := small i
    have b : y < 12 := small _
    unfold edgeCode address
    omega
  let j : Fin 48 := ⟨_, bound⟩
  have eq (e : Fin 48) : e.val = edgeCode x y ↔ j = e := by
    rw [eq_comm]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  change 512 ^ r.val * (2 ^ 81) ^ edgeCode x y =
    ∑ e : Fin 48, (2 ^ 81) ^ e.val * (512 ^ r.val * if e.val = edgeCode x y then 1 else 0)
  simp only [eq, mul_ite, mul_zero, mul_one, Fintype.sum_ite_eq]
  exact mul_comm _ _

theorem block_eq {w e : ℕ} (d : Bool) (small : Small w) (bound : e < 48) :
    block (record d w) e = number 512 (tally d w e) := by
  simp only [block, ← NatOps.shr, ← NatOps.mul]
  rw [Nat.shiftRight_eq_div_pow, pow_mul, record_eq d small]
  have low (j : Fin 48) : number 512 (tally d w j.val) < 2 ^ 81 :=
    number_lt (b := 512) (fun r => (tally_le d w j.val r).trans_lt (by decide))
  exact read_number low ⟨e, bound⟩

end ConductorDescent.SmallNorm.Time.Ten.Fibre
