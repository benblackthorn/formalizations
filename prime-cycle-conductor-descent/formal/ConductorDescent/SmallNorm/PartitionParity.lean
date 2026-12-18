module

public import ConductorDescent.SmallNorm.TenNumbers

/-!
# Simultaneous parity checks

There is one twelve-bit field for each of the 126 partitions.
The mask of a site has a 1 at the start of each field in which
that site is on the first side. Multiplication by the column
fills precisely those fields, with no carries between fields.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Finset

/-- Site masks, with the first partition at the low end. -/
@[expose]
def mask : Fin 10 → ℕ :=
  ![0x1001001001001001001001001001001001001001001001001001001001 +
      0x1001001001001001001001001001001001001001001001001001001001 * 2 ^ 240 +
      0x1001001001001001001001001001001001001001001001001001001001 * 2 ^ 480 +
      0x1001001001001001001001001001001001001001001001001001001001 * 2 ^ 720 +
      0x1001001001001001001001001001001001001001001001001001001001 * 2 ^ 960 +
      0x1001001001001001001001001001001001001001001001001001001001 * 2 ^ 1200 +
      0x1001001001001001 * 2 ^ 1440,
    0x1001001001001001001001001001001001001001001001001001001001 +
      0x1001001001001001001001001001001001001001001001001001001001 * 2 ^ 240 +
      0x1001001001001001001001001001001001001001001001 * 2 ^ 480,
    0x1001001001001001001001001001001001001001001001001001001001 +
      0x1 * 2 ^ 240 +
      0x1001001001000000000000000000000000000000000000000000000000 * 2 ^ 480 +
      0x1001001001001001001001001001001001001001001001001001001001 * 2 ^ 720 +
      0x1001001001001001001001001001001 * 2 ^ 960,
    0x1001001001001001 +
      0x1001001001001001001001001001001001001001001000 * 2 ^ 240 +
      0x1001001001000000000000000000000000000000000000000000000000 * 2 ^ 480 +
      0x1001001001001001001001001001001 * 2 ^ 720 +
      0x1001001001001001001001001000000000000000000000000000000000 * 2 ^ 960 +
      0x1001001001001001001001001001001 * 2 ^ 1200,
    0x1001001001001000000000000000001 +
      0x1001001001000000000000000000000000000000001001001001001000 * 2 ^ 240 +
      0x1001001001000000000000000000000000000000001001001001001001 * 2 ^ 480 +
      0x1001001001001001001001001000000000000000000000000000000001 * 2 ^ 720 +
      0x1001001001001001001001001000000000000000000000000000000001 * 2 ^ 960 +
      0x1001001001001001001001001000000000000000000000000000000001 * 2 ^ 1200 +
      0x1 * 2 ^ 1440,
    0x1001001001000000000000001000000000000001000 +
      0x1001001001000000000000000000001001001001000000000000001000 * 2 ^ 240 +
      0x1000000000000001001001001001001000000000000000000 * 2 ^ 480 +
      0x1001001001000000000000000000001001001001000 * 2 ^ 720 +
      0x1001001001000000000000001001001001001001000 * 2 ^ 960 +
      0x1001001001001001000000000000001001001001001001000 * 2 ^ 1200 +
      0x1001001001000 * 2 ^ 1440,
    0x1001001000000000001000000000001000000000000001000000 +
      0x1000000000001001001000000000001000000000001000000 * 2 ^ 240 +
      0x1000000001001001000000000001001001000000000001001001 * 2 ^ 480 +
      0x1001001000000000001000000000001001001000000000001000 * 2 ^ 720 +
      0x1001001000000000001000001001001000000000001001001000 * 2 ^ 960 +
      0x1001001000000000001001001000001001001000000000001001001000 * 2 ^ 1200 +
      0x1000001001001000 * 2 ^ 1440,
    0x1001000000001000000001000000000001000000000000001000000000 +
      0x1000000001001000000001000000001000000000001000000000 * 2 ^ 240 +
      0x1000000001000001001000001001000000001000001001000000001 * 2 ^ 480 +
      0x1001000000001000000001000000001001000000001000000001000000 * 2 ^ 720 +
      0x1001000000001000000001000001000001001000001001000000001000 * 2 ^ 960 +
      0x1001000001001000000001001000001001000001001000000001000 * 2 ^ 1200 +
      0x1001000001001001 * 2 ^ 1440,
    0x1000001000000001000000000001000000000000001000000000000 +
      0x1000000001000001000001000000001000000000001000000000001 * 2 ^ 240 +
      0x1000000000001001000001001000001000001000001000001000001000 * 2 ^ 480 +
      0x1000001000000001000000001000001000001000000001000000000 * 2 ^ 720 +
      0x1000001000000001000000001001000001001000001000001000001 * 2 ^ 960 +
      0x1000001001000001000001000001001000001001000001000001000001 * 2 ^ 1200 +
      0x1001001000001001 * 2 ^ 1440,
    0x1000001000000001000000000001000000000000001000000000000000 +
      0x1000000000001001000001000000001000000000001000000000000001 * 2 ^ 240 +
      0x1001001000001001000001000000001001000001000000 * 2 ^ 480 +
      0x1000001000000001000000000001001000001000000001000000000001 * 2 ^ 720 +
      0x1000001000000001000000000001001001000001001000001000000001 * 2 ^ 960 +
      0x1001000001001000001000000001001001000001001000001000000001 * 2 ^ 1200 +
      0x1001001001000001 * 2 ^ 1440]

/-- Read a single field. -/
@[expose]
def field (r : Fin 126) (a : ℕ) : ℕ := (a >>> (12 * r.val)) % 4096

/-- The parity sums of the first side in every partition. -/
@[expose]
def packed (f : Bool) (W : Word) : ℕ :=
  univ.fold (fun a b : ℕ => a ^^^ b) 0 (fun i => mask i * column f (W i))

private theorem masks : ∀ (r : Fin 126) i,
    mask i % 2 ^ (12 * r.val) * 4095 < 2 ^ (12 * r.val) ∧
    field r (mask i) ≤ 1 := by
  decide +kernel

private theorem chosen : ∀ r,
    univ.filter (fun i => field r (mask i) = 1) =
      univ.map ⟨slot r true, slot_injective r true⟩ := by
  decide +kernel

private theorem field_xor (r : Fin 126) (a b : ℕ) :
    field r (a ^^^ b) = field r a ^^^ field r b := by
  unfold field
  rw [Nat.shiftRight_xor_distrib, show 4096 = 2 ^ 12 by decide, Nat.xor_mod_two_pow]

private theorem field_at (r : Fin 126) (i : Fin 10) (c : ℕ) (h : c < 4096) :
    field r (mask i * c) = if field r (mask i) = 1 then c else 0 := by
  let m := 2 ^ (12 * r.val)
  have low : mask i % m * c < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (show c ≤ 4095 by omega)) (masks r i).1
  have eq : (mask i * c) / m = mask i / m * c := by
    conv_lhs => lhs; lhs; rw [← Nat.div_add_mod (mask i) m]
    rw [add_mul, mul_assoc, Nat.mul_add_div (by unfold m; positivity),
      Nat.div_eq_of_lt low, add_zero]
  have z := (masks r i).2
  simp only [field, Nat.shiftRight_eq_div_pow] at z ⊢
  rw [eq, Nat.mul_mod, Nat.mod_eq_of_lt h]
  split
  · next hit => rw [hit, one_mul, Nat.mod_eq_of_lt h]
  · next miss =>
    have none : mask i / m % 4096 = 0 := Nat.eq_zero_of_le_zero (by unfold m; omega)
    rw [none, zero_mul, Nat.zero_mod]

private theorem mask_fold (s : Finset (Fin 10)) (r : Fin 126) (v : Fin 10 → ℕ) :
    s.fold (fun a b : ℕ => a ^^^ b) 0 (fun i => if field r (mask i) = 1 then v i else 0) =
      (s.filter (fun i => field r (mask i) = 1)).fold (fun a b : ℕ => a ^^^ b) 0 v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih =>
    rw [fold_cons, ih, filter_cons]
    split <;> simp_all

theorem field_eq (r : Fin 126) (f : Bool) (W : Word) :
    field r (packed f W) = checkSum f W r := by
  conv_lhs => unfold field; rw [← Nat.mod_mod (packed f W >>> (12 * r.val)) 4096]
  change field r (packed f W) % 4096 = _
  rw [packed, ← fold_hom (field_xor r)]
  have z : field r 0 = 0 := by simp [field]
  have small (f x) : column f x < 4096 := Nat.mod_lt _ (by decide)
  simp only [z, field_at _ _ _ (small _ _)]
  rw [mask_fold, chosen, fold_map]
  simp only [Fin.univ_succ, fold_cons, fold_map, Function.comp_apply,
    Function.Embedding.coeFn_mk, Finset.univ_eq_empty, fold_empty, Nat.xor_zero]
  unfold checkSum side
  simp only [Nat.xor_assoc]
  rfl

/-- Compression of each field by binary disjunction. Only the low
bit of each field will be used. -/
@[expose]
def spread (n : ℕ) : ℕ :=
  let t := n ||| (n >>> 1)
  let u := t ||| (t >>> 2)
  let v := u ||| (u >>> 4)
  v ||| (u >>> 8)

private theorem first : ∀ r : Fin 126, (mask 0).testBit (12 * r.val) = true := by
  decide +kernel

private theorem clear {r : Fin 126} {n : ℕ} (h : field r n = 0) :
    (spread n &&& mask 0) ≠ mask 0 := by
  have low (i : ℕ) (hi : i < 12) : n.testBit (12 * r.val + i) = false := by
    unfold field at h
    rw [show 4096 = 2 ^ 12 by decide] at h
    have z := congrArg (fun a => a.testBit i) h
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
      Nat.testBit_shiftRight, Nat.zero_testBit] using z
  have low' (i : ℕ) (hi : 12 * r.val ≤ i) (hi' : i < 12 * r.val + 12) :
      n.testBit i = false := by
    simpa only [Nat.add_sub_of_le hi] using low (i - 12 * r.val) (by omega)
  intro eq
  have b := congrArg (fun a => a.testBit (12 * r.val)) eq
  simp only [Nat.testBit_and, first, Bool.and_true, spread, Nat.testBit_or,
    Nat.testBit_shiftRight] at b
  simp (disch := omega) only [low'] at b
  contradiction

/-- The two free triangles can be filtered by the packed parity sums. -/
@[expose]
def Screened (f : Bool) (W : Word) : Prop :=
  let a := packed f W
  (spread a &&& mask 0) ≠ mask 0 →
    ∀ r, field r a = 0 → outside W r true ≠ 1 → outside W r false ≠ 1 → RightTest W r

theorem Screened.apply {f : Bool} {W : Word} {r : Fin 126} (h : Screened f W)
    (ok : Admitted f W r) : RightTest W r := by
  have z := (field_eq r f W).trans ok.1
  exact h (clear z) r z ok.2.1 ok.2.2

end ConductorDescent.SmallNorm.Time.Ten
