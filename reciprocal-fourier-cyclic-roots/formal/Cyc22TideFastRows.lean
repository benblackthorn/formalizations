module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Cyc22FixturePrimes

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Fast

/-- Rows are packed least significant column first. The base is divisible by
the field characteristic and exceeds the growth bound after ten steps. -/
@[expose] def radix : ℕ := Nat.pow 90971 12

/-- Encode one elimination step by two scalar products, one addition and
discarding the lowest digit. Both multipliers are between zero and 90971. -/
@[expose] def reduceRow (x y : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul (Nat.mod x 90971) y)
    (Nat.mul (Nat.sub 90971 (Nat.mod y 90971)) x)) radix

/-- Move a row with a nonzero first entry to the front if one exists. -/
@[expose] def pivot : ℕ → List ℕ → List ℕ
  | 0, rs => rs
  | _+1, [] => []
  | n+1, x::xs => if Nat.beq (Nat.mod x 90971) 0 then pivot n (xs ++ [x]) else x::xs

/-- Report a missing pivot if elimination stops before completing the requested number of
steps. -/
@[expose] def maybeZero : ℕ → List ℕ → Bool
  | 0,_ => false
  | n+1,rs =>
    match pivot (n+1) rs with
    | [] => true
    | x::xs => (Nat.beq (Nat.mod x 90971) 0) || maybeZero n (xs.map (reduceRow x))

/-- Read the digit at the given position, starting with the least significant digit of r. -/
def entry (r : ℕ) : ℕ → ℕ
  | 0 => r % radix
  | j+1 => entry (r / radix) j

private def growth (k : ℕ) : ℕ := 90971 * 181942 ^ k

private theorem growth_le {k : ℕ} (h : k ≤ 10) : growth k ≤ radix :=
  le_trans (Nat.mul_le_mul_left 90971 (Nat.pow_le_pow_right (by decide) h))
    (by decide)

private theorem mix_le {k a b x y : ℕ} (ha : a ≤ 90971) (hb : b ≤ 90971)
    (hx : x < growth k) (hy : y < growth k) : a*x + b*y < growth (k+1) := by
  refine lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ ha)
    (Nat.mul_le_mul_right _ hb)) ?_
  have u := Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 90971)
  have v := Nat.mul_lt_mul_of_pos_left hy (by decide : 0 < 90971)
  have e : 90971 * growth k + 90971 * growth k = growth (k+1) := by
    unfold growth
    rw [pow_succ]
    ring
  exact lt_of_lt_of_eq (Nat.add_lt_add u v) e

private theorem mix_entry (a b : ℕ) {x y j : ℕ}
    (h : ∀ i, i ≤ j → a * entry x i + b * entry y i < radix) :
    entry (a*x + b*y) j = a * entry x j + b * entry y j := by
  induction j generalizing x y
  all_goals
    have head : a * (x % radix) + b * (y % radix) < radix := h 0 (Nat.zero_le _)
    have e : a*x + b*y = (a * (x % radix) + b * (y % radix)) +
        radix * (a * (x / radix) + b * (y / radix)) := by
      calc
        _ = a * (x % radix + radix * (x / radix)) +
            b * (y % radix + radix * (y / radix)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
        _ = _ := by ring
    rw [e]
  case zero =>
    rw [entry, entry, entry, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt head]
  case succ j ih =>
    rw [entry, entry, entry, Nat.add_mul_div_left _ _ (by decide : 0 < radix),
      Nat.div_eq_of_lt head, Nat.zero_add]
    exact ih fun i hi => h (i+1) (Nat.succ_le_succ hi)

private def bounded (k n r : ℕ) : Prop :=
  ∀ i, i < n → entry r i < growth k

private theorem reduce_entry {k n x y : ℕ} (hk : k+1 ≤ 10)
    (hx : bounded k (n+1) x) (hy : bounded k (n+1) y) {j : ℕ} (hj : j < n) :
    entry (reduceRow x y) j =
      (x % 90971) * entry y (j+1) + (90971 - y % 90971) * entry x (j+1) := by
  apply mix_entry (x % 90971) (90971 - y % 90971) (x := y) (y := x) (j := j+1)
  intro i hi
  have h := lt_of_le_of_lt hi (Nat.succ_lt_succ hj)
  exact lt_of_lt_of_le (mix_le (Nat.mod_lt _ (by decide)).le (Nat.sub_le _ _) (hy i h) (hx i h))
    (growth_le hk)

private theorem bounded_reduce {k n x y : ℕ} (hk : k+1 ≤ 10)
    (hx : bounded k (n+1) x) (hy : bounded k (n+1) y) :
    bounded (k+1) n (reduceRow x y) := by
  intro j hj
  rw [reduce_entry hk hx hy hj]
  exact mix_le (Nat.mod_lt _ (by decide)).le (Nat.sub_le _ _)
    (hy _ (Nat.succ_lt_succ hj)) (hx _ (Nat.succ_lt_succ hj))

private theorem cast_head (x : ℕ) :
    (entry x 0 : ZMod 90971) = (x % 90971 : ℕ) := by
  have hp : 90971 ∣ radix := by decide
  rw [entry, ← ZMod.natCast_mod (x % radix),Nat.mod_mod_of_dvd _ hp]

private theorem cast_reduce {k n x y : ℕ} (hk : k+1 ≤ 10)
    (hx : bounded k (n+1) x) (hy : bounded k (n+1) y) {j : ℕ} (hj : j < n) :
    (entry (reduceRow x y) j : ZMod 90971) =
      (entry x 0 : ZMod 90971) * entry y (j+1) - entry y 0 * entry x (j+1) := by
  rw [reduce_entry hk hx hy hj, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (Nat.mod_lt y (by decide : 0 < 90971)).le,
    ZMod.natCast_self, zero_sub, neg_mul, ← sub_eq_add_neg, cast_head, cast_head]

private theorem from_pivot {n x : ℕ} {rs : List ℕ} (h : x ∈ pivot n rs) : x ∈ rs := by
  induction n generalizing rs with
  | zero => exact h
  | succ n ih =>
    cases rs with
    | nil => exact h
    | cons a as =>
      rw [pivot] at h
      split at h
      · have v := ih h
        simpa [or_comm] using v
      · exact h

private def orthogonal {n : ℕ} (w : Fin n → ZMod 90971) (r : ℕ) : Prop :=
  (∑ i, (entry r i.val : ZMod 90971) * w i) = 0

private theorem nonzero_tail {n x : ℕ} {w : Fin (n+1) → ZMod 90971}
    (hw : w ≠ 0) (hr : orthogonal w x) (hp : x % 90971 ≠ 0) :
    (fun j : Fin n => w j.succ) ≠ 0 := by
  let : Fact (Nat.Prime 90971) := ⟨Cyc22.Eleven.Fixture.prime90971⟩
  intro z
  have cz : (entry x 0 : ZMod 90971) ≠ 0 := by
    rw [cast_head, ZMod.natCast_mod, Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    exact hp
  have t (j : Fin n) : w j.succ = 0 := congrFun z j
  unfold orthogonal at hr
  rw [Fin.sum_univ_succ] at hr
  have p : (entry x 0 : ZMod 90971) * w 0 = 0 := by simpa [t] using hr
  exact hw (funext (fun i => Fin.cases ((mul_eq_zero.mp p).resolve_left cz) t i))

private theorem orthogonal_reduce {k n x y : ℕ} (hk : k+1 ≤ 10)
    {w : Fin (n+1) → ZMod 90971} (hx : bounded k (n+1) x) (hy : bounded k (n+1) y)
    (ux : orthogonal w x) (uy : orthogonal w y) :
    orthogonal (fun j : Fin n => w j.succ) (reduceRow x y) := by
  unfold orthogonal at ux uy ⊢
  rw [Fin.sum_univ_succ] at ux uy
  simp only [Fin.val_zero] at ux uy
  have ex (i : Fin n) :
      (entry (reduceRow x y) i.val : ZMod 90971) * w i.succ =
        (entry x 0 : ZMod 90971) * (entry y i.succ.val * w i.succ) -
        (entry y 0 : ZMod 90971) * (entry x i.succ.val * w i.succ) := by
    rw [cast_reduce hk hx hy i.isLt, sub_mul, mul_assoc, mul_assoc]
    rfl
  simp only [ex, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_right uy, eq_neg_of_add_eq_zero_right ux]
  ring

private theorem maybe_of_kernel {k n : ℕ} {rs : List ℕ} (hk : k+n ≤ 10)
    {w : Fin n → ZMod 90971} (hw : w ≠ 0)
    (h : ∀ x ∈ rs, bounded k n x ∧ orthogonal w x) : maybeZero n rs = true := by
  induction n generalizing k rs with
  | zero => exact (hw (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    rw [maybeZero]
    cases eq : pivot (n+1) rs with
    | nil => rfl
    | cons x xs =>
      have result (z : ℕ) (e : z ∈ x::xs) : bounded k (n+1) z ∧ orthogonal w z :=
        h z (from_pivot (n := n+1) (by rw [eq]; exact e))
      obtain ⟨hx, ux⟩ := result x List.mem_cons_self
      apply Bool.or_eq_true_iff.mpr
      rw [Nat.beq_eq]
      by_cases hp : x % 90971 = 0
      · exact Or.inl hp
      · right
        apply ih (k := k+1) (by omega) (nonzero_tail hw ux hp)
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        obtain ⟨by', uy⟩ := result y (List.mem_cons_of_mem _ hy)
        exact ⟨bounded_reduce (by omega) hx by',
          orthogonal_reduce (by omega) hx by' ux uy⟩

/-- If every input row has digits below the field characteristic and a common
nonzero vector annihilates the rows, the packed test cannot reject them. -/
theorem maybe_of_null {rs : List ℕ} {w : Fin 10 → ZMod 90971} (hw : w ≠ 0)
    (h : ∀ x ∈ rs, (∀ j, j < 10 → entry x j < 90971) ∧
      (∑ j, (entry x j.val : ZMod 90971) * w j) = 0) : maybeZero 10 rs = true :=
  maybe_of_kernel (k := 0) (by decide) hw h

/-- The generator is minus the first evaluation point, reduced modulo 90971. -/
@[expose] def fieldValue (i : ℕ) : ℕ :=
  Nat.mod (Nat.pow 52790 (Nat.mod i 22)) 90971

/-- Pack the field values for the products of i and the indices in js, first digit lowest. -/
@[expose] def row (js : List ℕ) (i : ℕ) : ℕ :=
  js.foldr (fun j a => Nat.add (fieldValue (Nat.mul i j)) (Nat.mul radix a)) 0

theorem fieldValue_lt (i : ℕ) : fieldValue i < 90971 := Nat.mod_lt _ (by decide)

theorem row_entry {js : List ℕ} (i : ℕ) {k : ℕ} (hk : k < js.length) :
    entry (row js i) k = fieldValue (i * js[k]) := by
  induction js generalizing k with
  | nil => exact (Nat.not_lt_zero _ hk).elim
  | cons j js ih =>
    have sm : fieldValue (i*j) < radix :=
      lt_trans (fieldValue_lt _) (by decide)
    have e : row (j::js) i = fieldValue (i*j) + radix * row js i := rfl
    rw [e]
    cases k with
    | zero =>
      rw [entry, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sm]
      rfl
    | succ k =>
      rw [entry, Nat.add_mul_div_left _ _ (by decide : 0 < radix),
        Nat.div_eq_of_lt sm, Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ hk)

end Cyc22.Rect.Grading.Regular.Tide.Coast.Fast
