module

public import ConductorDescent.Applications.QuarterTriangle
public import ConductorDescent.Applications.QuarterPattern

/-!
# A table for one column

The signs of one pair of slots divide the 462 choices
into two sets. Add the corresponding coefficients to all
the fields in each set simultaneously.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Grid Binary

/-- Contribution of two slots to all choices at once. -/
@[expose]
noncomputable def pair (v i r : ℕ) :=
  let d := pattern i ^^^ pattern r
  v * (ones ^^^ d) + (2^40-v)*d

/-- All 462 values on column `j` of parent `x`. -/
@[expose]
noncomputable def table (x j : ℕ) :=
  (12 * evenWeight 0) * ones +
    2 * total (fun i => total (fun r => pair (coefficient evenWeight x j j i r) i r) i) 12

private theorem pair_eq (v : ℕ) {i r : ℕ} (hi : i < 12) (hr : r < 12) :
    pair v i r = pack 48 (fun a => term v a a i r) 462 := by
  have hb (a : ℕ) (_ : a < 462) :
      (if Positive.pick a i = Positive.pick a r then 0 else 1 : ℕ) < 2^48 := by
    split <;> decide
  simp only [pair, different hi hr, ones_eq]
  rw [xor_fields (by decide) (fun _ _ => by decide) hb,
    mul_fields, mul_fields, add_fields]
  refine pack_congr fun a _ => ?_
  by_cases h : Positive.pick a i = Positive.pick a r <;> simp [term, h]

private theorem sum_pack {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n, f i = pack 48 (g i) 462) :
    total f n = pack 48 (fun a => total (fun i => g i a) n) 462 := by
  rw [← sum_fields, total_eq, total_eq]
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

theorem table_eq (x j : ℕ) :
    table x j = pack 48 (fun a => raw evenWeight x j j a a) 462 := by
  simp_rw [raw_triangle]
  let v (i r : ℕ) := coefficient evenWeight x j j i r
  have h (i : ℕ) (hi : i < 12) :
      total (fun r => pair (v i r) i r) i =
        pack 48 (fun a => total (fun r => term (v i r) a a i r) i) 462 :=
    sum_pack (g := fun r a => term (v i r) a a i r)
      (fun r hr => pair_eq _ hi (hr.trans hi))
  have hh := sum_pack (f := fun i => total (fun r => pair (v i r) i r) i)
    (g := fun i a => total (fun r => term (v i r) a a i r) i) h
  rw [table, ones_eq, hh, mul_fields, mul_fields, add_fields]
  simp only [v, mul_one]

theorem read_table (x j : ℕ) {a : ℕ} (ha : a < 462) :
    piece (table x j) (a*48) 48 = raw evenWeight x j j a a := by
  rw [table_eq, piece_pack (by decide) (fun i _ => raw_lt x j i) ha]

end ConductorDescent.Pentagon.Quarter
