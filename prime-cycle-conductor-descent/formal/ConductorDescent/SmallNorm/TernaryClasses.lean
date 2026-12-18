module

public import ConductorDescent.SmallNorm.TernaryLineup
public import ConductorDescent.SmallNorm.FibreChoice

/-!
# Occupied cosets of the remaining readings

Use the common alphabet of order 15k for the representatives. In
this alphabet their fifth powers give a list of distinct classes
modulo the third roots. The list has at most four members.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Ten.Fibre

universe u

variable {G : Type u} [Group G] {A : G → ℂ} {k n i j : ℕ}

/-- Template indices subject to the sparse matching comparison. -/
@[expose]
def sparse (n : ℕ) := n ∈ [1, 3, 4, 9, 10, 12, 45]

/-- The four template indices tested by counting directed pairs at useful lags. -/
@[expose]
def dense (n : ℕ) := n ∈ [23, 24, 25, 39]

/-- Number of occupied cosets for a sparse or dense template. -/
@[expose]
def classes (n : ℕ) :=
  if n = 45 then 1 else if n = 12 then 4 else if n ∈ [4, 10, 25] then 3 else 2

instance sparseDecidable (n : ℕ) : Decidable (sparse n) := by unfold sparse; infer_instance

instance denseDecidable (n : ℕ) : Decidable (dense n) := by unfold dense; infer_instance

theorem classes_pos (n : ℕ) : 1 ≤ classes n := by unfold classes; split_ifs <;> decide

theorem classes_small (n : ℕ) : classes n ≤ 4 := by unfold classes; split_ifs <;> decide

private theorem class_test : ∀ n : Fin 60, sparse n.val ∨ dense n.val →
    (∀ a, label n.val a / 15 < classes n.val) ∧
    ∀ i : Fin 4, i.val < classes n.val → ∃ a, label n.val a / 15 = i.val := by
  decide +kernel

theorem sparse_tone (c : Candidate A) (h : sparse c.n) (i : Fin 11) :
    (tone (valueAt c.n c.ticket i.val)).val = 0 := by
  have test : ∀ n : Fin 60, sparse n.val → settings n.val = [0] ∧
      ∀ a : Fin 11, (tone (valueAt n.val 0 a.val)).val = 0 := by decide +kernel
  obtain ⟨s, eq⟩ := test ⟨c.n, c.small⟩ h
  have mem := c.listed
  rw [s, List.mem_singleton] at mem
  rw [mem]
  exact eq i

theorem Candidate.class_lt (c : Candidate A) (h : sparse c.n ∨ dense c.n) (i : Fin 11) :
    valueAt c.n c.ticket i.val / 15 < classes c.n := by
  rw [valueAt_class]
  exact (class_test ⟨c.n, c.small⟩ h).1 i

theorem Candidate.rep (c : Candidate A) (h : sparse c.n ∨ dense c.n) (hi : i < classes c.n) :
    ∃ a, label c.n a / 15 = i :=
  (class_test ⟨c.n, c.small⟩ h).2 ⟨i, hi.trans_le (classes_small _)⟩ hi

theorem Candidate.distinguish (c : Candidate A) (h : sparse c.n ∨ dense c.n)
    (hi : i < classes c.n) (hj : j < classes c.n) (e : c.H i ^ 15 = c.H j ^ 15) :
    i = j := by
  obtain ⟨a, ha⟩ := c.rep h hi
  obtain ⟨b, hb⟩ := c.rep h hj
  rw [← ha, ← hb] at e ⊢
  exact c.distinct _ (label_mem c.small _) _ (label_mem c.small _) e

theorem Candidate.member (c : Candidate A) (h : sparse c.n ∨ dense c.n)
    (row : IsRow k A) (hi : i < classes c.n) : c.H i ∈ roots (15 * k) := by
  obtain ⟨a, ha⟩ := c.rep h hi
  have e := c.letter (c.p.symm a)
  rw [Equiv.apply_symm_apply] at e
  change c.H i ^ (15 * k) = 1
  rw [pow_mul, ← ha, ← valueAt_class c.n c.ticket,
    ← symbol_power c.fifth c.third c.H, ← e]
  exact letter_pow (j := 15) (row _)

theorem Candidate.bases (c : Candidate A) (h : sparse c.n ∨ dense c.n)
    (ho : Odd k) (row : IsRow k A) :
    Bases (15 * k) (classes c.n) (fun i => c.H i ^ 5) := by
  refine ⟨(by decide : Odd 15).mul ho, classes_pos _, classes_small _,
    fun i hi => letter_pow (c.member h row hi), ?_⟩
  intro i j hi hj eq
  rw [← pow_mul, ← pow_mul] at eq
  exact c.distinguish h hi hj eq

theorem Candidate.ratio (c : Candidate A) (h : sparse c.n ∨ dense c.n)
    (ho : Odd k) (row : IsRow k A) (hi : i < classes c.n) (hj : j < classes c.n) (ne : i ≠ j) :
    c.H i / c.H j ∈ roots (15 * k) ∧ (c.H i / c.H j) ^ 15 ≠ 1 := by
  have a : c.H i ^ (15 * k) = 1 := c.member h row hi
  have b : c.H j ^ (15 * k) = 1 := c.member h row hj
  have nz := letter_ne_zero ((by decide : Odd 15).mul ho).pos.ne' b
  constructor
  · change (c.H i / c.H j) ^ (15 * k) = 1
    rw [div_pow, a, b, div_one]
  rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ nz)]
  exact fun e => ne (c.distinguish h hi hj e)

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
