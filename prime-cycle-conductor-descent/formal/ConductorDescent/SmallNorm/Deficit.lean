module

public import ConductorDescent.SmallNorm.Columns
import ConductorDescent.SmallNorm.EqualColumns

/-!
# A missing submultiset at the next prime

In a comparison of two equal sums, assume the second multiset has
no nonempty vanishing part. Split at a prime and choose a deficient
column. Among the columns where the first list has no entries choose
a shortest one on the second side. Adding this column to the first
side preserves the deficit and gives a new comparison downstairs.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k r m : ℕ} {U V X : Multiset ℂ}

/-- No nonempty submultiset has sum zero. -/
@[expose]
def ZeroFree (X : Multiset ℂ) : Prop := ∀ Z ≤ X, Z.sum = 0 → Z = 0

theorem ZeroFree.exact (free : ZeroFree V) (le : U ≤ V) (eq : U.sum = V.sum) : U = V := by
  obtain ⟨Z, form⟩ := exists_add_of_le le
  rw [form, Multiset.sum_add] at eq
  have nil := free Z (le_add_self.trans_eq form.symm) (add_eq_left.mp eq.symm)
  rw [form, nil, add_zero]

theorem ZeroFree.column (free : ZeroFree X) {F : Fin r → Multiset ℂ} {η : ℂ}
    (form : X = columns η F) (i : Fin r) : ZeroFree (F i) := by
  intro Z le eq
  have sub := (Multiset.map_le_map le).trans (column_le form i)
  have nil := free _ sub (by rw [scale_sum, eq, mul_zero])
  exact Multiset.map_eq_zero.mp nil

/-- A comparison of two lists of the same sum with a missing occurrence. -/
structure Deficit (k : ℕ) (U V : Multiset ℂ) : Prop where
  left : AllLetters k U
  right : AllLetters k V
  same : U.sum = V.sum
  missing : ¬ U ≤ V
  free : ZeroFree V

/-- A column is ordinary if the first list has no occurrence in it. -/
@[expose]
noncomputable def ordinary (F : Fin r → Multiset ℂ) : Finset (Fin r) :=
  univ.filter fun i => F i = 0

/-- The deficient column i and a shortest ordinary column j. -/
structure Comparison (r m : ℕ) (U V : Multiset ℂ) where
  /-- Columns of the first multiset after removing the corresponding root factors. -/
  F : Fin r → Multiset ℂ
  /-- Columns of the second multiset after removing the corresponding root factors. -/
  H : Fin r → Multiset ℂ
  /-- Index at which some letter occurs more often on the first side than on the second. -/
  i : Fin r
  /-- Index of a shortest column on the second side among those empty on the first. -/
  j : Fin r
  left : U = columns (root r) F
  right : V = columns (root r) H
  l : ∀ t, AllLetters m (F t)
  h : ∀ t, AllLetters m (H t)
  free : ∀ t, ZeroFree (H t)
  miss : ¬ F i ≤ H i
  plain : j ∈ ordinary F
  short : ∀ t ∈ ordinary F, (H j).card ≤ (H t).card
  sums : ∀ t, (H t).sum = (F t).sum + (H j).sum

theorem plain_count (F : Fin r → Multiset ℂ) :
    r ≤ (ordinary F).card + ∑ i, (F i).card := by
  have h : ∑ _ : Fin r, 1 ≤ ∑ i, ((if F i = 0 then 1 else 0) + (F i).card) := by
    refine sum_le_sum fun i _ => ?_
    by_cases e : F i = 0
    · simp [e]
    rw [ite_eq_right e, zero_add]
    exact Multiset.card_pos.mpr e
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, sum_add_distrib] at h
  rwa [ordinary, card_filter]

/-- Every deficient comparison with a short first list has this form. -/
theorem compare_columns (rp : r.Prime) (hm : 0 < m) (cop : r.Coprime m)
    (h : Deficit (r * m) U V) (size : U.card < r) : Nonempty (Comparison r m U V) := by
  have hr := root_primitive r rp.ne_zero
  obtain ⟨F, left, l⟩ := place_columns rp hr cop h.left
  obtain ⟨H, right, s⟩ := place_columns rp hr cop h.right
  have missing : ∃ i, ¬ F i ≤ H i := by
    by_contra! included
    exact h.missing (by rw [left, right]; exact columns_mono _ included)
  obtain ⟨i, miss⟩ := missing
  have pos : (ordinary F).Nonempty := by
    have := plain_count F
    rw [column_weight left] at size
    exact card_pos.mp (by omega)
  obtain ⟨j, plain, short⟩ := exists_min_image (ordinary F) (fun t => (H t).card) pos
  refine ⟨F, H, i, j, left, right, l, s, h.free.column right, miss, plain, short, ?_⟩
  intro t
  have eq := equal_columns rp hm hr cop h.right h.left h.same.symm right left s l t j
  rw [(mem_filter.mp plain).2, Multiset.sum_zero, sub_zero] at eq
  exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)

namespace Comparison

variable (C : Comparison r m U V)

theorem special : C.i ∉ ordinary C.F := by
  intro h
  exact C.miss (by rw [(mem_filter.mp h).2]; exact zero_le)

theorem positive : 0 < (C.F C.i).card :=
  Multiset.card_pos.mpr fun e => C.miss (by rw [e]; exact zero_le)

theorem same (t : Fin r) (plain : t ∈ ordinary C.F) :
    (C.H t).sum = (C.H C.j).sum := by
  rw [C.sums, (mem_filter.mp plain).2, Multiset.sum_zero, zero_add]

/-- Passing to the lower alphabet keeps the missing occurrence. -/
theorem lower : Deficit m (C.F C.i + C.H C.j) (C.H C.i) := by
  refine ⟨fun z hz => (Multiset.mem_add.mp hz).elim (C.l _ z) (C.h _ z),
    C.h _, by rw [Multiset.sum_add, C.sums C.i], ?_, C.free _⟩
  exact fun h => C.miss (le_self_add.trans h)

end Comparison

end ConductorDescent.SmallNorm
