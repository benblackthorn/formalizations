module

public import ConductorDescent.Interval.Upper.PartnerAlignment
import ConductorDescent.Interval.LagProduct
import ConductorDescent.Interval.Test
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Counting one label on the opposite axis
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

theorem first_letter (hk : 0 < k) (qp : q.Prime) {a : ℂ} (ha : a ∈ roots k)
    (letters : AllLetters 143 X) (sub : cycleBag q a ≤ X) : a ^ 143 = 1 :=
  letters a (Multiset.mem_of_le sub (cycle_mem qp (letter_ne_zero hk.ne' ha) rfl))

theorem axis_count (hk : 0 < k) (cop : q.Coprime r) (size : q * r = 143)
    (cyc : Uniform k r X) (letters : AllLetters 143 X) (root : z ^ r = 1) :
    powerCount q z X * r = X.card := by
  induction cyc with
  | nil => simp [powerCount]
  | cons j a jp _ ha eq _ ih =>
    subst j
    have given := first_letter hk jp ha letters le_self_add
    have eq := ih (fun _ h => letters _ (Multiset.mem_add.mpr (.inr h)))
    rw [powerCount_add, Multiset.card_add, card_cycleBag, add_mul, eq,
      count_coprime hk ha jp cop.symm, ← pow_mul, size, root, ite_eq_left given.symm, one_mul]

theorem product_axis (hk : 0 < k) (size : q * r = 143)
    (sum : r ∣ ∑ i : Fin r, i.val) (cyc : Uniform k r X) (letters : AllLetters 143 X) :
    X.prod ^ q = 1 := by
  induction cyc with
  | nil => simp
  | cons j a jp _ ha eq _ ih =>
    subst j
    have given := first_letter hk jp ha letters le_self_add
    rw [Multiset.prod_add, mul_pow, ih (fun _ h => letters _ (Multiset.mem_add.mpr (.inr h))),
      mul_one, phase_product r jp.ne_zero a sum, ← pow_mul, mul_comm, size, given]

theorem axis_labels (hk : 0 < k) (cop : q.Coprime r) (size : q * r = 143)
    (cyc : Uniform k r X) (letters : AllLetters 143 X) (len : X.card = h * r)
    (root : z ^ r = 1) (pos : 0 < r) : powerCount q z X = h :=
  Nat.eq_of_mul_eq_mul_right pos ((axis_count hk cop size cyc letters root).trans len)

theorem lag_letters [Group G] (a : IsRow 143 A) (c : IsRow 143 B) (t : G) :
    AllLetters 143 (rowBag (correctedList A B t)) :=
  letters_rowBag _ (corrected_row (P := (A, B)) a c t)

end ConductorDescent.Interval.Upper
