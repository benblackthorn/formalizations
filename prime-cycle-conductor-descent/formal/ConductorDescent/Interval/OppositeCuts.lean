module

public import ConductorDescent.Interval.TranslateCuts
import ConductorDescent.Interval.SquareCuts

/-!
# Two opposite odd heights cannot occur on their own

The crossing congruence for one signed difference yields symmetry of
a partial overlap modulo p. The translation exclusion upgrades that
symmetry to equality over the integers. The total would be even by
inversion of lags, whereas the two slot sizes are odd.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G] {P Q X : Finset G}

theorem cuts_compl (P X : Finset G) (t : G) : cuts P X t + cuts P Xᶜ t = P.card := by
  rw [← cuts_target disjoint_compl_right, union_compl]
  simp [cuts]

private theorem cut_congr (a : P.card = p) (b : Q.card = p)
    (dis : Disjoint P Q) (union : P ∪ Q = X)
    (dvd : ∀ t, p ∣ cuts X X t) (h : ∀ t, p ∣ cuts P Xᶜ t + cuts Xᶜ Q t) (t : G) :
    cuts P X t ≡ cuts X P t [MOD p] := by
  have source := cuts_compl P X t
  have target := cuts_compl Q X t⁻¹
  rw [cuts_inv, cuts_inv] at target
  have part := cuts_target dis X t
  rw [union] at part
  have eq : cuts P Xᶜ t + cuts Xᶜ Q t + cuts X X t + cuts P X t =
      p + p + cuts X P t := by omega
  have first := Nat.modEq_zero_iff_dvd.mpr (h t)
  have second := Nat.modEq_zero_iff_dvd.mpr (dvd t)
  have mod := first.add second
  have twice := Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)
  exact (mod.trans (twice.add twice).symm).add_left_cancel (by rw [eq])

omit [Fintype G] in
private theorem full_translate (a : P.card = p) (b : Q.card = p)
    (union : P ∪ Q = X) {t : G} (full : cuts P X t = p) (zero : cuts X P t = 0) :
    P.image (· * t) = Q := by
  have all : P.filter (fun x => x * t ∈ X) = P :=
    eq_of_subset_of_card_le (filter_subset _ _) (a.trans full.symm).le
  have inj : Function.Injective (fun x : G => x * t) := fun _ _ h => mul_right_cancel h
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have tx : x * t ∈ X := (mem_filter.mp (show x ∈ P.filter (fun z => z * t ∈ X)
      from all.symm ▸ hx)).2
    rw [← union] at tx
    refine (mem_union.mp tx).resolve_left fun bad => ?_
    have pos : 0 < cuts X P t :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨union ▸ mem_union_left _ hx, bad⟩⟩
    omega
  · rw [card_image_of_injective _ inj, a, b]

private theorem partial_equal (po : Odd p) (lo : 2 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (a : P.card = p) (b : Q.card = p) (dis : Disjoint P Q) (union : P ∪ Q = X)
    (dvd : ∀ t, p ∣ cuts X X t) (h : ∀ t, p ∣ cuts P Xᶜ t + cuts Xᶜ Q t) (t : G) :
    cuts P X t = cuts X P t := by
  have le (s : G) : cuts P X s ≤ cuts X P s := by
    by_contra! bad
    have bound : cuts P X s ≤ p := a ▸ card_filter_le _ _
    have eq := cut_congr a b dis union dvd h s
    have m := (Nat.modEq_iff_dvd' bad.le).mp eq.symm
    have ge := Nat.le_of_dvd (Nat.sub_pos_of_lt bad) m
    exact not_translated po lo n a dis union dvd
      (full_translate a b union (t := s) (by omega) (by omega))
  have back := le t⁻¹
  rw [cuts_inv, cuts_inv] at back
  exact (le t).antisymm back

/-- The signed count P to the complement, plus the complement to Q,
cannot be divisible by p at every lag. -/
theorem opposite_cuts (po : Odd p) (lo : 2 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (a : P.card = p) (b : Q.card = p) (dis : Disjoint P Q) (union : P ∪ Q = X)
    (dvd : ∀ t, p ∣ cross X t) (h : ∀ t, p ∣ cuts P Xᶜ t + cuts Xᶜ Q t) : False := by
  have size : X.card = 2 * p := by rw [← union, card_union_of_disjoint dis, a, b, two_mul]
  have div (t) : p ∣ cuts X X t :=
    (Nat.dvd_add_right (dvd t)).mp (by rw [cross_add_overlap, size]; exact dvd_mul_left _ _)
  have symm (t : G) : cuts P Q t = cuts P Q t⁻¹ := by
    have eq := partial_equal po lo n a b dis union div h t
    rw [← union, cuts_target dis, cuts_union dis] at eq
    rw [cuts_inv]
    exact Nat.add_left_cancel eq
  have zero : cuts P Q 1 = 0 := by
    rw [cuts, card_eq_zero]
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have e := mem_filter.mp hx
    exact disjoint_left.mp dis e.1 (by simpa using e.2)
  have even : (∑ t, (cuts P Q t : ZMod 2)) = 0 := by
    apply sum_ninvolution (·⁻¹) _ _ (fun _ => mem_univ _) inv_inv
    · intro t
      rw [← symm, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    · intro t nz eq
      have one : t = 1 := square_inj n (by
        dsimp only
        rw [sq, one_pow]
        simpa only [eq] using mul_inv_cancel t)
      exact nz (by simp [one, zero])
  rw [← Nat.cast_sum, cuts_sum, a, b, ZMod.natCast_eq_zero_iff] at even
  obtain ⟨k, hk⟩ := po.mul po
  omega

end ConductorDescent.Interval
