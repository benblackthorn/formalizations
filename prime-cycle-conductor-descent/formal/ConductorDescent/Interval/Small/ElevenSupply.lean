module

public import ConductorDescent.Interval.Small.ElevenLag
import ConductorDescent.SmallNorm.Labels
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Distinct fifth powers at a fixed seventh power
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

/-- The nonidentity fifth powers carried by products with seventh power z. -/
@[expose]
noncomputable def supply (z : ℂ) (X : Multiset ℂ) : Finset ℂ :=
  (powerImage 5 (X.filter fun v => v ^ 7 = z)).erase 1

theorem supply_mem {y : ℂ} :
    y ∈ supply z X ↔ y ≠ 1 ∧ ∃ v ∈ X, v ^ 7 = z ∧ v ^ 5 = y := by
  simp [supply, powerImage, and_assoc]

private theorem few_at (hk : 0 < k) (ha : a ∈ roots k)
    (eq : {1} + rowBag A = cycleBag 5 a + cycleBag 7 b) (diff : z ≠ b ^ 7) :
    (univ.filter fun x => A x ^ 7 = z).card ≤ 1 := by
  have bound := powerCount_other hk.ne' (by decide : Nat.Prime 7)
    (by decide : Nat.Prime 5) (by decide) z ha
  have main := congrArg (powerCount 7 z) eq
  rw [powerCount_add, powerCount_add, count_full (by decide) (dvd_refl 7),
    ite_eq_right diff.symm] at main
  rw [card_filter, ← powerCount_row]
  omega

variable [Group G]

theorem product_mem {t : G} {y : ℂ} :
    y ∈ supply z (products t A) ↔ y ≠ 1 ∧
      ∃ x : G, (A x * star (A (x * t))) ^ 7 = z ∧ (A x * star (A (x * t))) ^ 5 = y := by
  simp [supply_mem, products, rowBag]

theorem seven_needs (hk : 0 < k) (ha : a ∈ roots k) (t : G)
    (sub : cycleBag 7 a ≤ rowBag (correctedList A B t)) :
    6 ≤ (supply (a ^ 7) (products t A)).card + (supply (a ^ 7) (products t B)).card := by
  let S := supply (a ^ 7) (products t A)
  let T := supply (a ^ 7) (products t B)
  have incl : powerImage 5 (cycleBag 7 a) ⊆ insert 1 (S ∪ T) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
    have eq := cycle_power (by decide) hv
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le sub hv)
    rw [mem_insert, mem_union]
    apply or_iff_not_imp_left.mpr
    intro ne
    rcases i with (_ | x) | (_ | x)
    · exact (ne (one_pow _)).elim
    · exact .inl (product_mem.mpr ⟨ne, x, eq, rfl⟩)
    · exact (ne (one_pow _)).elim
    exact .inr (product_mem.mpr ⟨ne, x, eq, rfl⟩)
  have small := (card_le_card incl).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_union_le _ _)))
  rw [labels_exact hk ha (by decide) (by decide)] at small
  exact Nat.le_of_succ_le_succ small

theorem negative_supply (hk : 0 < k) (n : Fintype.card G = 11)
    (row : IsRow k A) (h : Double k 5 7 A) (t : G) (nz : z ≠ 0) (ne : z ≠ 1) :
    (supply z (products t A)).card ≤ 2 := by
  obtain ⟨_, _, a, ha, b, hb, eq⟩ := (h.minus (by omega)).2
  rw [Assembly.completed, ← Multiset.singleton_add] at eq
  have nb := pow_ne_zero 7 (letter_ne_zero hk.ne' hb)
  let S := univ.filter fun x => A x ^ 7 = z * b ^ 7
  let T := univ.filter fun x => A x ^ 7 = b ^ 7 / z
  have l : S.card ≤ 1 := few_at hk ha eq (fun e =>
    ne (mul_right_cancel₀ nb (e.trans (one_mul _).symm)))
  have r : T.card ≤ 1 := few_at hk ha eq (fun e =>
    ne (mul_left_cancel₀ nb (((div_eq_iff nz).mp e).symm.trans (mul_one _).symm)))
  let f := fun x => (A x * star (A (x * t))) ^ 5
  have part (x : G) : A x ^ 5 = a ^ 5 ∨ A x ^ 7 = b ^ 7 := by
    have mem : A x ∈ {1} + rowBag A := Multiset.mem_add.mpr
      (.inr (Multiset.mem_map_of_mem A (mem_univ_val x)))
    rw [eq] at mem
    exact (Multiset.mem_add.mp mem).imp (cycle_power (by decide)) (cycle_power (by decide))
  refine (card_le_card (t := S.image f ∪ T.image (fun x => f (x * t⁻¹))) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans l) (card_image_le.trans r)))
  intro y hy
  obtain ⟨miss, x, u, rfl⟩ := product_mem.mp hy
  rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow] at u miss
  have e := (div_eq_iff (pow_ne_zero 7 (letter_ne_zero hk.ne' (row (x * t))))).mp u
  rw [mem_union]
  rcases part (x * t) with right | right
  · rcases part x with left | left
    · exact (miss (by rw [left, right, div_self (pow_ne_zero 5 (letter_ne_zero hk.ne' ha))])).elim
    refine .inr (mem_image.mpr ⟨x * t, mem_filter.mpr ⟨mem_univ _, (eq_div_iff nz).mpr ?_⟩,
      by simp [f]⟩)
    exact (mul_comm _ _).trans (e.symm.trans left)
  exact .inl (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, by rw [e, right]⟩, rfl⟩)

end ConductorDescent.Interval.Small
