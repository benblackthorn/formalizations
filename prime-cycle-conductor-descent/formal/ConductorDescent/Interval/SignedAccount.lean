module

public import ConductorDescent.Interval.SignedCost
public import ConductorDescent.Boundary.Slices

/-!
# Summing the singleton bound over lags

For a family of specified values at each lag, bound the number in
each cycle by the terms that require singletons. A value represented
in more than one cycle is needed only once.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset
open scoped Classical

universe u

variable {k r c : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z : ℂ}

/-- The lag decomposition before the lengths have been restricted. -/
@[expose]
def Tiled (k : ℕ) (A B : G → ℂ) : Prop :=
  ∀ t, t ≠ 1 → Cycles k (rowBag (correctedList A B t))

/-- A candidate cycle contained in a corrected lag. -/
structure Tile (k : ℕ) (A B : G → ℂ) (t : G) (r : ℕ) (z : ℂ) : Prop where
  prime : r.Prime
  divides : r ∣ k
  letter : z ∈ roots k
  tail : ∃ Y, Cycles k Y ∧ rowBag (correctedList A B t) = cycleBag r z + Y

theorem Tile.sub (h : Tile k A B t r z) : cycleBag r z ≤ rowBag (correctedList A B t) := by
  obtain ⟨_,_,eq⟩ := h.tail
  rw [eq]
  exact le_self_add

theorem Tile.nodup (h : Tile k A B t r z) (hk : 0 < k) : (cycleBag r z).Nodup :=
  (SmallNorm.full_block h.prime (letter_ne_zero hk.ne' h.letter)).1

theorem Tile.high (h : Tile k A B t r z) (least : 5 = k.minFac) :
    r = 5 ∨ r = 7 ∨ 11 ≤ r := by
  have := Nat.minFac_le_of_dvd h.prime.two_le h.divides
  have six : r ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) h.prime
  have eight : r ≠ 8 := by rintro rfl; exact (by decide : ¬ Nat.Prime 8) h.prime
  have nine : r ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) h.prime
  have ten : r ≠ 10 := by rintro rfl; exact (by decide : ¬ Nat.Prime 10) h.prime
  omega

private theorem local_bound (tile : Cycles k (rowBag (correctedList A B t)))
    (W : Finset ℂ) (hit : W ⊆ (rowBag (correctedList A B t)).toFinset)
    (each : ∀ r z, Tile k A B t r z →
      c * ((cycleBag r z).toFinset ∩ W).card ≤ cost L R t (cycleBag r z)) :
    c * W.card ≤ 2 * (L.s + R.s) := by
  have low (X : Multiset ℂ) (h : Cycles k X) (Z : Multiset ℂ) (tail : Cycles k Z)
      (eq : rowBag (correctedList A B t) = X + Z) :
      c * (X.toFinset ∩ W).card ≤ cost L R t X := by
    induction h generalizing Z with
    | nil => simp
    | @cons r z rp rd hz Y cy ih =>
      have first := each r z ⟨rp,rd,hz,_,cy.add tail,by rw [eq,add_assoc]⟩
      have last := ih _ (.cons r z rp rd hz tail) (by rw [eq,add_assoc,add_left_comm])
      rw [cost_add,Multiset.toFinset_add,union_inter_distrib_right]
      exact (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
        (by rw [mul_add]; exact Nat.add_le_add first last)
  have step := low _ tile _ .nil (add_zero _).symm
  rw [inter_eq_right.mpr hit] at step
  exact step.trans (allowance L R t)

theorem account (h : Tiled k A B) (W : G → Finset ℂ)
    (hit : ∀ t, W t ⊆ (rowBag (correctedList A B t)).toFinset)
    (each : ∀ t, t ≠ 1 → ∀ r z, Tile k A B t r z →
      c * ((cycleBag r z).toFinset ∩ W t).card ≤ cost L R t (cycleBag r z)) :
    c * (∑ t ∈ univ.erase (1 : G), (W t).card) ≤
      (Fintype.card G - 1) * (2 * (L.s + R.s)) := by
  have total := sum_le_sum (s := univ.erase (1 : G)) fun t ht =>
    local_bound (h t (mem_erase.mp ht).1) _ (hit t) (each t (mem_erase.mp ht).1)
  rw [← mul_sum,sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul] at total
  exact total

end ConductorDescent.Interval.SignedEven
