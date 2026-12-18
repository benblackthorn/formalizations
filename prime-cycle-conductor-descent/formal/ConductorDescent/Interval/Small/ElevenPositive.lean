module

public import ConductorDescent.Interval.Small.ElevenSingletons
import ConductorDescent.Interval.Small.ElevenSaturation
import ConductorDescent.SmallNorm.Labels
import ConductorDescent.Interval.StrictRatios

/-!
# An eleven-site pair cannot have two positive sums
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

private theorem near_ratio (hk : 0 < k) (row : IsRow k A) (near : Near z (rowBag A))
    (nz : z ≠ 0) (x y : G) :
    (A x * star (A y)) ^ 5 ∈ ({1, z, z⁻¹, z * z, z⁻¹ * z⁻¹} : Finset ℂ) := by
  have at_site (i : G) := near (A i) (Multiset.mem_map_of_mem A (mem_univ_val i))
  rw [star_eq_inv hk.ne' (row y), mul_pow, inv_pow]
  rcases at_site x with l | l | l <;> rcases at_site y with r | r | r <;>
    simp [l, r, nz]

variable [Group G]

private theorem near_bound (hk : 0 < k) (l : IsRow k A) (r : IsRow k B)
    (a : Near z (rowBag A)) (b : Near z (rowBag B)) (nz : z ≠ 0) (t : G) :
    (powerImage 5 (rowBag (correctedList A B t))).card ≤ 5 := by
  let D : Finset ℂ := {1, z, z⁻¹, z * z, z⁻¹ * z⁻¹}
  have small : D.card ≤ 5 := by
    unfold D
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))))))
  refine (card_le_card ?_).trans small
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hu)
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hv
  rcases i with (_ | x) | (_ | x)
  · simp [correctedList, completedRow, D]
  · exact near_ratio hk l a nz x (x * t)
  · simp [correctedList, completedRow, D]
  exact near_ratio hk r b nz x (x * t)

theorem no_two_positive (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (l : Double k 5 5 A) (r : Double k 5 5 B) :
    False := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  have lag := lag_eleven ko least n pair (l.cover (by decide) (by decide))
    (r.cover (by decide) (by decide))
  obtain ⟨D, size, low⟩ := (l.cover (dvd_refl 5) (dvd_refl 5)).fixed
    (r.cover (dvd_refl 5) (dvd_refl 5)) ko.pos.ne' pair.1 pair.2.1
  let S := {X : Multiset ℂ | ∃ u : G, u ≠ 1 ∧ X = rowBag (correctedList A B u)}
  obtain ⟨z, nz, diff, twice⟩ := outside_two (Lg := S) ko.pos
    (fun _ ⟨u, h, e⟩ => e.symm ▸ lag u h) ⟨_, t, ne, rfl⟩ size
    (fun _ ⟨u, _, e⟩ => e.symm ▸ low u)
  have total := count_nonidentity ko.pos pair.1 pair.2.1 nz diff 5
  have y : (∑ u ∈ univ.erase 1, powerCount 5 z (rowBag (correctedList A B u))) = 20 := by
    rw [sum_congr rfl (g := fun _ => 2)
      (fun u h => twice _ ⟨u, (mem_erase.mp h).1, rfl⟩)]
    simp [card_erase_of_mem, n]
  obtain ⟨a, b⟩ := singleton_labels ko n l r nz diff (total.symm.trans y)
  have lim := near_bound ko.pos pair.1 pair.2.1 a b nz t
  obtain ⟨i, _, j, _, c, hc, d, _, eq⟩ := lag t ne
  have small := (card_le_card (labels_mono 5 (show cycleBag 7 c ≤
    rowBag (correctedList A B t) from eq.symm ▸ le_self_add.trans le_add_self))).trans lim
  rw [labels_exact ko.pos hc (by decide) (by decide)] at small
  omega

end ConductorDescent.Interval.Small
