module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.Small.SeptetEdges
import ConductorDescent.Interval.AssemblyBags

/-!
# At most two cubes per row over a fixed nonidentity fifth root
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {a b c d u v w z : ℂ}

variable {x y : ℂ}

private theorem edge (nx : x ≠ 0) (ne : x / y ≠ 1)
    (left : x = 1 ∨ x = a ∨ x = b) (right : y = 1 ∨ y = a ∨ y = b) :
    EitherWay (x / y) a ∨ EitherWay (x / y) b ∨ EitherWay (x / y) (a / b) := by
  rcases left with l|l|l <;> rcases right with r|r|r <;>
    simp only [l, r, EitherWay, div_one, one_div, inv_div] at nx ne ⊢ <;>
    first | tauto | exact (ne (div_self nx)).elim

theorem two_edges (hk : 0 < k) (n : Fintype.card G = 7)
    (row : IsRow k A) (h : Double k 3 3 A) (tm : 3 ∣ m)
    (hd : d ^ 5 = 1) (ne : d ≠ 1) :
    ∃ u v : ℂ, ∀ z ∈ products t A, z ^ m = d → z ^ 3 = u ∨ z ^ 3 = v := by
  obtain ⟨a, _, b, _, eq⟩ := h.plus (by omega)
  have only (x : G) : A x ^ 3 = 1 ∨ A x ^ 3 = a ^ 3 ∨ A x ^ 3 = b ^ 3 := by
    have mem : A x ∈ rowBag A := Multiset.mem_map_of_mem _ (mem_univ_val _)
    rw [eq] at mem
    simp only [Multiset.mem_add, Multiset.mem_singleton] at mem
    rcases mem with hit|hit|hit
    · exact .inl (by rw [hit, one_pow])
    · exact .inr (.inl (cycle_power (by decide) hit))
    exact .inr (.inr (cycle_power (by decide) hit))
  obtain ⟨j, rfl⟩ := tm
  obtain ⟨u,v,pick⟩ := directed hd ne j (a ^ 3) (b ^ 3)
  refine ⟨u,v,?_⟩
  intro z hz lab
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hz
  rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, pow_mul, div_pow] at lab
  rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow]
  apply pick _ lab
  exact edge (pow_ne_zero 3 (letter_ne_zero hk.ne' (row x)))
    (fun h => ne (by rw [← lab, h, one_pow])) (only x) (only (x * t))

theorem cannot_fit (hk : 0 < k) (n : Fintype.card G = 7)
    (pair : (A, B) ∈ legendrePairs k G) (l : Double k 3 3 A) (r : Double k 3 3 B)
    (lay : Layer 5 m A B) (fd : 5 ∣ m) (hc : c ∈ roots k) (ne : c ^ m ≠ 1)
    (sub : ∀ z ∈ cycleBag 5 c, z ∈ rowBag (correctedList A B t)) : False := by
  have hd := lay.powers t c (sub c (cycle_origin (by decide) _))
  obtain ⟨x,y,left⟩ := two_edges (t := t) hk n pair.1 l lay.1 hd ne
  obtain ⟨u,v,right⟩ := two_edges (t := t) hk n pair.2.1 r lay.1 hd ne
  let D : Finset ℂ := {x,y,u,v}
  have cover : powerImage 3 (cycleBag 5 c) ⊆ D := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hw)
    have h := sub z hz
    have value := constant (by decide) fd hz
    rw [Assembly.corrected] at h
    rcases Multiset.mem_add.mp h with h|h
    · rcases Multiset.mem_add.mp h with h|h
      · simp only [D, mem_insert, mem_singleton]
        exact (left _ h value).imp_right Or.inl
      simp only [D, mem_insert, mem_singleton]
      exact .inr (.inr (right _ h value))
    have one : z = 1 := by simpa using h
    exact (ne (by rw [← value, one, one_pow])).elim
  have bound := card_le_card cover
  rw [distinct_powers hk.ne' (by decide) (by decide) (by decide) _ hc] at bound
  have few : D.card ≤ 4 := by
    have f : (insert u ({v} : Finset ℂ)).card ≤ 2 := (card_insert_le ..).trans (by simp)
    have g : (insert y ({u,v} : Finset ℂ)).card ≤ 3 :=
      (card_insert_le ..).trans (Nat.add_le_add_right f 1)
    exact (card_insert_le ..).trans (Nat.add_le_add_right g 1)
  omega

end ConductorDescent.Interval.Small.Septet
