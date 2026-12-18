module

public import ConductorDescent.Interval.NineteenQuartet
import ConductorDescent.Interval.PowerImages

/-!
# Entries supplied by the four pentagons

A cycle of another prime needs distinct fifth powers. All four
internal directions together supply at most one. Each other
direction must occur among the arrows of the projected ratio.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

namespace Quartet

variable (V : Quartet k A)

theorem hit_cap (t : G) (cop : s.Coprime 5) (z : ℂ) :
    (hits s z (products t A)).card ≤
      (arrows (fun i => V.label i ^ s) (z ^ (5 * s))).card + 1 := by
  let D := arrows (fun i => V.label i ^ s) (z ^ (5 * s))
  let E := insert none (D.image some)
  have size : E.card ≤ D.card + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
  let a (x : G) := V.site (some x)
  let code (x : G) := if a x = a (x * t) then none else some (a x,a (x * t))
  apply le_trans _ size
  apply hit_bound A t s z E code
  · intro x hx
    unfold E code
    split
    · exact mem_insert_self _ _
    rename_i ne
    apply mem_insert_of_mem
    apply mem_image_of_mem
    apply mem_filter.mpr
    refine ⟨by simp,ne,?_⟩
    change V.label (V.site (some x)) ^ s / V.label (V.site (some (x * t))) ^ s = _
    rw [← div_pow, ← V.ratio, ← pow_mul]
    exact powered (dvd_mul_left s 5) hx
  intro x y hx hy same
  apply equal_powers cop (Nat.pos_of_ne_zero (by
    intro zero
    rw [zero] at cop
    exact (by decide : ¬ Nat.Coprime 0 5) cop)) (hx.trans hy.symm)
  rw [V.ratio, V.ratio]
  change V.label (a x) / V.label (a (x * t)) = V.label (a y) / V.label (a (y * t))
  unfold code at same
  split_ifs at same with e f
  · rw [e,f,div_self (V.nz _),div_self (V.nz _)]
  obtain ⟨l,u⟩ := Prod.mk.inj (Option.some.inj same)
  rw [l,u]

include V in
theorem flat_of_many (t : G) (cop : s.Coprime 5) (base : z ^ (5 * s) = 1)
    (many : 8 ≤ (hits s z (products t A)).card) : IsRow (5 * s) A := by
  have bound := V.hit_cap t cop z
  rw [base] at bound
  apply V.flat
  exact seven_arrows (fun i => V.label i ^ s) (fun i => pow_ne_zero _ (V.nz i)) (by omega)

include V in
theorem base_of_many (t : G) (least : 5 = k.minFac) (cop : s.Coprime 5)
    (hz : z ∈ roots k) (many : 6 ≤ (hits s z (products t A)).card) : z ^ (5 * s) = 1 := by
  by_contra ne
  have bound := V.hit_cap t cop z
  have good := nontrivial_ratio (Nat.pos_of_ne_zero V.hk) least (letter_pow hz) ne
  have := four_arrows (fun i => V.label i ^ s) (fun i => pow_ne_zero _ (V.nz i)) good
  omega

end Quartet

end ConductorDescent.Interval.Nineteen
