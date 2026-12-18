module

public import ConductorDescent.Interval.NineteenDisplay
import ConductorDescent.Interval.Normalization

/-!
# Actual sites in a completed row of four pentagons

The added occurrence belongs to exactly one index. Its block has
four original sites, while the others have five apiece.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B}

namespace Quartet

variable (V : Quartet k A)

/-- The set of original sites of a given pentagon. -/
@[expose]
noncomputable def places (i : Fin 4) : Finset G :=
  univ.filter fun x => V.site (some x) = i

omit [Group G] in
theorem here {i : Fin 4} {x : G} : x ∈ V.places i ↔ V.site (some x) = i := by
  simp [places]

omit [Group G] in
theorem disjoint {i j : Fin 4} (diff : i ≠ j) : Disjoint (V.places i) (V.places j) :=
  disjoint_left.mpr fun _ a b => diff ((V.here.mp a).symm.trans (V.here.mp b))

omit [Group G] in
theorem width (n : Fintype.card G = 19) (i : Fin 4) :
    (V.places i).card = if V.site none = i then 4 else 5 := by
  let : Fintype ↥(roots 5) :=
    (Set.finite_of_encard_eq_coe (encard_roots (by decide : 0 < 5))).fintype
  have total := Fintype.card_congr V.e
  rw [Fintype.card_option, n, Fintype.card_prod, Fintype.card_fin] at total
  have roots_count : Fintype.card ↥(roots 5) = 5 := by omega
  have eq := Equiv.sum_comp V.e (fun x => if V.site x = i then (1 : ℕ) else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_option] at eq
  have id (x) : V.site (V.e x) = x.1 := by simp [site]
  simp only [id, sum_const, card_univ, roots_count, smul_eq_mul,
    ← mul_sum, sum_ite_eq', mem_univ, ite_true, mul_one] at eq
  rw [places,card_filter]
  by_cases same : V.site none = i
  · rw [ite_eq_left same] at eq ⊢
    omega
  rw [ite_eq_right same] at eq ⊢
  omega

end Quartet

namespace Display

variable (H : Display k A B)

/-- Sites of one block in a specified row. -/
@[expose]
noncomputable def block (b : Bool) (i : Fin 4) : Finset G :=
  if b then H.right.places i else H.left.places i

/-- Index of the incomplete pentagon in that row. -/
@[expose]
noncomputable def mark (b : Bool) : Fin 4 :=
  if b then H.right.site none else H.left.site none

theorem disjoint (b : Bool) {i j : Fin 4} (ne : i ≠ j) :
    Disjoint (H.block b i) (H.block b j) := by
  cases b
  · exact H.left.disjoint ne
  exact H.right.disjoint ne

theorem width (b : Bool) (i : Fin 4) :
    (H.block b i).card = if H.mark b = i then 4 else 5 := by
  cases b
  · exact H.left.width H.pair.size i
  exact H.right.width H.pair.size i

end Display

end ConductorDescent.Interval.Nineteen
