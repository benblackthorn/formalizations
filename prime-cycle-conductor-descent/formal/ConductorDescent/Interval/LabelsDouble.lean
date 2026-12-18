module

public import ConductorDescent.Interval.LabelsMass
import ConductorDescent.Interval.AtomOrders
import ConductorDescent.Interval.AtomDouble

/-!
# One full incidence from each row

At time order 43 the two-incidence obstruction also applies when
the edges lie in separate rows.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {J : Type v}
  {a b : J → Label k} {A B : Slots 11 J G}

/-- A nonzero bin with exactly one unmarked edge in each row. -/
@[expose]
def Double (a b : J → Label k) (i j l m : J) : Prop :=
  let d := a i - a j
  d ≠ 0 ∧ b l - b m = d ∧
    (∀ x y, gap a x y = d → x = some i ∧ y = some j) ∧
    (∀ x y, gap b x y = d → x = some l ∧ y = some m)

theorem no_double (n : Fintype.card G = 43) (dv : Slots.Divisible A B a b) (i j l m : J) :
    ¬ Double a b i j l m := by
  rintro ⟨nz, eq, left, right⟩
  let : CommGroup G := { ‹Group G› with
    mul_comm := Atom.commutative (p := 11) (by decide) (by decide) (by decide) n }
  have card (X : Slots 11 J G) (x : J) : (X.sites (some x)).card = 11 := by
    simpa using X.card_sites (by decide) (some x)
  have e : gap b (some l) (some m) = gap a (some i) (some j) := eq
  have one (t) := Slots.terms_single B b (i := some l) (j := some m)
    (fun x y h => right x y (h.trans e)) t
  refine Atom.no_double n (card A i) (card A j) (card B l) (card B m) (fun t => ?_)
  rw [← Slots.terms_single A a (i := some i) (j := some j) left, ← one, e]
  exact dv _ nz t

end ConductorDescent.Interval.Labels
