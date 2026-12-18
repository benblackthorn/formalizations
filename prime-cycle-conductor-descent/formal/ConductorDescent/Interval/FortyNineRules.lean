module

public import ConductorDescent.Interval.ShapeComplete
import ConductorDescent.Interval.NineNoDouble

/-!
# Applying the two incidence exclusions

Each forbidden two-edge bin would supply two seven-by-seven
rectangles with all lag counts divisible by seven, whether
the two edges form a chain or lie in different rows.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {k q : ℕ} {a b : Fin 3 → Label k}
    {A B : Slots 7 (Fin 3) G}

omit [Group G] in
private theorem full (S : Slots 7 (Fin 3) G) (i : Fin 3) : (S.sites (some i)).card = 7 := by
  simpa using S.card_sites (by decide) (some i)

private theorem chain (n : Fintype.card G = 27) (dv : Slots.Divisible A B a b)
    (i j l : Fin 3) : ¬ Chain a b i j l := by
  intro h
  refine Nine.no_two n (full A i) (full A j) (full A j) (full A l) (fun t => ?_)
  simpa only [chain_counting A h t, Slots.terms_zero B b h.2.2.2, Nat.add_zero] using dv _ h.1 t

private theorem double (n : Fintype.card G = 27) (dv : Slots.Divisible A B a b)
    (i j l m : Fin 3) : ¬ Double a b i j l m := by
  rintro ⟨nz, eq, left, right⟩
  have e : gap b (some l) (some m) = gap a (some i) (some j) := eq
  have one (t) := Slots.terms_single B b (i := some l) (j := some m)
    (fun x y h => right x y (h.trans e)) t
  refine Nine.no_two n (full A i) (full A j) (full B l) (full B m) (fun t => ?_)
  rw [← Slots.terms_single A a (i := some i) (j := some j) left, ← one, e]
  exact dv _ nz t

theorem rules (n : Fintype.card G = 27) (dv : Slots.Divisible A B a b) : Shape.Rules q a b :=
  ⟨dv.no_isolated (by decide) (by rw [n]; decide), fun _ => chain n dv, fun _ => double n dv⟩

end ConductorDescent.Interval.FortyNine
