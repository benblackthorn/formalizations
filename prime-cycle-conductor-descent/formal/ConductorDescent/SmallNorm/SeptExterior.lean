module

public import ConductorDescent.SmallNorm.SeptInterior
import ConductorDescent.SmallNorm.SeptCardinality

/-!
# Vanishing of exterior discrepancies

A nonzero discrepancy on an exterior class has seven translates.
They give weight at least fourteen, whereas the two verified
single-edge bounds give total weight at most thirteen.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {e : Fin 10 ≃ G} {d : Bool}
  {x y : G} {A B : G → ℂ} {q : ℂ} {s : Verdict} {k m n w z : ℕ} {H K : ℕ → ℂ}

theorem exterior (seven : 7 ∣ k) (c : Clock d e) (h : Uniform A B)
    (a : Bases k m H) (b : Bases k n K)
    (sp : Spells m H (based e x A) w) (sq : Spells n K (based e y B) z)
    (sum : principal (loops (record d w)) + principal (loops (record d z)) = top)
    (side : principal (loops (record d w)) ≠ top - principal (loops (record d w)))
    (ta : m = 4 → singleTest s (record d w) = true)
    (tb : n = 4 → singleTest s (record d z) = true)
    (hq : q ∈ roots k) (ne : q ^ 3 ≠ 1) (far : q ^ 21 ≠ 1) :
    Balanced 0 (ratios (based e x A) d q) (ratios (based e y B) d q) := by
  obtain ⟨_, u⟩ := route_for a hq ne
  obtain ⟨_, t⟩ := route_for b hq ne
  have x0 := read_gather d a sp u.select
  have y0 := read_gather d b sq t.select
  apply balanced_of_blank
  by_contra bad
  let v := discrepancy (ratios (based e x A) d q) (ratios (based e y B) d q)
  have nz : v ≠ blank := bad
  choose l ls using fun i => route_for a (translate_mem hq seven i) (translates_outside far i)
  choose r rs using fun i => route_for b (translate_mem hq seven i) (translates_outside far i)
  have xa (i) := read_gather d a sp (ls i).select
  have yb (i) := read_gather d b sq (rs i).select
  have eq (i : Fin 7) : v = discrepancy (ratios (based e x A) d (translate q i))
      (ratios (based e y B) d (translate q i)) :=
    shift_discrepancy c h (letter_pow primitive.pow_eq_one) ne (translates_outside far i)
      x0 y0 (xa i) (yb i)
  have left (i : Fin 7) (empty : (support (r i)).card = 0) :
      cross (gather (record d w) (l i)) = v :=
    (single_row ((rs i).found b) (xa i) (yb i) empty).symm.trans (eq i).symm
  have right (i : Fin 7) (empty : (support (l i)).card = 0) :
      cross (gather (record d z) (r i)) = v := by
    have E := eq i
    rw [discrepancy_comm] at E
    exact (single_row ((ls i).found a) (yb i) (xa i) empty).symm.trans E.symm
  have nonempty (i : Fin 7) (h1 : (support (l i)).card = 0)
      (h2 : (support (r i)).card = 0) : False :=
    nz ((left i h2).symm.trans (empty_cross ((ls i).found a) h1))
  have low := weight_lower (l := l) (r := r) nonempty
  have high := Nat.add_le_add (weight_upper a hq far ls nz ta left)
    (weight_upper b hq far rs nz tb right)
  have cap := allowances sum side s v
  omega

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
