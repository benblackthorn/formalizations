module

public import ConductorDescent.Further.AtFortyFour.Lifts.Tensor

/-!
# Numbering the sites and forming the tested columns
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Finset Pack

/-- Decode a site number into its fibre and its position, periodically modulo 44. -/
@[expose]
def site (i : ℕ) : Site := (⟨i/11%4,Nat.mod_lt _ (by decide)⟩, (i : J))

/-- Number a site from zero to 43 by listing eleven consecutive positions in each fibre. -/
@[expose]
def number (x : Site) : ℕ := 11*x.1.val+x.2.val

theorem number_lt (x : Site) : number x < 44 := by
  revert x
  decide +kernel

theorem site_number (x : Site) : site (number x) = x := by
  revert x
  decide +kernel

theorem number_site {i : ℕ} (hi : i < 44) : number (site i) = i := by
  exact (by decide +kernel : ∀ a : Fin 44, number (site a.val) = a.val) ⟨i,hi⟩

/-- The bijection between the 44 site numbers and the product coordinates. -/
def allSites : Fin 44 ≃ Site :=
  ⟨fun x => site x.val, fun x => ⟨number x, number_lt x⟩,
    fun x => Fin.ext (number_site x.isLt), site_number⟩

/-- Sum the coefficient columns over all 44 physical sites. -/
@[expose]
def collect (x : Site → Pack) : Pack := total (fun i => x (site i)) 44

theorem collect_val (L : Reader) (x : Site → Pack) :
    L.val (collect x) = ∑ i, L.val (x i) := by
  rw [collect, eval_total, ← Fin.sum_univ_eq_sum_range]
  exact allSites.sum_comp (fun i => L.val (x i))

/-- Count the sites satisfying the predicate by testing the 44 site numbers. -/
@[expose]
def amount (P : Site → Prop) [DecidablePred P] : ℕ :=
  ((List.range 44).filter (fun i => decide (P (site i)))).length

private theorem count {α : Type} (P : α → Prop) [DecidablePred P] (l : List α) :
    (l.filter fun x => decide (P x)).length = (l.map fun x => if P x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases e : P a <;> simp [e, ih, Nat.add_comm]

theorem amount_eq (P : Site → Prop) [DecidablePred P] :
    amount P = ∑ x, if P x then 1 else 0 := by
  unfold amount
  rw [count (fun i => P (site i)), ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
  exact allSites.sum_comp (fun x => if P x then (1 : ℕ) else 0)

/-- Select the first power for false and the second power for true. -/
@[expose]
def power (sq : Bool) : ℕ := if sq then 2 else 1

/-- Use the original form for a linear test and its outer square for a quadratic test. -/
@[expose]
def term (sq : Bool) (x : Pack) : Pack := if sq then outer x x else x

theorem power_ok (sq : Bool) : Power (power sq) := by cases sq <;> decide

end Lift

end ConductorDescent.FortyFour
