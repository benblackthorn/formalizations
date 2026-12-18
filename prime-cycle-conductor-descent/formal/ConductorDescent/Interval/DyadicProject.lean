module

public import ConductorDescent.Interval.DyadicNormalize
public import ConductorDescent.Interval.DyadicScores
import ConductorDescent.Interval.EvenLifts

/-!
# The three quotient conditions

A nonzero seventh difference has multiplicity two modulo five at
each nonidentity lag. If its total at the three kernel lags exceeds
six then at least one of the three counts reaches seven.
-/

public section

namespace ConductorDescent.Interval.Dyadic

open Finset Digits
open scoped Classical

universe u v

variable {G : Type u} [Fintype G] [Group G] {A B : G → Fin 7}
  {Q : Type v} [CommGroup Q] [Fintype Q] {a b : Q} {c : Bool}
  {π : G →* Q} {d : Fin 7}

theorem Inventory.chart {i j k : Fin 7} (h : Inventory A i j k)
    (p : Points a b c) (onto : Function.Surjective π) (size : population π univ 1 = 4) :
    Chart (pack (table π A) a b) (index (i,j,k)) := by
  have four (q : Q) : (∑ i, (Row.ofFn (table π A q)).get i) = 4 := by
    simp only [Row.get_ofFn,table_size,population_equal onto,size]
  refine ⟨four 1,four a,four b,four _,Row.get_injective ?_⟩
  funext r
  have f := table_total π A r
  rw [p.sum,h] at f
  simpa only [pack,coarse,Row.get_plus,Row.get_ofFn,index,Row.get_inventory] using! f

private theorem mass_residue (rule : Rule A B)
    (onto : Function.Surjective π) (size : population π univ 1 = 4)
    (h : Tested d) (q : Q) :
    (mass (table π A) q d + mass (table π B) q d) % 5 = if q = 1 then 1 else 3 := by
  have e := Even.residue π q h.ne (fun t ht => rule t ht d h.ne)
  rw [Even.count onto,size,Nat.ModEq] at e
  rw [e]
  split <;> decide

private theorem mass_room (rule : Rule A B)
    (onto : Function.Surjective π) (size : population π univ 1 = 4)
    (h : Tested d) :
    mass (table π A) 1 d + mass (table π B) 1 d ≤ 6 ∨
      7 ≤ Even.cap (table π A) 1 d + Even.cap (table π B) 1 d := by
  by_cases big : 7 ≤ Even.cap (table π A) 1 d + Even.cap (table π B) 1 d
  · exact Or.inr big
  left
  rw [Even.total π A B 1 h.ne]
  have three : (Even.lifts π 1).card = 3 := by rw [Even.count onto,size]; simp
  have exactTwo (t) (ht : t ∈ Even.lifts π 1) :
      column A t d + column B t d = 2 := by
    obtain ⟨nt,pt⟩ := Even.mem_lifts.mp ht
    have le := Nat.add_le_add (Even.column_le π A t d) (Even.column_le π B t d)
    rw [pt] at le
    have m := rule t nt d h.ne
    omega
  rw [sum_congr rfl exactTwo,sum_const,three]
  decide

theorem Rule.tests (rule : Rule A B) (p : Points a b c)
    (onto : Function.Surjective π) (size : population π univ 1 = 4) :
    Tests (pack (table π A) a b) (pack (table π B) a b) c := by
  refine ⟨fits fun d h => ?_,fits fun d h => ?_,room fun d h => ?_,fits fun d h => ?_⟩
  · rw [within_read p _ h,within_read p _ h,add_add_add_comm,Nat.add_mod,
      mass_residue rule onto size h 1,mass_residue rule onto size h a,
      ite_eq_right p.left,ite_eq_left rfl]
  · rw [internal_read p _ h,internal_read p _ h,mass_residue rule onto size h,ite_eq_left rfl]
  · rw [read_plus,read_plus,internal_read p _ h,internal_read p _ h,
      limit_read p _ h,limit_read p _ h]
    exact mass_room rule onto size h
  rw [across_read p _ h,across_read p _ h,mass_residue rule onto size h,ite_eq_right p.right]

end ConductorDescent.Interval.Dyadic
