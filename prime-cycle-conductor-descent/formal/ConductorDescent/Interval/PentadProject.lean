module

public import ConductorDescent.Interval.PentadDebt
import Mathlib.Algebra.BigOperators.ModEq

/-!
# The two projected columns

The two bisections determine the totals over all lifts. Inside
the subgroup the identity contributes thirty-six agreements.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Finset Digits
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {π : G →* Two} {A B : G → Fin 5}

private theorem raw (π : G →* Two) (A : G → Fin 5) (out : Bool) (d : Fin 5) :
    (matchHalves (pack π A) out (fun u v => u.all v Row.dot)).get d =
      ∑ t with π t = point out, column A t d := by
  refine Eq.trans ?_ ((fibre_mass π A (point out) d).symm.trans
    (sum_congr (by ext; simp) (fun _ _ => rfl)))
  cases out <;> simp [matchHalves,pack,Row.get_plus,Row.all_dot,line,Row.get_ofFn,
    mass,sum_two,point,twice,sum_add_distrib]

private theorem cap_raw (π : G →* Two) (A : G → Fin 5) (out : Bool) (d : Fin 5) :
    (matchHalves (pack π A) out (fun u v => u.all v Row.meet)).get d =
      Even.cap (table π A) (point out) d := by
  cases out <;> simp [matchHalves,pack,Row.get_plus,Row.all_meet,line,Row.get_ofFn,
    Even.cap,sum_two,point,twice,sum_add_distrib]

theorem cap_ok (π : G →* Two) (A B : G → Fin 5) {out : Bool} {t : G}
    (hy : π t = point out) :
    (columnRow A B t).below (cap (pack π A) (pack π B) out) = true := by
  apply Row.below_of_le
  intro i
  have e := Nat.add_le_add (Even.column_le π A t i) (Even.column_le π B t i)
  rw [hy] at e
  simpa only [get_columnRow,cap,Row.get_plus,cap_raw] using! e

theorem total_get (n : Fintype.card G = 18) (π : G →* Two)
    (A B : G → Fin 5) (out : Bool) (i : Fin 5) :
    (total (pack π A) (pack π B) out).get i =
      ∑ t ∈ Even.lifts π (point out), (columnRow A B t).get i := by
  let f := fun u v : Row => u.all v Row.dot
  let z := (matchHalves (pack π A) out f).plus (matchHalves (pack π B) out f)
  have e : z.get i =
      ∑ t with π t = point out, (columnRow A B t).get i := by
    simp only [z,f,Row.get_plus,raw,get_columnRow,sum_add_distrib]
  cases out
  · have mem : (1 : G) ∈ univ.filter (fun t => π t = point false) := by simp [point]
    have a := add_sum_erase _ (fun t => (columnRow A B t).get i) mem
    have one : (columnRow A B 1).get i = if i = 0 then 36 else 0 := by
      by_cases h : i = 0
      · simp [get_columnRow,column,h,n]
      simp [get_columnRow,column,h,Ne.symm h]
    change ({ z with a := z.a-36 } : Row).get i = _
    rw [← a,one] at e
    have r : ({ z with a := z.a-36 } : Row).get i =
        z.get i - (if i = 0 then 36 else 0) := by
      fin_cases i <;> rfl
    rw [r,e,Nat.add_sub_cancel_left]
    exact sum_congr (by ext; simp [Even.lifts]) fun _ _ => rfl
  refine e.trans (sum_congr ?_ fun _ _ => rfl)
  ext t
  rw [Even.mem_lifts]
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun ht => ⟨fun e => diff (by simpa [point,e] using ht.symm),ht⟩,And.right⟩

theorem total_dot (n : Fintype.card G = 18) (π : G →* Two)
    (A B : G → Fin 5) (out : Bool) (w : Row) :
    w.dot (total (pack π A) (pack π B) out) =
      ∑ t ∈ Even.lifts π (point out), w.dot (columnRow A B t) := by
  simp only [Row.dot_sum,total_get n,mul_sum]
  exact sum_comm

theorem congruent_ok (h : Halves π) (rule : Rule A B) (n : Fintype.card G = 18) :
    congruent (pack π A) (pack π B) = true := by
  have z (i : Fin 5) :
      (total (pack π A) (pack π B) false).get i % 7 = if i = 0 then 0 else 2 := by
    let k := if i = 0 then 0 else 2
    have e : (∑ t ∈ Even.lifts π (point false), (columnRow A B t).get i) ≡
        (∑ _ ∈ Even.lifts π (point false), k) [MOD 7] := by
      refine Nat.ModEq.sum fun t ht => ?_
      rw [Nat.ModEq,rule t (Even.mem_lifts.mp ht).1]
      by_cases a : i = 0 <;> simp [a,k]
    rw [sum_const,h.count,Nat.ModEq] at e
    rw [total_get n,e]
    by_cases a : i = 0 <;> simp [a,k]
  simp only [congruent,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨z 0,z 1⟩,z 2⟩

end ConductorDescent.Interval.Pentad
