module

public import ConductorDescent.Interval.PentadFails

/-!
# Orienting each bisection

Left translation preserves the right-lag columns. A translate
by a point outside the subgroup exchanges the two halves.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Finset Digits
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → Fin 5} {π : G →* Two}

private theorem orient (h : Halves π) (A : G → Fin 5) :
    ∃ a : G → Fin 5, inventory a = inventory A ∧ pack π a ∈ (inventory A).split ∧
      ∀ t d, column a t d = column A t d := by
  rcases le_total (line π A 1).rank (line π A other).rank with le | le
  · refine ⟨A,rfl,?_,fun _ _ => rfl⟩
    rw [← pack_total π]
    exact Row.part _ _ (line_size h A 1) le
  obtain ⟨g,hg⟩ := h.onto other
  let a := fun x => A (g*x)
  have eq (q : Two) : line π a q = line π A (other*q) := by
    apply Row.get_injective
    funext i
    rw [line,line,Row.get_ofFn,Row.get_ofFn,table,table,population,population]
    apply card_equiv (Equiv.mulLeft g)
    intro x
    simp [sites,hg,a]
  have flip : pack π a = (pack π A).swap := by
    simp only [pack,eq,mul_one,twice,Prod.swap_prod_mk]
  refine ⟨a,?_,?_,fun t d => ?_⟩
  · rw [← pack_total π,← pack_total π A,flip,Row.plus_comm]
    rfl
  · rw [flip,← pack_total π,Row.plus_comm]
    exact Row.part _ _ (line_size h A other) le
  have e := Equiv.sum_comp (Equiv.mulLeft g)
    (fun x => if A x - A (x*t) = d then (1 : ℕ) else 0)
  simpa only [Equiv.coe_mulLeft,mul_assoc,column,a] using e

theorem forced_ordered (h : Halves π) (n : Fintype.card G = 18)
    (a : inventory A ∈ firsts) (b : inventory B ∈ others) (rule : Rule A B) :
    Forced π A B := by
  obtain ⟨x,ix,mx,cx⟩ := orient h A
  obtain ⟨y,iy,my,cy⟩ := orient h B
  have e (t : G) (i : Fin 5) : (columnRow x y t).get i = (columnRow A B t).get i := by
    rw [get_columnRow,get_columnRow,cx,cy]
  have r : Rule x y := by
    intro t ht i
    rw [e,rule t ht]
  have d := done a _ b
  simp only [test,List.all_eq_true] at d
  have u := forced_of_pass h n r (d _ mx _ my)
  simpa only [Forced,ix,iy,e] using u

theorem forced (h : Halves π) (n : Fintype.card G = 18)
    (a : Inventory A) (b : Inventory B) (rule : Rule A B) : Forced π A B := by
  obtain ⟨u,ne,first⟩ := a.first
  obtain ⟨p,q,r⟩ := forced_ordered h n first (b.changeUnit ne).other (rule.scale ne)
  have v (F : G → Fin 5) : (inventory (scale u F)).get 0 = (inventory F).get 0 := by
    simpa using inventory_scale ne F 0
  refine ⟨(v A).symm.trans p,(v B).symm.trans q,fun t ht => ?_⟩
  have z := column_scale ne A B t 0
  rw [mul_zero] at z
  exact z.symm.trans (r t ht)

end ConductorDescent.Interval.Pentad
