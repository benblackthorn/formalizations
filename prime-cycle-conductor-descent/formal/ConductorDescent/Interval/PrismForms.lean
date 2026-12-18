module

public import ConductorDescent.Interval.PrismMove

/-!
# Two tables up to changes of coordinates

Six retained tables give the same normalized rows.
Only the last table needs a separate lift test.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Boundary Finset Digits

/-- The first table after all choices of coordinates. -/
@[expose]
def left : Table := assemble (14,77,108)

/-- The second table after all choices of coordinates. -/
@[expose]
def right : Table := assemble (15,17,17)

/-- Exact populations for the two grades in a three-fibre table. -/
@[expose]
def Fits (A : Grid) (r : Row) : Prop :=
  ∀ i c, A (.ofAdd i) (join 0 c) = pop r.1 i c ∧
    A (.ofAdd i) (join 1 c) = pop r.2 i c

private theorem choose {q : Table} (m : q ∈ seven) :
    ∃ t, (t = left ∨ t = right) ∧
      ∃ (d s : Fin 7) (e : Bool) (u v : Fin 3), d ≠ 0 ∧
        Carries q.1 t.1 d s e u ∧ Carries q.2 t.2 d s e v := by
  simp only [seven,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨left,.inl rfl,1,0,false,0,0,by decide +kernel⟩
  · exact ⟨left,.inl rfl,5,4,true,2,1,by decide +kernel⟩
  · exact ⟨left,.inl rfl,2,1,false,0,0,by decide +kernel⟩
  · exact ⟨left,.inl rfl,4,3,false,0,0,by decide +kernel⟩
  · exact ⟨left,.inl rfl,6,5,true,2,1,by decide +kernel⟩
  · exact ⟨left,.inl rfl,3,2,true,2,1,by decide +kernel⟩
  exact ⟨right,.inr rfl,1,0,false,0,0,by decide +kernel⟩

variable {G : Type u} [Group G] [Fintype G] {a b : G → Fin 49}
  {π : G →* Nine.Three} {ε : Bool}

private theorem fits {r : Row} {d s : Fin 7} (ne : d ≠ 0) {e : Bool} {u : Fin 3}
    (h : Carries (read (table π a)) r d s e u) {z : G}
    (eq : view π e z = Multiplicative.ofAdd u) :
    Fits (table (view π e) (rebase (relabel d s ∘ a) z)) r := by
  intro i c
  obtain ⟨y,hy⟩ : ∃ y, signedIndex e y-u = i := by
    refine ⟨signedIndex e (i+u),?_⟩
    cases e <;> simp [signedIndex]
  have val (j k : Fin 7) :
      table (view π e) (rebase (relabel d s ∘ a) z) (.ofAdd i)
        (join j (d*k+offset d s j)) = table π a (.ofAdd y) (join j k) := by
    have f := transported a π ne s e z j k y
    rw [eq] at f
    rw [← hy]
    exact f
  constructor
  · obtain ⟨k,hk⟩ := onto_colour ne 0 c
    simp only [add_zero] at hk
    have t := (h y k).1
    simp only [read,pop_line,hy,hk] at t
    rw [← t,← hk]
    simpa [offset] using val 0 k
  obtain ⟨k,hk⟩ := onto_colour ne s c
  have t := (h y k).2
  simp only [read,pop_line,hy,hk] at t
  rw [← t,← hk]
  simpa [offset] using val 1 k

theorem forms (h : Oriented a b equal ε) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) :
    ∃ (x y : G → Fin 49) (e : Bool) (t : Table), Oriented x y equal ε ∧
      (t = left ∨ t = right) ∧ Fits (table (view π e) x) t.1 ∧
      Fits (table (view (view π e) ε) y) t.2 := by
  obtain ⟨l,r,k,g,m⟩ := seven_tables h n onto
  obtain ⟨t,which,d,s,e,u,v,ne,hx,hy⟩ := choose m
  obtain ⟨x,tx⟩ := view_onto (view_onto onto k) e (.ofAdd u)
  obtain ⟨y,ty⟩ := view_onto (view_onto (view_onto onto k) ε) e (.ofAdd v)
  have a := fits ne hx tx
  have b := fits ne hy ty
  rw [view_twice _ ε e] at b
  have eq : view (view π k) e = view π (xor k e) := by
    cases k <;> cases e <;> simp [view]
  rw [eq] at a b
  exact ⟨_,_,_,_,(replace g ne s).rebase x y,which,a,b⟩

end ConductorDescent.Interval.Prism
