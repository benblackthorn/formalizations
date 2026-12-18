module

public import ConductorDescent.Interval.PrismSeven

/-!
# Changing coordinates on a retained table

The same unit scales all the colours and the two
unmarked grades receive the same shift. The time
translations for the two rows can be different.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Boundary Finset Digits

/-- Population at one time and colour in a word. -/
@[expose]
def pop (w : List Nine.Triple) (y : Fin 3) (c : Fin 7) : ℕ :=
  let t := w[c.val]?.getD (0,0,0)
  if y = 0 then t.1 else if y = 1 then t.2.1 else t.2.2

theorem pop_line (A : Grid) (i : Fin 7) (y : Fin 3) (c : Fin 7) :
    pop (line A i) y c = A (.ofAdd y) (join i c) := by
  fin_cases c <;> fin_cases y <;> rfl

/-- A coordinate change carrying the displayed old row to the new one. -/
@[expose]
def Carries (x y : Row) (d s : Fin 7) (e : Bool) (u : Fin 3) : Prop :=
  ∀ i : Fin 3, ∀ c : Fin 7,
    pop x.1 i c = pop y.1 (signedIndex e i-u) (d*c) ∧
    pop x.2 i c = pop y.2 (signedIndex e i-u) (d*c+s)

instance (x y : Row) (d s : Fin 7) (e : Bool) (u : Fin 3) :
    Decidable (Carries x y d s e u) := by unfold Carries; infer_instance

variable {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three}

theorem transported (a : G → Fin 49) (π : G →* Nine.Three) {d : Fin 7} (ne : d ≠ 0)
    (s : Fin 7) (e : Bool) (u : G) (i c : Fin 7) (y : Fin 3) :
    table (view π e) (rebase (relabel d s ∘ a) u)
      (.ofAdd (signedIndex e y - (view π e u).toAdd)) (join i (d*c+offset d s i)) =
    table π a (.ofAdd y) (join i c) := by
  have moved (x : G) (z : Nine.Three) : view π e x = z ↔ view π e (u*x) = view π e u * z := by
    rw [map_mul,mul_right_inj]
  have direction (x : G) :
      view π e x = view π e u * Multiplicative.ofAdd (signedIndex e y - (view π e u).toAdd) ↔
        π x = Multiplicative.ofAdd y := by
    have f : view π e x = Multiplicative.ofAdd (signedIndex e (π x).toAdd) := by
      cases e <;> rfl
    rw [f]
    change signedIndex e (π x).toAdd = (view π e u).toAdd +
      (signedIndex e y - (view π e u).toAdd) ↔ _
    rw [← add_sub_assoc,add_sub_cancel_left]
    cases e
    · rfl
    simp only [signedIndex,ite_true,neg_inj]
    rfl
  unfold table population
  rw [← relabel_join]
  exact card_equiv (Equiv.mulLeft u) (fun x => by
    simp only [sites,mem_filter,mem_univ,true_and,rebase,Function.comp_apply,
      (relabel_inj ne s).eq_iff,moved x,direction,Equiv.coe_mulLeft])

end ConductorDescent.Interval.Prism
