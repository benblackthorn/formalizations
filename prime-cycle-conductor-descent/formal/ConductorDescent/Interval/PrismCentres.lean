module

public import ConductorDescent.Interval.PrismReplace
public import ConductorDescent.Interval.PrismOrbit
public import ConductorDescent.Interval.DigitsTranslate

/-!
# Action on centres of pairs

Translating a row by a left origin translates every
centre by the same amount. Reversing quotient time
negates the centres.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Boundary Finset Digits

variable {G : Type u} [Fintype G] [Group G] {a : G → Fin 49} {d : Fin 7}

private theorem locations (a : G → Fin 49) (π : G →* Nine.Three) (c : Fin 7) :
    centre (table π a) c = -∑ x ∈ sites a (join 1 c), (π x).toAdd := by
  unfold centre angle
  congr 1
  conv_rhs => rw [← sum_fiberwise _ π]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl (fun x hx => congrArg Multiplicative.toAdd (mem_filter.mp hx).2), sum_const]
  unfold table population
  congr 3
  exact congrArg card (by ext x; simp)

theorem moved (h : Uniform (adjoin a) (counts (0,1,1) 1))
    (π : G →* Nine.Three) (u : G) (c : Fin 7) :
    centre (table π (rebase a u)) c = centre (table π a) c - (π u).toAdd := by
  have size : (sites (rebase a u) (join 1 c)).card = 2 := by
    have e := (h.rebase u).row (join 1 c)
    have ne : join 1 c ≠ 0 := (by decide : ∀ k, join 1 k ≠ 0) c
    rw [ite_eq_right ne, add_zero, grade_join] at e
    exact e
  rw [locations, locations]
  have eq : (∑ x ∈ sites (rebase a u) (join 1 c), ((π u).toAdd + (π x).toAdd)) =
      ∑ x ∈ sites a (join 1 c), (π x).toAdd := by
    refine sum_equiv (Equiv.mulLeft u) (fun x => ?_) (fun x _ => ?_)
    · change (x ∈ sites (rebase a u) (join 1 c)) ↔ (u*x ∈ sites a (join 1 c))
      rw [sites,sites,mem_filter,mem_filter]
      simp only [mem_univ,rebase]
    simp only [Equiv.coe_mulLeft,map_mul]
    rfl
  rw [sum_add_distrib, sum_const, size] at eq
  rw [← eq, show (2 : ℕ) • (π u).toAdd = -(π u).toAdd from
    (by decide : ∀ t : Fin 3, (2 : ℕ) • t = -t) _]
  abel

omit [Group G] in
private theorem colours_eq (a : G → Fin 49) (ne : d ≠ 0) (s c : Fin 7) :
    sites (relabel d s ∘ a) (join 1 (d*c+s)) = sites a (join 1 c) := by
  have e : relabel d s (join 1 c) = join 1 (d*c+s) := by
    rw [relabel_join]
    simp [offset]
  ext x
  simp only [sites,mem_filter,Function.comp_apply,← e,(relabel_inj ne s).eq_iff]

theorem changed (a : G → Fin 49) (π : G →* Nine.Three)
    (ne : d ≠ 0) (s c : Fin 7) :
    centre (table π (relabel d s ∘ a)) (d*c+s) = centre (table π a) c := by
  rw [locations,locations,colours_eq a ne]

theorem flipped (a : G → Fin 49) (π : G →* Nine.Three) (e : Bool) (c : Fin 7) :
    centre (table (view π e) a) c = signedIndex e (centre (table π a) c) := by
  rw [locations,locations]
  cases e
  · rfl
  simp [view,signedIndex,← sum_neg_distrib]

omit [Fintype G] in
theorem view_twice (π : G →* Nine.Three) (e k : Bool) :
    view (view π e) k = view (view π k) e := by
  cases e <;> cases k <;> rfl

private theorem unmarked_clock {A : Grid} {D : Strip}
    (h : Frame 9 (counts (0,1,1) 1) A D) (c : Fin 7) :
    centre A c = -clock A (join 1 c) := by
  have zero := h.colour (show (-1 : Fin 7) ≠ 0 by decide)
    (show grade (-join 1 c) = -1 by rw [grade_neg,grade_join])
  have z := angle_none (f := fun y => A y (-join 1 c)) (zero.trans (by decide))
  change -angle (fun y => A y (join 1 c)) =
    -(angle (fun y => A y (join 1 c)) - angle (fun y => A y (-join 1 c)))
  rw [z,sub_zero]

theorem aligned {A B : Grid} {D E : Strip} (h : Diagram A B D E equal) (c : Fin 7) :
    centre A c + centre B c = centre A 0 + centre B 0 := by
  simp only [unmarked_clock h.left,unmarked_clock h.right,← neg_add]
  exact congrArg Neg.neg (h.timed _ _ (by rw [grade_join,grade_join]))

end ConductorDescent.Interval.Prism
