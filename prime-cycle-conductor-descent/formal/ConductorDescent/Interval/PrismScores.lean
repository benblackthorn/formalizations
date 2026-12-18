module

public import ConductorDescent.Interval.PrismMasks
public import ConductorDescent.Interval.ThirdSpecial

/-!
# Bounds for the mask search

The two sums of squares add to 140. Each is at least 66,
since fourteen sites are divided among three bins.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Boundary Finset Digits

variable {A B : Grid} {D E : Strip}

theorem score_lower (a : Frame 9 (counts (0,1,1) 1) A D) :
    66 ≤ Third.square (total (line A 1)) := by
  have e := a.totals 1
  rw [Nine.three_sum,ite_eq_right (by decide : (1 : Fin 7) ≠ 0),add_zero] at e
  change _ = 14 at e
  rw [total_line a]
  simp only [Third.square, triple, mul_one]
  have q (x : ℕ) : 9*x ≤ x*x+20 := by
    rcases show x ≤ 4 ∨ 5 ≤ x by omega with h | h <;> nlinarith
  have := q (D 1 1)
  have := q (D (.ofAdd 1) 1)
  have := q (D (.ofAdd 2) 1)
  omega

theorem scores (h : Diagram A B D E equal)
    (e : Third.square (triple D 0 1) + Third.square (triple E 0 1) = 122) :
    Third.square (total (line A 1)) + Third.square (total (line B 1)) = 140 := by
  have step {X : Grid} {Y : Strip} (a : Frame 9 (counts (0,1,1) 1) X Y) :
      Third.square (total (line X 1)) = Third.square (triple Y 0 1) + 9 := by
    rw [total_line a]
    have t := a.totals 0
    rw [Nine.three_sum,ite_eq_left rfl] at t
    change _ = 14 at t
    have l (y : Nine.Three) : Y y 1 * Y y 1 + 18 * Y y 0 = Y y 0 * Y y 0 + 81 := by
      have q := together a sparse y
      nlinarith [congrArg (· ^ 2) q, congrArg (· * Y y 0) q]
    simp only [Third.square, triple, mul_one]
    have := l 1
    have := l (.ofAdd 1)
    have := l (.ofAdd 2)
    omega
  rw [step h.left,step h.right]
  omega

theorem listed_masks (h : Diagram A B D E equal) (r : Code)
    (l : centre A = r) (z : centre B = -r)
    (e : Third.square (triple D 0 1) + Third.square (triple E 0 1) = 122)
    {xs : List (ℕ × ℕ)} (test : accounts r xs = true) :
    ∃ p ∈ xs, line A 1 = unmarked r p.1 ∧ line B 1 = unmarked (-r) p.2 := by
  obtain ⟨m,hm,left⟩ := described h.left
  obtain ⟨n,hn,right⟩ := described h.right
  rw [l] at left
  rw [z] at right
  have t := scores h e
  have x := score_lower h.left
  have y := score_lower h.right
  have f := feasible_of h
  rw [left] at x
  rw [right] at y
  rw [left,right] at f t
  have u := List.all_eq_true.mp test _ (List.mem_map.mpr
    ⟨m,List.mem_filter.mpr ⟨hm,decide_eq_true (by unfold size; omega)⟩,rfl⟩)
  have v := List.all_eq_true.mp u _ (List.mem_map.mpr
    ⟨n,List.mem_filter.mpr ⟨hn,decide_eq_true (by unfold size; omega)⟩,rfl⟩)
  refine ⟨(m,n),?_,left,right⟩
  simpa only [size,t,f,ne_eq, bne_self_eq_false, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] using v

end ConductorDescent.Interval.Prism
