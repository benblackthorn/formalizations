module

public import ConductorDescent.Interval.SignedSixteenRule

/-!
# The fifth obstruction at order sixteen

With two negative rows no lag permits the small agreement count.
With one negative row at most eight lags permit it. In each case
the resulting total exceeds the available number of agreements.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Digits Finset
open scoped Classical

universe u

variable {m k : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {a b : G → Fin 5} {i j : Fin 5}

theorem Major.pooled (x : Major a i) (y : Major b j)
    (n : Fintype.card G = 16) (rule : FifthRule a b) :
    256 ≤ (∑ t, column a t 0) + ∑ t, column b t 0 := by
  have low (t : G) : 16 ≤ column a t 0 + column b t 0 := by
    by_cases one : t = 1
    · simp [one,column,n]
    rcases rule.options n t one with large | ⟨small,big⟩
    · exact large.ge
    have := x.difference n t (d := 1) (by decide)
    have := y.difference n t (d := 1) (by decide)
    have := x.difference n t (d := 2) (by decide)
    have := y.difference n t (d := 2) (by decide)
    omega
  have z := sum_le_sum (s := univ) fun t _ => low t
  rw [sum_const,card_univ,n,smul_eq_mul,sum_add_distrib] at z
  exact z

theorem Major.mixed (x : Major a i) (n : Fintype.card G = 16) (rule : FifthRule a b) :
    160 ≤ (∑ t, column a t 0) + ∑ t, column b t 0 := by
  let T := univ.filter fun t => column a t 0 + column b t 0 = 2
  have cap := x.few n T (fun t h => by have := (mem_filter.mp h).2; omega)
  have low (t : G) : 16 + (if t = 1 then 16 else 0) ≤
      column a t 0 + column b t 0 + 14 * (if t ∈ T then 1 else 0) := by
    by_cases one : t = 1
    · simp [one,column,n]
    rw [ite_eq_right one]
    rcases rule.options n t one with large | ⟨small,_⟩
    · omega
    rw [ite_eq_left (show t ∈ T from mem_filter.mpr ⟨mem_univ _,small⟩)]
    omega
  have z := sum_le_sum (s := univ) fun t _ => low t
  simp only [sum_add_distrib,sum_const,card_univ,n,smul_eq_mul,sum_ite_eq',mem_univ,ite_true,
    ← mul_sum,sum_boole,Nat.cast_id] at z
  have eq : univ.filter (· ∈ T) = T := by ext; simp
  rw [eq] at z
  omega

theorem negative_first (hk : 0 < k) (n : Fintype.card G = 16)
    (l : Negative k 5 7 A) (r : Sixteen k B) (dm : 7 ∣ m) (pm : ¬ 5 ∣ m)
    (u : Reads m A a) (v : Reads m B b) (rule : FifthRule a b) : False := by
  obtain ⟨i,x,low⟩ := l.major hk dm pm u
  rcases r with neg | pos
  · obtain ⟨j,y,high⟩ := neg.major hk dm pm v
    have := x.pooled y n rule
    rw [all_zeros,all_zeros] at this
    omega
  have high := pos.small hk pm v
  have := x.mixed n rule
  rw [all_zeros,all_zeros] at this
  omega

/-- A negative row makes the fifth-coordinate test decisive. -/
theorem exclude_negative (hk : 0 < k) (n : Fintype.card G = 16)
    (l : Sixteen k A) (r : Sixteen k B) (lag : ShortLags k A B)
    (one : Negative k 5 7 A ∨ Negative k 5 7 B)
    (dm : 7 ∣ m) (pm : ¬ 5 ∣ m) (left : ∀ x, (A x ^ m) ^ 5 = 1)
    (right : ∀ x, (B x ^ m) ^ 5 = 1) : False := by
  obtain ⟨a,u⟩ := read left
  obtain ⟨b,v⟩ := read right
  have rule := fifth_sixteen hk n lag dm pm u v
  rcases one with neg | neg
  · exact negative_first hk n neg r dm pm u v rule
  exact negative_first hk n neg l dm pm v u rule.swap

end ConductorDescent.Interval.SignedEven
