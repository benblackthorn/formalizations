module

public import ConductorDescent.Interval.Peak.Census

/-!
# Products of extreme lags
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Exit

variable {S T : Finset G}

private theorem triangle (R : Finset G) (x y : G) :
    cross R x + cross R y + cross R (x*y) ≤ Fintype.card G := by
  let f (a z : G) := if z ∈ R ∧ z*a ∉ R then (1 : ℕ) else 0
  let g (z : G) := if z ∉ R ∧ z*(x*y) ∈ R then (1 : ℕ) else 0
  have small (z : G) : f x z + f y (z*x) + g z ≤ 1 := by
    by_cases s : z ∈ R <;> by_cases t : z*x ∈ R <;> by_cases u : z*(x*y) ∈ R <;>
      simp [f,g,s,t,u,mul_assoc]
  have bound := sum_le_sum (s := univ) (fun z _ => small z)
  have shift : (∑ z, f y (z*x)) = ∑ z, f y z := Equiv.sum_comp (Equiv.mulRight x) (f y)
  have last : (∑ z, g z) = cross R (x*y) := by
    rw [← cross_compl,cross_indicator]
    simp only [g,mem_compl,not_not]
  rw [sum_add_distrib,sum_add_distrib,shift,last,sum_const,card_univ,smul_eq_mul,mul_one] at bound
  rw [cross_indicator,cross_indicator]
  exact bound

theorem Census.product (c : Census p S T) {x y : G}
    (a : x ∈ lags S T (3*p)) (b : y ∈ lags S T (3*p)) :
    x*y ∈ insert 1 (lags S T p) := by
  rw [mem_insert,mem_lags]
  by_cases e : x*y = 1
  · exact .inl e
  right
  have sz := c.n
  have m := triangle S x y
  have n := triangle T x y
  have values := crossing_three sz c.a c.b c.dv _ e
  rw [mem_lags] at a b
  omega

theorem Census.fourth (c : Census p S T) {x : G} (a : x ∈ lags S T (3*p)) :
    (x^2)^2 ∉ insert 1 (lags S T p) := by
  intro h
  have lo := c.lo
  have b : x^2 ∈ lags S T p := by
    rw [← c.squares]
    exact mem_image.mpr ⟨x,a,rfl⟩
  rw [mem_insert,← c.squares] at h
  rcases h with h | h
  · have e : x^2 = 1 := square_inj c.n (h.trans (one_pow 2).symm)
    rw [mem_lags,e,cross_one,cross_one] at b
    omega
  obtain ⟨y,hy,eq⟩ := mem_image.mp h
  have e : y = x^2 := square_inj c.n eq
  rw [mem_lags,e] at hy
  rw [mem_lags] at b
  omega

end Exit

end ConductorDescent.Interval.Peak
