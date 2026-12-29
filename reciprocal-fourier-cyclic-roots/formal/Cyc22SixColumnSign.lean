module

public import Cyc22SixColumnPower

/-!
# The fifth-power orientation is forced at the physical hole opposite the center
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem choice {x y : F} (s : x^2 = y^2) : x = y ∨ x = -y := by
  have e : (x-y)*(x- -y) = 0 := by
    calc
      _ = x^2-y^2 := by ring
      _ = _ := by rw [s,sub_self]
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

theorem sign_choice {h : F} (hh : h^2 = 1) : h = 1 ∨ h = -1 :=
  choice (by rw [hh,one_pow])

theorem unit_ne {h : F} (hh : h^2 = 1) : h ≠ 0 := by
  rcases sign_choice hh with rfl | rfl <;> decide

theorem Grid.holes (G : Grid) {h : F} (hh : h^2 = 1) (r : F) :
    h+h*r ∈ G.C ∪ G.D ↔ r ≠ 0 ∧ r ≠ -2 := by
  have he (x : F) : x ≠ 1 ∧ x ≠ -1 ↔ x ≠ h ∧ x ≠ -h := by
    rcases sign_choice hh with rfl | rfl
    · exact Iff.rfl
    · rw [neg_neg]
      exact and_comm
  have e₀ : h+h*r = h ↔ r = 0 := by
    constructor
    · intro k
      apply mul_left_cancel₀ (unit_ne hh)
      exact add_left_cancel (show h+h*r=h+h*0 by rw [k,mul_zero,add_zero])
    · intro k
      rw [k,mul_zero,add_zero]
  have e₂ : h+h*r = -h ↔ r = -2 := by
    constructor
    · intro k
      apply mul_left_cancel₀ (unit_ne hh)
      exact add_left_cancel (show h+h*r=h+h*(-2) by rw [k]; ring)
    · intro k
      rw [k]; ring
  rw [G.both,he]
  exact and_congr (not_congr e₀) (not_congr e₂)

variable {G : Grid} {P : Quintic} {n h : F}

/-- At the missing point −h the value of P is h. Assigning n=−h makes this
a sixth distinct root of the monic majority polynomial. -/
private theorem forbid (s : Pencil G P 0 n) (hh : h^2 = 1)
    (hp : ∀ x : F, P.val x = (x-h)^5) (hn : n = -h) : False := by
  have hm : -h ∉ G.C := by
    intro q
    have hx : h+h*(-2) ∈ G.C ∪ G.D := by
      rw [show h+h*(-2) = -h by ring]
      exact Finset.mem_union_left _ q
    exact ((G.holes hh _).mp hx).2 rfl
  have he : P.val (-h) = h := by
    rw [hp,show -h-h = -2*h by ring,mul_pow,fifth_unit hh,
      show (-2:F)^5 = 1 by decide,one_mul]
  let v := [P.e+n,P.d,P.c,P.b,P.t,1]
  have e (x : F) (hx : x ∈ insert (-h) G.C) : atList v x = 0 := by
    calc
      _ = P.val x + (0*x+n) := by simp only [v,atList,Quintic.val]; ring
      _ = 0 := by
        rcases Finset.mem_insert.mp hx with rfl | hc
        · rw [he,hn]; ring
        · exact s.plus x hc
  have hs : 6 ≤ (insert (-h) G.C).card := by rw [Finset.card_insert_of_notMem hm,G.five]
  exact one_ne_zero (erase_coeff 6 v rfl hs e 1 (by simp [v]))

theorem Pencil.signed {m : F} (s : Pencil G P m n) :
    ∃ h : F, h^2 = 1 ∧ (∀ x ∈ G.C, (x-h)^5 = -h) ∧
      (∀ x ∈ G.D, (x-h)^5 = h) := by
  obtain ⟨a,ha,hp,hm,hn⟩ := s.equations.power
  subst m
  have en : n = a := (choice hn).resolve_right (forbid s ha hp)
  refine ⟨a,ha,?_,?_⟩
  · intro x hx
    have e := s.plus x hx
    rw [hp,en,zero_mul,zero_add] at e
    exact add_right_cancel (e.trans (neg_add_cancel a).symm)
  · intro x hx
    have e := s.minus x hx
    rw [hp,en,zero_mul,zero_add] at e
    exact sub_eq_zero.mp e

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
end
