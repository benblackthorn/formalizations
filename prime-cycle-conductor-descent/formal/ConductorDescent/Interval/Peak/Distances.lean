module

public import ConductorDescent.Interval.Peak.Arrange

/-!
# Six distances of a row, counted with multiplicity
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary

namespace Balanced

variable {a b : Fin 3 → ℤ} {x y z d : ℤ}

theorem count_perm (a : Fin 3 → ℤ) (d : ℤ) (σ : Equiv.Perm (Fin 3)) :
    (edges (a ∘ σ) d).card = (edges a d).card := by
  rw [edges,edges,card_filter,card_filter]
  let f := Equiv.optionCongr σ
  have same (j : Idx) : j.elim 0 (a ∘ σ) = (f j).elim 0 a := by cases j <;> rfl
  simp only [gap,same]
  exact Equiv.sum_comp (Equiv.prodCongr f f)
    (fun i => if gap a i.1 i.2 = d then 1 else 0)

theorem count_neg (a : Fin 3 → ℤ) (d : ℤ) :
    (edges (-a) d).card = (edges a d).card := by
  rw [edges,edges,card_filter,card_filter]
  have same (j : Idx) : j.elim 0 (-a) = -j.elim 0 a := by cases j <;> simp
  simp only [gap,same,neg_sub_neg]
  exact Equiv.sum_comp (Equiv.prodComm Idx Idx)
    (fun i => if gap a i.1 i.2 = d then 1 else 0)

theorem count_eq (m : MatchesTriple a b) (d : ℤ) :
    (edges a d).card = (edges b d).card := by
  rcases m with ⟨σ,rfl|rfl⟩
  · exact count_perm _ _ _
  exact (count_neg _ _).trans (count_perm _ _ _)

/-- The two even distances among the four normalized heights. -/
@[expose] def ev (x y z : ℤ) := [z,y-x]
/-- The four distances between an odd and an even height. -/
@[expose] def od (x y z : ℤ) := [|x|,|y|,|x-z|,|y-z|]

private theorem dupe (h : 0 < d) (u v : ℤ) :
    (if u-v=d then 1 else 0) + (if v-u=d then 1 else 0) = if |u-v|=d then 1 else 0 := by
  rw [abs_eq_max_neg]
  split_ifs <;> omega

theorem Normal.count (m : Normal a x y z) (h : 0 < d) :
    (edges a d).card = (ev x y z).count d + (od x y z).count d := by
  rw [count_eq m.fits,edges,card_filter]
  have yz := dupe h y z
  have xz := dupe h x z
  have xx := dupe h x 0
  have yy := dupe h y 0
  simp only [sub_zero,zero_sub] at xx yy
  have xy : x-y ≠ d := by have := m.ordered; omega
  have zn : -z ≠ d := by have := m.nonneg; omega
  simp [Fintype.sum_prod_type,Fintype.sum_option,Fin.sum_univ_three,gap,
    Ne.symm h.ne',zn,xy,ev,od,List.count_cons]
  rw [← xx,← yy,← yz,← xz]
  ac_rfl

end Balanced

end ConductorDescent.Interval.Peak
