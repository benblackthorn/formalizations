module

public import ConductorDescent.Interval.Small.Eight.Outlier

/-!
# The singleton gives multiplicity one in each direction
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {ξ : ℂ} {n : ℕ}
open Strict Time
open NineSites (entry probeWeight tested)


namespace Letters

variable (s : Letters ξ A) {d : ℂ}

theorem outlier_hits (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (ha : IsRow k A)
    (eq : s.n = 716) (nt : t ≠ 1) (nd : d ≠ 1) :
    hits A t d =
      (if s.a ^ 105 = d then 1 else 0) + (if 1 / s.a ^ 105 = d then 1 else 0) := by
  let l := if s.a ^ 105 = d then 1 else 0
  let r := if 1 / s.a ^ 105 = d then 1 else 0
  let u := s.site 0
  have nz := pow_ne_zero 105 (letter_ne_zero ho.pos.ne' (s.legal ha eq))
  calc
    hits A t d = ∑ x, ((if x*t = u then l else 0) + if x = u then r else 0) := by
      apply sum_congr rfl
      intro x _
      have step : x*t ≠ x := fun e => nt (mul_left_cancel (e.trans (mul_one x).symm))
      have h1 : A x ^ 105 = if x = u then 1 else s.a ^ 105 := s.singleton h eq _
      have h2 : A (x*t) ^ 105 = if x*t = u then 1 else s.a ^ 105 := s.singleton h eq _
      rw [h1,h2]
      by_cases a : x = u
      · have b : x*t ≠ u := fun e => step (e.trans a.symm)
        simp only [ite_eq_right b,ite_eq_left a,zero_add,r]
      by_cases b : x*t = u
      · simp only [ite_eq_left b,ite_eq_right a,div_one,add_zero,l]
      simp only [ite_eq_right b,ite_eq_right a,div_self nz,ite_eq_right nd.symm,add_zero]
    _ = _ := by
      have sw : (∑ x, if x*t = u then l else 0) = ∑ x, if x = u then l else 0 :=
        Equiv.sum_comp (Equiv.mulRight t) (fun x => if x = u then l else 0)
      rw [sum_add_distrib,sw]
      simp [l,r]

omit [Group G] in
theorem separate (ho : Odd k) (ha : IsRow k A) (eq : s.n = 716) :
    s.a ^ 105 ≠ 1 / s.a ^ 105 := by
  have e := disjoint ho (s.legal ha eq) (b := 1) (one_pow k) (by simpa using s.sep.1)
  simpa only [one_pow,div_one] using e

theorem one_hit (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (ha : IsRow k A)
    (eq : s.n = 716) (nt : t ≠ 1) : hits A t (s.a ^ 105) = 1 := by
  rw [s.outlier_hits h ho ha eq nt s.sep.1,ite_eq_left rfl,
    ite_eq_right (s.separate ho ha eq).symm]

theorem at_most_one (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (ha : IsRow k A)
    (eq : s.n = 716) (nt : t ≠ 1) (nd : d ≠ 1) : hits A t d ≤ 1 := by
  rw [s.outlier_hits h ho ha eq nt nd]
  have ne := s.separate ho ha eq
  split_ifs <;> first | omega | exact (ne (by grind)).elim

end Letters

end ConductorDescent.Interval.Small.EightSites
