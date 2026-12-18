module

public import ConductorDescent.Interval.NineteenHits

/-!
# Three vertices for a mixed row

Use two vertices for the ordinary blocks and a third for the
possible singleton. The third is empty in a negative row.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

namespace Division

variable (P : Division k q s A)

/-- The vertex of a site in the three-block description. -/
@[expose]
noncomputable def vertex (x : G) : Fin 3 :=
  if x ∈ P.T then 0 else if x ∈ P.S then 1 else 2

omit [Group G] in
theorem at_zero {x : G} : P.vertex x = 0 ↔ x ∈ P.T := by
  unfold vertex
  split_ifs <;> simp_all

omit [Group G] in
theorem at_one {x : G} : P.vertex x = 1 ↔ x ∈ P.S := by
  have : x ∈ P.S → x ∉ P.T := fun h => disjoint_left.mp P.dis h
  unfold vertex
  split_ifs <;> simp_all

omit [Group G] in
theorem at_two {x : G} : P.vertex x = 2 ↔ x ∈ P.U := by
  unfold vertex
  simp only [U, mem_compl, mem_union]
  split_ifs <;> simp_all

omit [Group G] in
theorem single {x y : G} (hx : x ∈ P.U) (hy : y ∈ P.U) : x = y :=
  card_le_one.mp P.sites.1 x hx y hy

omit [Group G] in
theorem at_vertex (dq : q ∣ m) (ds : s ∣ m) {x y : G}
    (eq : P.vertex x = P.vertex y) : A x ^ m = A y ^ m := by
  generalize h : P.vertex y = i at eq
  fin_cases i
  · exact powered ds (P.long.2 x (P.at_zero.mp eq) y (P.at_zero.mp h))
  · exact powered dq (P.short.2 x (P.at_one.mp eq) y (P.at_one.mp h))
  rw [P.single (P.at_two.mp eq) (P.at_two.mp h)]

omit [Group G] in
theorem labels (dq : q ∣ m) (ds : s ∣ m) :
    ∃ a : Fin 3 → ℂ, (∀ i, a i ≠ 0) ∧ ∀ x, A x ^ m = a (P.vertex x) ^ m := by
  have pick (i : Fin 3) : ∃ z : ℂ, z ≠ 0 ∧ ∀ x, P.vertex x = i → A x ^ m = z ^ m := by
    by_cases ok : ∃ x, P.vertex x = i
    · obtain ⟨x,rfl⟩ := ok
      exact ⟨A x, letter_ne_zero P.hk (P.row _), fun _ e => P.at_vertex dq ds e⟩
    push Not at ok
    exact ⟨1, one_ne_zero, fun y e => (ok y e).elim⟩
  choose a nz same using pick
  exact ⟨a,nz,fun x => same _ x rfl⟩

theorem vertex_unique (pp : p.Prime) {x y : G}
    (diff : P.vertex x ≠ P.vertex (x * t))
    (start : P.vertex x = P.vertex y) (stop : P.vertex (x * t) = P.vertex (y * t))
    (eq : (A x * star (A (x * t))) ^ p = (A y * star (A (y * t))) ^ p) : x = y := by
  by_cases l : P.vertex x = 2
  · exact P.single (P.at_two.mp l) (P.at_two.mp (start.symm.trans l))
  by_cases u : P.vertex (x * t) = 2
  · exact mul_right_cancel (P.single (P.at_two.mp u) (P.at_two.mp (stop.symm.trans u)))
  rcases show (P.vertex x = 0 ∧ P.vertex (x * t) = 1) ∨
      (P.vertex x = 1 ∧ P.vertex (x * t) = 0) by omega with ⟨a,b⟩ | ⟨a,b⟩
  · exact crossing_unique P.hk P.row pp P.form.right P.form.left P.ne.symm P.long P.short
      (P.at_zero.mp a) (P.at_one.mp b)
      (P.at_zero.mp (start.symm.trans a)) (P.at_one.mp (stop.symm.trans b)) eq
  exact crossing_unique P.hk P.row pp P.form.left P.form.right P.ne P.short P.long
    (P.at_one.mp a) (P.at_zero.mp b)
    (P.at_one.mp (start.symm.trans a)) (P.at_zero.mp (stop.symm.trans b)) eq

end Division

end ConductorDescent.Interval.Nineteen
