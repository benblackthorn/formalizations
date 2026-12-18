module

public import ConductorDescent.Interval.SignedOutside

/-!
# A rectangle of products from two different blocks

An excluded fifth power removes at most one column. An excluded
seventh power removes at most one row. The two restrictions can
be imposed independently.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}
  {L : Layout k A} {i j : Fin 3}

/-- An edge from a block of length five to one of length seven. -/
structure Panel (L : Layout k A) where
  /-- Index of the source block of length five. -/
  i : Fin 3
  /-- Index of the target block of length seven. -/
  j : Fin 3
  five : sizes L.p L.q i = 5
  seven : sizes L.p L.q j = 7

theorem Layout.pair_size (L : Layout k A) (ne : i ≠ j) :
    sizes L.p L.q i + sizes L.p L.q j + L.s ≤ (L.block i).card + (L.block j).card + 1 := by
  have h := L.shape
  have e := L.total
  have w (j) : (L.block j).card ≤ sizes L.p L.q j := L.width j
  have a := w 0
  have b := w 1
  have c := w 2
  change (L.block 0).card ≤ L.p at a
  change (L.block 1).card ≤ L.p at b
  change (L.block 2).card ≤ L.q at c
  unfold Shape at h
  fin_cases i <;> fin_cases j <;> (first | exact (ne rfl).elim | (norm_num [sizes]; omega))

namespace Panel

variable (P : Panel L)

/-- The common thirty-fifth power of all the products. -/
@[expose]
noncomputable def step : ℂ := L.label P.i ^ 35 / L.label P.j ^ 35

theorem diff : sizes L.p L.q P.i ≠ sizes L.p L.q P.j := by rw [P.five,P.seven]; decide

theorem ne : P.i ≠ P.j := fun eq => P.diff (congrArg _ eq)

theorem good (hk : 0 < k) (least : 5 = k.minFac) (nz : P.step ≠ 1) :
    NontrivialRatio P.step := by
  apply nontrivial_ratio hk least _ nz
  rw [step,div_eq_mul_inv,← star_eq_inv hk.ne' (letter_pow (L.letter P.j))]
  exact letter_product_star (letter_pow (L.letter _)) (letter_pow (L.letter _))

theorem projected (hk : 0 < k) {x y : G} (hx : x ∈ L.block P.i) (hy : y ∈ L.block P.j) :
    (A x * star (A y)) ^ 35 = P.step := by
  rw [star_eq_inv hk.ne' (L.row y),← div_eq_mul_inv,div_pow,L.projected (L.inside.mp hx),
    L.projected (L.inside.mp hy),step]

omit [Fintype G] in
private theorem prune (S : Finset G) (f : G → ℂ) (D : Finset ℂ) (inj : Set.InjOn f S) :
    ∃ U : Finset G, U ⊆ S ∧ S.card ≤ U.card + D.card ∧ ∀ x ∈ U, f x ∉ D := by
  let U := S.filter fun x => f x ∉ D
  refine ⟨U,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have small : (S.filter fun x => f x ∈ D).card ≤ D.card := by
    apply card_le_card_of_injOn f
    · exact fun _ h => (mem_filter.mp h).2
    exact inj.mono (filter_subset _ _)
  have := card_filter_add_card_filter_not (s := S) (fun x => f x ∈ D)
  unfold U
  omega

theorem trim (hk : 0 < k) (D E : Finset ℂ) :
    ∃ X Y, X ⊆ L.block P.i ∧ Y ⊆ L.block P.j ∧
      (L.block P.i).card ≤ X.card + E.card ∧ (L.block P.j).card ≤ Y.card + D.card ∧
      ∀ x ∈ X, ∀ y ∈ Y, (A x * star (A y)) ^ 5 ∉ D ∧ (A x * star (A y)) ^ 7 ∉ E := by
  have first : PrimeBlock A 5 (L.block P.i) := P.five ▸ L.distinct P.i
  have last : PrimeBlock A 7 (L.block P.j) := P.seven ▸ L.distinct P.j
  have inj : Set.InjOn (fun x => A x ^ 7 / L.label P.j ^ 7) (L.block P.i) := by
    intro x hx y hy eq
    exact first.inj x hx y hy (determined_by_powers (letter_ne_zero hk.ne' (L.row y))
      (by decide : Nat.Coprime 5 7) (first.same x hx y hy)
      ((div_left_inj₀ (pow_ne_zero 7 (L.nz hk P.j))).mp eq))
  have inv : Set.InjOn (fun x => L.label P.i ^ 5 / A x ^ 5) (L.block P.j) := by
    intro x hx y hy eq
    have same := congrArg Inv.inv eq
    simp only [inv_div] at same
    exact last.inj x hx y hy (determined_by_powers (letter_ne_zero hk.ne' (L.row y))
      (by decide : Nat.Coprime 7 5) (last.same x hx y hy)
      ((div_left_inj₀ (pow_ne_zero 5 (L.nz hk P.i))).mp same))
  obtain ⟨X,xs,xsize,xf⟩ := prune _ _ E inj
  obtain ⟨Y,ys,ysize,yf⟩ := prune _ _ D inv
  refine ⟨X,Y,xs,ys,xsize,ysize,fun x hx y hy => ?_⟩
  have ex := L.fixed _ _ (L.inside.mp (xs hx))
  have ey := L.fixed _ _ (L.inside.mp (ys hy))
  rw [P.five] at ex
  rw [P.seven] at ey
  rw [star_eq_inv hk.ne' (L.row y),← div_eq_mul_inv,div_pow,div_pow,ex,ey]
  exact ⟨yf y hy,xf x hx⟩

end Panel

end ConductorDescent.Interval.SignedEven
