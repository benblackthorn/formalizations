module

public import ConductorDescent.Interval.SignedBeamCover

/-!
# A missing cell after raising to an outside prime power

On each of the two coordinates that power remains injective.
A row avoiding all the seventh lines and a column avoiding all
the fifth lines therefore meet in a cell of the mixed rectangle.
-/

public section

namespace ConductorDescent.Interval.SignedEven.Panel

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {h : ℂ}

omit [Fintype G] in
private theorem escape (S : Finset G) (f : G → ℂ) (D : Finset ℂ)
    (low : D.card < S.card) (inj : Set.InjOn f S) : ∃ x ∈ S, f x ∉ D := by
  by_contra! bad
  exact low.not_ge (card_le_card_of_injOn f bad inj)

theorem avoid (P : Panel L) (R : Layout k B) (hk : 0 < k) (rp : r.Prime)
    (big : 11 ≤ r) (good : NontrivialRatio h) :
    ∃ x ∈ L.block P.i, ∃ y ∈ L.block P.j,
      ((A x * star (A y)) ^ 5) ^ r ∉ (beams L R 5 h).image (· ^ r) ∧
      ((A x * star (A y)) ^ 7) ^ r ∉ (beams L R 7 h).image (· ^ r) := by
  have first : PrimeBlock A 5 (L.block P.i) := P.five ▸ L.distinct P.i
  have last : PrimeBlock A 7 (L.block P.j) := P.seven ▸ L.distinct P.j
  obtain ⟨a,b⟩ := P.space R hk good
  have cop : Nat.Coprime 5 (7*r) := (by decide : Nat.Coprime 5 7).mul_right
    ((Nat.coprime_primes (by decide) rp).mpr (by omega))
  have cop' : Nat.Coprime 7 (5*r) := (by decide : Nat.Coprime 7 5).mul_right
    ((Nat.coprime_primes (by decide) rp).mpr (by omega))
  have left : Set.InjOn (fun x => (A x ^ 7 / L.label P.j ^ 7) ^ r) (L.block P.i) := by
    intro x hx y hy eq
    change (A x ^ 7 / L.label P.j ^ 7) ^ r = (A y ^ 7 / L.label P.j ^ 7) ^ r at eq
    rw [div_pow,div_pow,← pow_mul,← pow_mul,← pow_mul] at eq
    exact first.inj x hx y hy (determined_by_powers (letter_ne_zero hk.ne' (L.row y))
      cop (first.same x hx y hy) ((div_left_inj₀ (pow_ne_zero (7*r) (L.nz hk P.j))).mp eq))
  have right : Set.InjOn (fun x => (L.label P.i ^ 5 / A x ^ 5) ^ r) (L.block P.j) := by
    intro x hx y hy eq
    change (L.label P.i ^ 5 / A x ^ 5) ^ r = (L.label P.i ^ 5 / A y ^ 5) ^ r at eq
    rw [div_pow,div_pow,← pow_mul,← pow_mul,← pow_mul] at eq
    have same := congrArg Inv.inv eq
    simp only [inv_div] at same
    exact last.inj x hx y hy (determined_by_powers (letter_ne_zero hk.ne' (L.row y))
      cop' (last.same x hx y hy) ((div_left_inj₀ (pow_ne_zero (5*r) (L.nz hk P.i))).mp same))
  obtain ⟨x,hx,u⟩ := escape _ _ ((beams L R 7 h).image (· ^ r)) (card_image_le.trans_lt b) left
  obtain ⟨y,hy,v⟩ := escape _ _ ((beams L R 5 h).image (· ^ r)) (card_image_le.trans_lt a) right
  have ex := L.fixed _ _ (L.inside.mp hx)
  have ey := L.fixed _ _ (L.inside.mp hy)
  rw [P.five] at ex
  rw [P.seven] at ey
  refine ⟨x,hx,y,hy,?_⟩
  rw [star_eq_inv hk.ne' (L.row y),← div_eq_mul_inv,div_pow _ _ 5,div_pow _ _ 7,ex,ey]
  exact ⟨v,u⟩

end ConductorDescent.Interval.SignedEven.Panel
