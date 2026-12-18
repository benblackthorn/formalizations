module

public import ConductorDescent.Interval.NineteenVertices
import ConductorDescent.Interval.PowerImages

/-!
# The five possible sources outside the long block

At a nonbase cycle, set aside the two directions involving the
singleton, the two crossings and the internal short-block products.
The last source is absent if the phase has incompatible order.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

private def source (i j : Fin 3) : ℕ :=
  if i = 2 then 0 else if j = 2 then 1 else if i = 0 then 2 else if j = 0 then 3 else 4

private theorem five_sources : ∀ i j, source i j < 5 ∧
    (i ≠ 1 ∨ j ≠ 1 → source i j < 4) := by decide

private theorem same_source : ∀ i j a b, i ≠ 0 ∨ j ≠ 0 → a ≠ 0 ∨ b ≠ 0 →
    source i j = source a b →
    (i = 2 ∧ a = 2) ∨ (j = 2 ∧ b = 2) ∨
      (i = a ∧ j = b ∧ (i ≠ j ∨ (i = 1 ∧ j = 1))) := by decide

namespace Division

variable (P : Division k q s A)

theorem internal_power {x : G} (hx : P.vertex x = 1) (hy : P.vertex (x * t) = 1) :
    (A x * star (A (x * t))) ^ q = 1 := by
  rw [product_eq P.hk P.row, P.short.2 _ (P.at_one.mp hx) _ (P.at_one.mp hy),
    div_self (pow_ne_zero _ (letter_ne_zero P.hk (P.row _)))]

include P in
private theorem source_cap (t : G) (pp : p.Prime) (out : p ≠ q)
    (ds : s ∣ m) (dp : p ∣ m) (ne : z ^ m ≠ 1)
    {c : ℕ} (four : 4 ≤ c) (fifth : (z ^ p) ^ q = 1 → 5 ≤ c) :
    (hits p z (products t A)).card ≤ c := by
  have no (x) (h : (A x * star (A (x * t))) ^ p = z ^ p) :
      P.vertex x ≠ 0 ∨ P.vertex (x * t) ≠ 0 := by
    by_contra! both
    have hit := powered dp h
    have same := powered ds (P.long.2 _ (P.at_zero.mp both.1) _ (P.at_zero.mp both.2))
    rw [product_eq P.hk P.row, same,
      div_self (pow_ne_zero _ (letter_ne_zero P.hk (P.row _)))] at hit
    exact ne hit.symm
  apply le_trans _ (card_range c).le
  apply hit_bound A t p z _ (fun x => source (P.vertex x) (P.vertex (x * t)))
  · intro x hx
    apply mem_range.mpr
    have b := five_sources (P.vertex x) (P.vertex (x * t))
    by_cases short : P.vertex x ≠ 1 ∨ P.vertex (x * t) ≠ 1
    · exact (b.2 short).trans_le four
    push Not at short
    exact b.1.trans_le (fifth (by
      rw [← hx, pow_right_comm, P.internal_power short.1 short.2, one_pow]))
  intro x y hx hy eq
  rcases same_source _ _ _ _ (no x hx) (no y hy) eq with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,or⟩
  · rw [P.single (P.at_two.mp a) (P.at_two.mp b)]
  · rw [mul_right_cancel (P.single (P.at_two.mp a) (P.at_two.mp b))]
  rcases or with diff | ⟨u,v⟩
  · rw [P.vertex_unique pp diff a b (hx.trans hy.symm)]
  exact equal_powers ((Nat.coprime_primes pp P.form.left).mpr out) pp.pos (hx.trans hy.symm)
    ((P.internal_power u v).trans (P.internal_power (a.symm.trans u) (b.symm.trans v)).symm)

include P in
theorem five_hits (t : G) (pp : p.Prime) (out : p ≠ q)
    (ds : s ∣ m) (dp : p ∣ m) (ne : z ^ m ≠ 1) :
    (hits p z (products t A)).card ≤ 5 :=
  P.source_cap t pp out ds dp ne (by decide) (fun _ => le_rfl)

end Division

end ConductorDescent.Interval.Nineteen
