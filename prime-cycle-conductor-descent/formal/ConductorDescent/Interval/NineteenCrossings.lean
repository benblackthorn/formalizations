module

public import ConductorDescent.Interval.NineteenProjection
import ConductorDescent.Interval.PowerImages

/-!
# Two projections that distinguish all directed crossings

When the exponent collapses the long block it can distinguish all
ends in the short block. A second choice reverses the roles.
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

theorem projected (B : G → ℂ) (t : G)
    (rule : (s ∣ m ∧ q.Coprime m) ∨ (q ∣ m ∧ s.Coprime m)) :
    cuts P.T P.S t ≤ (powerImage m (rowBag (correctedList A B t))).card := by
  let f := fun x => (A x * star (A (x * t))) ^ m
  apply card_le_card_of_injOn f
  · intro x _
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _
      (Multiset.mem_map.mpr ⟨.inl (some x), mem_univ_val _, rfl⟩))
  intro x hx y hy eq
  obtain ⟨tx,sx⟩ := mem_filter.mp hx
  obtain ⟨ty,sy⟩ := mem_filter.mp hy
  have a := P.long.2 _ tx _ ty
  have b := P.short.2 _ sx _ sy
  unfold f at eq
  rw [product_eq P.hk P.row, product_eq P.hk P.row] at eq
  rcases rule with ⟨d,cop⟩ | ⟨d,cop⟩
  · rw [powered d a] at eq
    have inv := congrArg Inv.inv eq
    rw [inv_div, inv_div] at inv
    have e := (div_left_inj₀ (pow_ne_zero m (letter_ne_zero P.hk (P.row y)))).mp inv
    exact mul_right_cancel (P.short.1 sx sy (equal_powers cop P.form.left.pos b e))
  rw [powered d b] at eq
  have e := (div_left_inj₀ (pow_ne_zero m (letter_ne_zero P.hk (P.row _)))).mp eq
  exact P.long.1 tx ty (equal_powers cop P.form.right.pos a e)

include P in
theorem no_eight (B : G → ℂ) (pack : Packing k (rowBag (correctedList A B t)) L)
    (len : L.length = 8) (fives : L.count 5 = 8) : False := by
  have only : ∀ r ∈ L, r = 5 := fun _ hr => all_five (fives.trans len.symm) hr
  rcases P.shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have top := projection_budget P.hk pack (by decide : 13 ∣ 65)
      (fun r hr => by rw [only r hr]; decide)
    rw [corrected_count] at top
    have := P.projected B t (m := 65) (.inl (by decide))
    have := (P.required (dvd_refl 13) t).1 rfl
    omega
  · have top := pack.power_le P.hk (m := 13) (fun r hr => by rw [only r hr]; decide) 1
    rw [corrected_count] at top
    have := P.many (dvd_refl 13) t
    have := P.sites.2.1 rfl
    omega
  have top := projection_budget P.hk pack (by decide : 11 ∣ 55)
    (fun r hr => by rw [only r hr]; decide)
  rw [corrected_count] at top
  have := P.projected B t (m := 55) (.inl (by decide))
  have := (P.required (dvd_refl 11) t).2 rfl
  omega

end Division

end ConductorDescent.Interval.Nineteen
