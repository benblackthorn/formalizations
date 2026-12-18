module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.Small.SeptetThreeLabels
import ConductorDescent.SmallNorm.LagProduct

/-!
# The last count at the fifth power
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


private theorem powers (ap : ∀ x, (A x ^ 3) ^ 5 = 1) (bp : ∀ x, (B x ^ 3) ^ 5 = 1) (t : G) :
    ∀ z ∈ rowBag (correctedList A B t), (z ^ 3) ^ 5 = 1 :=
  Layer.powers (show Layer 5 3 A B from
    ⟨by decide, ap, bp, fun bad => ((by decide : ¬5 ∣ 3) bad).elim⟩) t

theorem fifth_large (hk : 0 < k) (l : IsRow k A) (r : IsRow k B)
    (ap : ∀ x, (A x ^ 3) ^ 5 = 1) (bp : ∀ x, (B x ^ 3) ^ 5 = 1)
    (lag : Lag k 5 (rowBag (correctedList A B t)))
    (many : 3 ≤ powerCount 5 1 (rowBag (correctedList A B t))) :
    12 ≤ powerCount 5 1 (rowBag (correctedList A B t)) := by
  obtain ⟨_, a, ha, b, hb, c, _, d, _, eq⟩ := lag
  rw [show 10 - 5 = 5 by decide] at eq
  have prod := lag_product hk l r t
  have lab := powers ap bp t
  have first := two_labels prod lab eq
  rw [eq] at lab prod many ⊢
  simp only [Multiset.prod_add, odd_cycle_product (by decide : Odd 3),
    odd_cycle_product (by decide : Odd 5), first, one_mul] at prod
  have iff : c ^ 5 = 1 ↔ d ^ 5 = 1 :=
    ⟨fun h => by simpa [h] using prod, fun h => by simpa [h] using prod⟩
  have ax := lab a (by simp [cycle_origin (by decide : Nat.Prime 3)])
  have bx := lab b (by simp [cycle_origin (by decide : Nat.Prime 3)])
  rw [pow_right_comm] at ax bx
  simp only [powerCount_add, count_full (by decide : Nat.Prime 5) (dvd_refl 5), iff,
    uniform_block hk (by decide) (by decide) ha ax (one_pow _),
    uniform_block hk (by decide) (by decide) hb bx (one_pow _)] at many ⊢
  split_ifs at many ⊢ <;> omega

theorem no_splits (ko : Odd k) (n : Fintype.card G = 7) (l : IsRow k A) (b : IsRow k B)
    (h : Pattern k 5 A B) (lay : Layer 5 (3 * r) A B) (u : Split k (3*r) A)
    (v : Split k (3*r) B) (off : Twelve (3*r) A B) (flip : Reflected r A B) : False := by
  obtain ⟨p,hp,q,hq,f,g,e⟩ := fifteen ko lay.2.1 u off flip
  obtain ⟨c,hc,d,hd,i,j,w⟩ := fifteen ko lay.2.2.1 v off.symm flip.symm
  obtain ⟨ap,x⟩ := triangle_row ko.pos n hp hq f g e
  obtain ⟨bp,y⟩ := triangle_row ko.pos n hc hd i j w
  have few (t : G) (ne : t ≠ 1) : powerCount 5 1 (rowBag (correctedList A B t)) ≤ 2 := by
    by_contra! many
    have z := fifth_large ko.pos l b ap bp (h t ne) many
    have left := triangle_bound ko.pos n l hp
      (by rw [e]; exact (Multiset.le_add_right ..).trans (Multiset.le_add_left ..)) ne
    have right := triangle_bound ko.pos n b hc
      (by rw [w]; exact (Multiset.le_add_right ..).trans (Multiset.le_add_left ..)) ne
    rw [corrected_count] at z many
    omega
  have := agreements_limit ko.pos l b 5 few
  omega

end ConductorDescent.Interval.Small.Septet
