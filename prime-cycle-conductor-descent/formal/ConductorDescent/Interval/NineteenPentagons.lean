module

public import ConductorDescent.Interval.NineteenLastSeven
import ConductorDescent.Interval.SignedRows
import ConductorDescent.Interval.ShortRows
import ConductorDescent.SmallNorm.FifthShortage
import ConductorDescent.SmallNorm.Nineteen
import ConductorDescent.Interval.PowerImages

/-!
# Both completed rows are four pentagons

If an eleven-block is paired with a row of pentagons the last
possible lag would have only six changes. Its seven-block already
requires seven. The signed row classification now leaves four
pentagons on each side for an arbitrary group of order nineteen.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

omit [Group G] in
theorem short_labels (P : Division k q s A) (cop : q.Coprime m) :
    P.S.card ≤ (powerImage m (rowBag A)).card := by
  apply card_le_card_of_injOn (fun x => A x ^ m)
  · exact fun x _ => row_power_mem _ _ _
  intro x hx y hy h
  exact P.short.1 hx hy (equal_powers cop P.form.left.pos (P.short.2 x hx y hy) h)

theorem seven_eleven (h : Pair k A B) (P : Division k 7 11 A)
    (row : IsRow 55 B) (ne : t ≠ 1) (pack : Packing k (rowBag (correctedList A B t)) L)
    (many : 2 ≤ L.count 11)
    (base : ∀ z ∈ roots k, cycleBag 11 z ≤ rowBag (correctedList A B t) → z ^ 55 = 1) :
    False := by
  obtain ⟨len,choices⟩ := (h.forty pack).two_elevens many
  rcases choices with thirteen | ⟨num,total⟩
  · have big : IsRow 385 B := fun x => show B x ^ (55 * 7) = 1 by
      rw [pow_mul, show B x ^ 55 = 1 from row _, one_pow]
    exact absurd (small_outside h P (by decide) (by decide) big pack thirteen) (by decide)
  have bound := last_seven h pack len num total base
  rw [corrected_count, flat_products (by decide) row, h.size] at bound
  have distinct := short_labels P (by decide : Nat.Coprime 7 55)
  have := (P.sites.2.2.2.1 rfl).2
  have := lag_count_le h.odd.pos h.row (by rw [h.size]; decide) ne (m := 55) (by omega)
  have := h.size
  omega

theorem one_mixed (h : Pair k A B) (P : Division k q s A) (j : Pentagons k B) : False := by
  obtain ⟨row,t,ne,L,pack,num,base⟩ := P.constrained h j
  rcases P.shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact negative_thirteen h P row pack num
  · exact positive_thirteen h P row pack
  exact seven_eleven h P row ne pack num base

theorem signed (h : Pair k A B) (a : rowSum A = -1 ∨ rowSum A = 1)
    (b : rowSum B = -1 ∨ rowSum B = 1) : Pentagons k A ∧ Pentagons k B := by
  rcases h.shape a with j | ⟨q,s,shape,form⟩
  · rcases h.swap.shape b with u | ⟨p,r,shape,form⟩
    · exact ⟨j,u⟩
    obtain ⟨Q⟩ := h.swap.divide shape form
    exact (one_mixed h.swap Q j).elim
  obtain ⟨P⟩ := h.divide shape form
  rcases h.swap.shape b with j | ⟨p,r,types,other⟩
  · exact (one_mixed h P j).elim
  obtain ⟨Q⟩ := h.swap.divide types other
  exact (two_mixed h P Q).elim

/-- At order nineteen and least prime five, existence of a pair implies
existence of one with four pentagons in each completed row. -/
theorem reduce (ko : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 19)
    (exists_pair : (legendrePairs k G).Nonempty) :
    ∃ A B : G → ℂ, Pair k A B ∧ Pentagons k A ∧ Pentagons k B := by
  obtain ⟨⟨A,B⟩,pair⟩ := exists_pair
  obtain ⟨a,_,b,_,good,l,u⟩ := signed_pair ko pair
    (five_at_19 ko least size pair) (five_at_19 ko least size (swap_pair pair))
  have h : Pair k (phase a A) (phase b B) := ⟨ko,least,size,good⟩
  exact ⟨_,_,h,signed h l u⟩

end ConductorDescent.Interval.Nineteen
