module

public import ConductorDescent.Interval.FifthOutside
import ConductorDescent.Interval.ListCycles

/-!
# Keeping both seven-cycles

There are exactly two heptagons at a short lag of weight 34. If
one row is negative there are too few singleton occurrences for
a heptagon outside the base coset modulo fifth roots.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

open Further.Range

/-- The two heptagons at a nonidentity lag, after locating the pentagons. -/
@[expose]
def Sevens (k : ℕ) (A B : G → ℂ) (t : G) : Prop :=
  ∃ z w S, Tile k A B t 7 z ∧ Tile k A B t 7 w ∧ Uniform k 5 S ∧
    rowBag (correctedList A B t) = cycleBag 7 z + cycleBag 7 w + S

/-- The fifth powers of both heptagons lie on the seventh axis. -/
@[expose]
def Based (k : ℕ) (A B : G → ℂ) : Prop :=
  ∀ t, t ≠ 1 → ∃ z w S, Tile k A B t 7 z ∧ Tile k A B t 7 w ∧ Uniform k 5 S ∧
    rowBag (correctedList A B t) = cycleBag 7 z + cycleBag 7 w + S ∧
      z ^ 35 = 1 ∧ w ^ 35 = 1

private theorem pair {X : Multiset ℂ} (h : Uniform k 7 X) (size : X.card = 14) :
    ∃ z w, 7 ∣ k ∧ z ∈ roots k ∧ w ∈ roots k ∧ X = cycleBag 7 z + cycleBag 7 w := by
  cases h with
  | nil => simp at size
  | @cons q z _ hd hz eq Y tail =>
    subst q
    rw [Multiset.card_add,card_cycleBag] at size
    rcases tail.at_most_one (p := 7) (by intro q _ _ e; exact e.ge) (by omega) with h | h
    · rw [h,Multiset.card_zero] at size
      omega
    obtain ⟨q,w,_,_,hw,e,hy⟩ := h
    exact ⟨z,w,hd,hz,hw,by rw [hy,e]⟩

theorem ShortLags.sevens (lag : ShortLags k A B) (n : Fintype.card G = 16)
    (ne : t ≠ 1) : Sevens k A B t := by
  have len : (rowBag (correctedList A B t)).card = 34 := by rw [corrected_length,n]
  obtain ⟨S,T,eq,s,h,size⟩ := (lag t ne).counts (.inl len)
  obtain ⟨z,w,hd,hz,hw,et⟩ := pair h (by omega)
  rw [et,add_comm] at eq
  exact ⟨z,w,S,⟨by decide,hd,hz,_,.cons 7 w (by decide) hd hw s.cycles,by rw [eq,add_assoc]⟩,
    ⟨by decide,hd,hw,_,.cons 7 z (by decide) hd hz s.cycles,by rw [eq,add_comm (cycleBag 7 z),
      add_assoc]⟩,s,eq⟩

theorem Tile.mixed_base (tile : Tile k A B t 7 z) (hk : 0 < k) (least : 5 = k.minFac)
    (n : Fintype.card G = 16) (neg : L.s = 0) (R : Layout k B) : z ^ 35 = 1 := by
  by_contra bad
  have good := nontrivial_ratio hk least (letter_pow tile.letter) bad
  have a := L.shape
  unfold Shape at a
  have mix : L.p ≠ L.q := by omega
  have size := line_sizes L R hk mix good
  have empty : (lines L R 35 7 (z ^ 35)).card = 0 := by omega
  have miss : z ^ 7 ∉ lines L R 35 7 (z ^ 35) := by simp [card_eq_zero.mp empty]
  have := tile.deficit hk (dvd_refl 35) (by decide) good miss
  have := tile.cost_le L R
  have := R.shape.one
  omega

theorem ShortLags.mixed_base (lag : ShortLags k A B) (hk : 0 < k) (least : 5 = k.minFac)
    (n : Fintype.card G = 16) (neg : L.s = 0) (R : Layout k B) : Based k A B := by
  intro t ne
  obtain ⟨z,w,S,left,right,s,e⟩ := lag.sevens n ne
  exact ⟨z,w,S,left,right,s,e,left.mixed_base hk least n neg R,
    right.mixed_base hk least n neg R⟩

end ConductorDescent.Interval.SignedEven
