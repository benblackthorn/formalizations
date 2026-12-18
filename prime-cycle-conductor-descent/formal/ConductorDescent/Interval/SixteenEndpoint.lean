module

public import ConductorDescent.Interval.HighProjection
public import ConductorDescent.Interval.SignedEndpoint
import ConductorDescent.SmallNorm.Sixteen

/-!
# Conductor descent at sixteen with least prime five

When one row is negative, project to the fifth roots. With two
positive rows, project to the seventh roots. The single-cycle
alternative is common to orders sixteen and eighteen.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

theorem negative_positive (hk : 0 < k) (least : 5 = k.minFac) (n : Fintype.card G = 16)
    (l : Negative k 5 7 A) (u : Positive k 5 5 B) (neg : L.s = 0) (R : Layout k B)
    (tiles : Tiled k A B) : False := by
  have mix : L.p ≠ L.q := by have h := L.shape; unfold Shape at h; omega
  have lag := short_of_mixed L R hk least tiles (.inl mix)
  have base := lag.mixed_base hk least n neg R
  have left := l.base (.inl rfl) (L.confine_neg R hk least tiles neg)
  obtain ⟨_,dv,no,a,b⟩ := base.project hk n left R.row u (p := 5) (q := 7) (.inl rfl) rfl
  exact exclude_negative hk n (.inl l) (.inr u) lag (.inl l) dv no a b

theorem anchored_positive (hk : 0 < k) (n : Fintype.card G = 16)
    (l : Positive k 5 5 A) (u : Positive k 5 5 B)
    (lag : ShortLags k A B) (base : Based k A B) (left : IsRow 35 A) (right : IsRow k B) :
    False := by
  obtain ⟨_,dv,no,a,b⟩ := base.project hk n left right u (p := 7) (q := 5) (.inr rfl) rfl
  exact exclude_two_positive hk n l u lag dv no a b

theorem positive_positive (hk : 0 < k) (least : 5 = k.minFac) (n : Fintype.card G = 16)
    (l : Positive k 5 5 A) (u : Positive k 5 5 B)
    (x : L.s = 1) (y : R.s = 1) (tiles : Tiled k A B) : False := by
  have v := L.pentagons n x
  have d := R.pentagons n y
  have lag := short_of_pentagons hk least v d n tiles
  have base := lag.based hk least n v d
  rcases base.either hk least n v d with left | right
  · exact anchored_positive hk n l u lag base left R.row
  have rev := short_of_pentagons hk least d v n tiles.swap
  exact anchored_positive hk n u l rev base.swap right L.row

theorem exclude_sixteen (hk : 0 < k) (least : 5 = k.minFac) (n : Fintype.card G = 16)
    (left : IsRow k A) (right : IsRow k B) (l : Sixteen k A) (u : Sixteen k B)
    (tiles : Tiled k A B) : False := by
  obtain ⟨L,hL⟩ := l.place hk n left
  obtain ⟨R,hR⟩ := u.place hk n right
  rcases hL with ⟨x,a⟩ | ⟨x,a⟩ <;> rcases hR with ⟨y,b⟩ | ⟨y,b⟩
  · exact both_negative hk least n a b x y tiles
  · exact negative_positive hk least n a b x R tiles
  · exact negative_positive hk least n b a y L tiles.swap
  exact positive_positive hk least n a b x y tiles

/-- Conductor descent for every group of order sixteen at least prime five. -/
theorem at_sixteen (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 16) :
    (legendrePairs k G).Nonempty → Assembly.Result k 5 G :=
  finish ko least (.inl n) (five_at_16 ko least n) (Sixteen k)
    (sixteen n) (exclude_sixteen ko.pos least n)

end ConductorDescent.Interval.SignedEven
