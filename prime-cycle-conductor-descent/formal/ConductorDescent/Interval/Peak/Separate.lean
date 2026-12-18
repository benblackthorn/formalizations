module

public import ConductorDescent.Interval.Peak.Square
import ConductorDescent.Interval.CrossTotals

/-!
# Distinct lag rows force small overlaps
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

/-- If the shifted lag has no matches, each match at g leaves S under translation by t. -/
theorem cuts_le_cross_of_eq_zero {S T : Finset G} {g t : G} (zero : cuts S T (t⁻¹*g) = 0) :
    cuts S T g ≤ cross S t := by
  apply card_le_card
  intro x hx
  obtain ⟨h,m⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨h,mem_compl.mpr fun bad => ?_⟩
  have pos : 0 < cuts S T (t⁻¹*g) :=
    card_pos.mpr ⟨x*t,mem_filter.mpr ⟨bad,by simpa [← mul_assoc] using m⟩⟩
  omega

namespace Full

variable {X Y : Side p G} {K : Finset G}

/-- A right translate of the support must lose a lag. Reading its
inverse in the other orientation gives a crossing in X. -/
theorem low (n : Fintype.card G = 4*p-1) (b : Binary Y X K) {t : G} (nt : t ≠ 1) :
    X.entry X t ≤ p := by
  have cop : K.card.Coprime (Fintype.card G) := b.mass.symm ▸ (end_coprime n).2
  obtain ⟨g,hg⟩ := card_pos.mp (cross_pos cop nt)
  obtain ⟨m,o⟩ := mem_filter.mp hg
  have yes := b.value g
  rw [ite_eq_left m,← Side.inv] at yes
  have no := b.value (g*t)
  rw [ite_eq_right (mem_compl.mp o),← Side.inv,mul_inv_rev] at no
  unfold Side.entry at no yes ⊢
  have l := cuts_le_cross_of_eq_zero (S := X.a) (T := Y.a) (t := t) (g := g⁻¹) (by omega)
  have r := cuts_le_cross_of_eq_zero (S := X.b) (T := Y.b) (t := t) (g := g⁻¹) (by omega)
  have f := cross_add_overlap X.a t
  have k := cross_add_overlap X.b t
  rw [X.first] at f
  rw [X.second] at k
  omega

/-- Both orientations of the rectangles have binary support and
the two self-overlaps are bounded off the identity. -/
theorem overlap_bounds (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (dv : ∀ t, p ∣ X.entry Y t) :
    (∀ t, X.entry Y t = 0 ∨ X.entry Y t = p) ∧
    (∀ t, t ≠ 1 → X.entry X t ≤ p) ∧ (∀ t, t ≠ 1 → Y.entry Y t ≤ p) := by
  obtain ⟨K,c⟩ := binary lo n dv
  have rev (t : G) : p ∣ Y.entry X t := by rw [← Side.inv]; exact dv _
  obtain ⟨L,g⟩ := binary lo n rev
  refine ⟨fun t => ?_,fun _ => low n g,fun _ => low n c⟩
  rw [c.value t]
  split <;> simp

end Full

end ConductorDescent.Interval.Peak
