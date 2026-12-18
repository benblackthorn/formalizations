module

public import ConductorDescent.Interval.NineteenConservation
import ConductorDescent.Interval.NineteenBlocks
import ConductorDescent.SmallNorm.PrimeChanges

/-!
# One mixed lag confines both rows to the thirty-fifth roots

Every product at such a lag has trivial thirty-fifth power.
The label at a site of the marked block is one, and this
single lag generates the time group.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B} {J : Layout k A B}

/-- Some nonidentity shift admits a splitting with exactly one pentagon.
For a Layout the other cycles must then be five heptagons. -/
@[expose]
def MixedLag (k : ℕ) (A B : G → ℂ) : Prop :=
  ∃ (t : G) (L : List ℕ), t ≠ 1 ∧ Packing k (rowBag (correctedList A B t)) L ∧ L.count 5 = 1

private theorem confined (n : Fintype.card G = 19) (ne : t ≠ 1) (V : Quartet k A)
    (high : Fintype.card G ≤ powerCount 35 1 (products t A)) : IsRow 35 A := by
  have many : 0 < (V.places (V.site none)).card := by rw [V.width n,ite_eq_left rfl]; decide
  obtain ⟨x,hx⟩ := card_pos.mp many
  have one : A x ^ 35 = 1 := by
    rw [show 35 = 5 * 7 from rfl, pow_mul,V.row_label,V.here.mp hx,V.marked,one_pow]
  have prime : (Fintype.card G).Prime := by rw [n]; decide
  have same := full_matches (Nat.pos_of_ne_zero V.hk) V.row high
  have fixed : Confined 35 A := by
    by_contra bad
    obtain ⟨y,left,right⟩ := outgoing prime ne bad (row_power_mem A 35 x)
    exact right ((same y).symm.trans left)
  exact fun y => (fixed y x).trans one

theorem Layout.confines (J : Layout k A B) (mixed : MixedLag k A B) :
    IsRow 35 A ∧ IsRow 35 B := by
  obtain ⟨t,L,ne,pack,one⟩ := mixed
  have all := (J.mixed ne pack one).1
  rw [corrected_count] at all
  have high (W : G → ℂ) : powerCount 35 1 (products t W) ≤ 19 :=
    (powerCount_le _ _ _).trans_eq ((card_rowBag _).trans J.pair.size)
  have := high A
  have := high B
  exact ⟨confined J.pair.size ne J.left (by rw [J.pair.size]; omega),
    confined J.pair.size ne J.right (by rw [J.pair.size]; omega)⟩

theorem corrected_full (a : IsRow 35 A) (b : IsRow 35 B) (n : Fintype.card G = 19) (t : G) :
    powerCount 35 1 (rowBag (correctedList A B t)) = 40 := by
  rw [corrected_count,power_matches (by decide : 0 < 35) a,power_matches (by decide) b]
  simp [show ∀ x, A x ^ 35 = 1 from a,show ∀ x, B x ^ 35 = 1 from b,n]

end ConductorDescent.Interval.Nineteen
