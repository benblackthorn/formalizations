module

public import ConductorDescent.Interval.Upper.SmallBin
public import ConductorDescent.Interval.TimeCuts

/-!
# Counting one isolated direction over all lags
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

variable [Group G] {i j : Fin 3} {t : G} {L : List ℕ}

theorem Alone.count (iso : Alone w v i j) (hk : k ≠ 0) (pair : (A, B) ∈ legendrePairs k G)
    (left : w.TwoPrimes) (right : v.TwoPrimes) (u : Located w) (y : Located v)
    (t : G) :
    powerCount 143 (w.tag i / w.tag j) (rowBag (correctedList A B t)) ≤
      cuts (u.sites i) (u.sites j) t + 4 := by
  let S := (u.sites i).filter fun x => x * t ∈ u.sites j
  let z := w.tag i / w.tag j
  have first : powerCount 143 z (products t A) ≤ S.card + 2 := by
    rw [Located.count]
    have hi := (card_union_le S (u.exceptional t)).trans (Nat.add_le_add_left
      (u.two_exceptions t) S.card)
    refine le_trans (card_le_card ?_) hi
    intro x hx
    by_cases ex : x ∈ u.exceptional t
    · exact mem_union_right _ ex
    obtain ⟨a, c, l, r⟩ := u.ordinary ex
    have eq := (u.direction hk pair.1 left l r).symm.trans (mem_filter.mp hx).2
    obtain ⟨rfl, rfl⟩ := iso.2.1 a c eq
    exact mem_union_left _ (mem_filter.mpr ⟨l, r⟩)
  have second : powerCount 143 z (products t B) ≤ 2 := by
    rw [Located.count]
    refine le_trans (card_le_card ?_) (y.two_exceptions t)
    intro x hx
    by_contra ex
    obtain ⟨a, c, l, r⟩ := y.ordinary ex
    exact iso.2.2 a c ((y.direction hk pair.2.1 right l r).symm.trans (mem_filter.mp hx).2)
  rw [Time.corrected_power, ite_eq_right (Ne.symm iso.1), zero_add]
  exact (Nat.add_le_add first second).trans (by rw [Nat.add_assoc]; exact le_rfl)

theorem cross_small (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 34 ∨ Fintype.card G = 36 ∨ Fintype.card G = 38)
    (left : w.TwoPrimes) (right : v.TwoPrimes) (u : Located w) (y : Located v)
    (iso : Alone w v i j) (diff : w.width i ≠ w.width j)
    (t : G) (ne : t ≠ 1) : cuts (u.sites i) (u.sites j) t ≤ 2 := by
  obtain ⟨L, pack, six⟩ := at_most_six b pair (by omega) t ne
  have hi := width_bound b pair left right u y pack
  have hk := b.hk.ne_zero
  have cut := pack.cross hk pair.1 (w.facts i).1 (w.facts j).1 diff
    (u.block hk i) (u.block hk j)
  have small := iso.count hk pair left right u y t
  have upper := at_most_two b n pack hi (z := w.tag i / w.tag j) (by omega)
  rw [Time.corrected_power] at upper
  have low := u.count_lower hk pair.1 left i j t
  omega

end ConductorDescent.Interval.Upper
