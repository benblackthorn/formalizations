module

public import ConductorDescent.Support.Nineteen.EdgeCounts
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Interval.NineteenCancel
import ConductorDescent.Interval.NineteenFullCuts
import ConductorDescent.Interval.NineteenInternal
import ConductorDescent.Interval.BlockCrossings

/-!
# An isolated edge meets the marked block
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Interval.Nineteen (Pair full_cuts cancel_four cut_cap)
open ConductorDescent.Interval
open Finset

variable {k q : ℕ} {A B : Row} {R : Lags} {H : Display A B} {b : Bool} {i j : Fin 4}
variable (pair : Pair k A B) (lags : InverseLags k A B R) (long : LongPrime R q)
include pair lags long

theorem Single.mark (h : Single H R q (b,i,j)) :
    ((H.e b).symm none).1 = i ∨ ((H.e b).symm none).1 = j := by
  let D := H.physical pair
  have eq : D.mark b = i ∨ D.mark b = j := by
    by_contra! bad
    have diff := (Interval.Nineteen.in_arcs _ _ _).mp h.1
    apply full_cuts pair.size (D.disjoint b diff)
      (by rw [D.width,ite_eq_right bad.1]) (by rw [D.width,ite_eq_right bad.2])
    intro t
    rw [← H.crossing pair,← H.crossing pair,h.count pair lags long,
      h.count pair lags long,lags.count_inverse]
    omega
  rwa [H.at_mark pair] at eq

theorem Single.no_fives (h : Single H R q (b,i,j)) (t : Time) :
    pentagonsAt (R t) (label H (b,i,j)) = 0 := by
  let D := H.physical pair
  have low : crossings H (b,i,j) t ≤ 4 := by
    rw [H.crossing pair]
    rcases h.mark pair lags long with left | right
    · have size : (D.block b i).card = 4 := by rw [D.width,H.at_mark,ite_eq_left left]
      let : DecidableEq Time := fun x y => Classical.propDecidable (x = y)
      exact (card_filter_le _ _).trans_eq size
    have size : (D.block b j).card = 4 := by rw [D.width,H.at_mark,ite_eq_left right]
    exact (cut_cap _ _ _).trans_eq size
  rw [h.count pair lags long] at low
  omega

theorem Single.target {x : Fin 4} (h : Single H R q (b,i,j)) (g : Single H R q (b,i,x))
    (mark : ((H.e b).symm none).1 = i) : j = x := by
  let D := H.physical pair
  have small : (D.block b i).card = 4 := by rw [D.width,H.at_mark,ite_eq_left mark]
  have same : D.block b j = D.block b x := by
    apply cancel_four pair.size small
    intro t
    rw [← H.crossing pair,← H.crossing pair,h.count pair lags long,
      g.count pair lags long,h.no_fives pair lags long,g.no_fives pair lags long]
  by_contra diff
  have pos : 0 < (D.block b j).card := by rw [D.width]; split <;> decide
  obtain ⟨y,hy⟩ := card_pos.mp pos
  exact disjoint_left.mp (D.disjoint b diff) hy (same ▸ hy)

theorem single_cap (H : Display A B) : (singleClasses H R q).card ≤ 2 := by
  let m := fun b => ((H.e b).symm none).1
  let C (b : Bool) (j : Fin 4) : Finset ℂ :=
    {label H (b,m b,j),star (label H (b,m b,j))}
  have pick (S) (hS : S ∈ singleClasses H R q) :
      ∃ b j, Single H R q (b,m b,j) ∧ C b j = S := by
    obtain ⟨⟨b,i,j⟩,ok,rfl⟩ := mem_image.mp hS
    have h := (mem_filter.mp ok).2
    rcases h.mark pair lags long with left | right
    · change m b = i at left
      subst i
      exact ⟨b,j,h,rfl⟩
    change m b = j at right
    subst j
    refine ⟨b,i,h.reverse,?_⟩
    unfold C
    rw [H.reverse_label b (m b) i,star_star]
    exact pair_comm _ _
  choose! row target valid same using pick
  have bound : (singleClasses H R q).card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn row (fun _ _ => mem_univ _)
    intro S hS T hT e
    have u := valid S hS
    have v := valid T hT
    rw [e] at u
    have eq := u.target pair lags long v rfl
    change S = T
    rw [← same S hS,← same T hT,e,eq]
  exact bound.trans_eq (by decide)

end Order19

/-- The exact count in (24.2) and its consequences. Each qualifying edge meets
the marked block, and at most two inverse classes qualify for the same q. -/
theorem single_edge_counts_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ (H : Display A B) (R : Lags), InverseLags k A B R → ∀ q, LongPrime R q →
      (∀ t, number q (R t⁻¹) = number q (R t)) ∧
      (∀ e, Single H R q e →
        (∀ t, crossings H e t = number q (R t) + 5 * pentagonsAt (R t) (label H e)) ∧
        (((H.e e.1).symm none).1 = e.2.1 ∨ ((H.e e.1).symm none).1 = e.2.2) ∧
        ∀ t, pentagonsAt (R t) (label H e) = 0) ∧
      (singleClasses H R q).card ≤ 2 := by
  intro k ho least A B h H R lags q long
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,h⟩
  refine ⟨lags.count_inverse q,?_,single_cap pair lags long H⟩
  rintro ⟨b,i,j⟩ single
  exact ⟨single.count pair lags long,single.mark pair lags long,
    single.no_fives pair lags long⟩

theorem single_edge_counts_at_nineteen_statement : SingleEdgeCountsAtNineteen :=
  single_edge_counts_at_nineteen

end ConductorDescent.Statements
