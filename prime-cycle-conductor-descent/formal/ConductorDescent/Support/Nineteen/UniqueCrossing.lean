module

public import ConductorDescent.Support.Nineteen.LongLabels
public import ConductorDescent.Interval.NineteenBlocks
import ConductorDescent.Interval.BlockCrossings
import ConductorDescent.Interval.LagCounts
import ConductorDescent.SmallNorm.EdgeRatios

/-!
# An isolated label counts crossings with multiplicity
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Interval.Nineteen (Pair)
open ConductorDescent.Interval

variable {k q : ℕ} {A B : Row} {R : Lags} {t : Time} {H : Display A B} {e : Edge}

theorem InverseLags.count_inverse (lags : InverseLags k A B R) (q : ℕ) (t : Time) :
    number q (R t⁻¹) = number q (R t) := by
  have eq := (lags.2.2 t).map Prod.fst
  simp only [List.map_map,Function.comp_def] at eq
  exact eq.count_eq q

theorem Display.reverse_label (H : Display A B) (b : Bool) (i j : Fin 4) :
    label H (b,j,i) = star (label H (b,i,j)) := by
  simp [label,star_mul]

theorem Single.reverse {b : Bool} {i j : Fin 4} (h : Single H R q (b,i,j)) :
    Single H R q (b,j,i) := by
  obtain ⟨edge,ne,pow,alone,miss⟩ := h
  have diff := (Interval.Nineteen.in_arcs b i j).mp edge
  refine ⟨(Interval.Nineteen.in_arcs _ _ _).mpr diff.symm,?_,?_,?_,?_⟩
  · rw [H.reverse_label]
    intro e
    exact ne (by rw [← star_star (label H (b,i,j)),e,star_one])
  · rw [H.reverse_label,← star_pow,pow,star_one]
  · rintro ⟨d,x,y⟩ hf eq
    have rev : label H (d,y,x) = label H (b,i,j) := by
      rw [H.reverse_label,eq,H.reverse_label,star_star]
    have diff' := (Interval.Nineteen.in_arcs d x y).mp hf
    have same := alone (d,y,x) ((Interval.Nineteen.in_arcs _ _ _).mpr diff'.symm) rev
    cases same
    rfl
  intro t c mem hi eq w hw
  rw [H.reverse_label,star_star]
  exact (miss t c mem hi eq w hw).symm

theorem Display.at_mark (H : Display A B) (pair : Pair k A B) (b : Bool) :
    (H.physical pair).mark b = ((H.e b).symm none).1 := by cases b <;> rfl

theorem Display.crossing (H : Display A B) (pair : Pair k A B) (b : Bool)
    (i j : Fin 4) (t : Time) :
    crossings H (b,i,j) t =
      cuts ((H.physical pair).block b i) ((H.physical pair).block b j) t := by
  let : DecidableEq Time := fun a b => Classical.propDecidable (a = b)
  unfold crossings cuts
  congr 1
  ext x
  rw [Finset.mem_filter,Finset.mem_filter]
  cases b <;>
    simp [Interval.Nineteen.Display.block,Interval.Nineteen.Quartet.here,
      physical,Interval.Nineteen.Quartet.site]

private theorem precise_label {b : Bool} {i j : Fin 4}
    (D : Interval.Nineteen.Display k A B) (ne : D.ratio (b,i,j) ≠ 1)
    (alone : ∀ e ∈ edges, D.ratio e = D.ratio (b,i,j) → e = (b,i,j))
    (d : Bool) (x y : Fin 4) :
    D.colour d x / D.colour d y = D.ratio (b,i,j) ↔ d = b ∧ x = i ∧ y = j := by
  constructor
  · intro val
    have diff : x ≠ y := by
      intro eq
      rw [eq,div_self (D.nz _ _)] at val
      exact ne val.symm
    have lone := alone (d,x,y) ((Interval.Nineteen.in_arcs _ _ _).mpr diff) val
    simpa only [Prod.mk.injEq] using lone
  rintro ⟨rfl,rfl,rfl⟩
  rfl

private theorem unique_count {b : Bool} {i j : Fin 4}
    (D : Interval.Nineteen.Display k A B) (ne : D.ratio (b,i,j) ≠ 1)
    (alone : ∀ e ∈ edges, D.ratio e = D.ratio (b,i,j) → e = (b,i,j)) (t : Time) :
    powerCount 5 (D.ratio (b,i,j)) (rowBag (correctedList A B t)) =
      cuts (D.block b i) (D.block b j) t := by
  have left (x y : Fin 4) :
      D.left.label x / D.left.label y = D.ratio (b,i,j) ↔ false = b ∧ x = i ∧ y = j :=
    precise_label D ne alone false x y
  have right (x y : Fin 4) :
      D.right.label x / D.right.label y = D.ratio (b,i,j) ↔ true = b ∧ x = i ∧ y = j :=
    precise_label D ne alone true x y
  rw [SmallNorm.away_count ne,products,products,powerCount_row,powerCount_row,cuts]
  simp only [D.left.ratio,D.right.ratio,left,right]
  cases b <;>
    simp [Interval.Nineteen.Display.block,Interval.Nineteen.Quartet.places,
      Finset.filter_filter,Finset.card_filter,-Finset.sum_boole]

theorem Single.power_count (h : Single H R q e) (pair : Pair k A B) (t : Time) :
    powerCount 5 (label H e) (rowBag (correctedList A B t)) = crossings H e t := by
  rcases e with ⟨b,i,j⟩
  rw [H.crossing pair,← H.ratio pair]
  apply unique_count
  · rw [H.ratio]
    exact h.2.1
  intro d hd eq
  rw [H.ratio,H.ratio] at eq
  exact h.2.2.2.1 d hd eq

end Order19

end ConductorDescent.Statements
