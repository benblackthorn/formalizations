module

public import Cyc22SquareSixSpread
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open scoped BigOperators Classical

namespace Cyc22.Rect.Grading.Regular.Singleton.Panel

open Cyc22.Shared93 (Key)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Parade.Hub

/-- Five low choices modulo sign. The high choice is oriented. -/
@[expose] def radius (i : Fin 5) : Key := (i.val:Key)+1
/-- Positive residue representative obtained by adding one to the slot index. -/
@[expose] def shaft (j : Fin 10) : Key := (j.val:Key)+1

namespace InColors.Gallery

theorem straight (D : Finset Key) : spread 0 1 D=D := by
  simp [spread]

theorem compose (T : Finset Key) (x d h f : Key) :
    spread x d (spread h f T)=spread (x+d*h) (d*f) T := by
  unfold spread
  rw [Finset.image_image]
  have eq : (fun z : Key => x+d*(h+f*z))=(fun z : Key => x+d*h+d*f*z) := by
    funext z
    ring
  change Finset.image (fun z : Key => x+d*(h+f*z)) T=_
  rw [eq]

/-- Inverse affine image of a key set using the prescribed translation and slope. -/
@[expose] def unroll (h d : Key) (A : Finset Key) : Finset Key :=
  spread (-(d⁻¹*h)) d⁻¹ A

theorem expand_strip (h : Key) {d : Key} (n : d≠0) (A : Finset Key) :
    spread h d (unroll h d A)=A := by
  rw [unroll,compose,mul_neg,← mul_assoc,mul_inv_cancel₀ n,one_mul,add_neg_cancel,
    straight]

theorem small_equal {h d x y : Key} (n : d≠0) :
    h+d*x=h+d*y ↔ x=y := by
  constructor
  · intro k
    exact mul_left_cancel₀ n (add_left_cancel k)
  · rintro rfl
    rfl

theorem unroll_card (h : Key) {d : Key} (n : d≠0) (A : Finset Key) :
    (unroll h d A).card=A.card :=
  spread_card A _ (inv_ne_zero n)

namespace Harbor

/-- Sum of the residues in the short layer. -/
@[expose] def total (S : Finset Key) := ∑ t∈S,t

/-- Two distinguished positions together with the remaining subset. -/
structure Wing where
  /-- First distinguished position of a wing. -/
  a : Key
  /-- Second distinguished position of a wing. -/
  b : Key
  /-- Remaining subset of positions of a wing. -/
  rest : Finset Key

/-- Set obtained by adjoining both distinguished positions to the remainder. -/
@[expose] def Wing.full (A : Wing) := insert A.a (insert A.b A.rest)

/-- Set of three specified residue positions. -/
@[expose] def three (i j k : Key) : Finset Key := {i,j,k}

/-- Ordered triple of residue positions for a short layer. -/
structure Trine where
  /-- First coordinate of the short-layer trine. -/
  a : Key
  /-- Second coordinate of the short-layer trine. -/
  b : Key
  /-- Third coordinate of the short-layer trine. -/
  c : Key

/-- Wing with the third member of the trine as its remaining singleton. -/
@[expose] def smallWing (Y : Trine) : Wing := ⟨Y.a,Y.b,{Y.c}⟩

/-- Distinctness and cardinality-three check for a trine. -/
abbrev separates (Y : Trine) : Prop :=
  Y.a≠Y.b ∧ Y.a≠Y.c ∧ Y.b≠Y.c ∧ (smallWing Y).full.card=3

/-- Normalized progression given by zero, one and minus one. -/
@[expose] def ap : Trine := ⟨0,1,10⟩
/-- Second normalized triple with keys two, three and six. -/
@[expose] def skew : Trine := ⟨2,3,6⟩

theorem ap_chart : separates ap := by decide
theorem skew_chart : separates skew := by decide

/-- Choice between the progression and the second normalized triple. -/
@[expose] def anchor (b : Bool) : Trine := if b then skew else ap

theorem every_anchor (b : Bool) : separates (anchor b) := by
  cases b
  · exact ap_chart
  · exact skew_chart

theorem mass_shift (h : Key) {d : Key} (n : d≠0) (T : Finset Key) :
    total (spread h d T)=(T.card:Key)*h+d*total T := by
  unfold total spread
  rw [Finset.sum_image,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.mul_sum]
  intro x _ y _ e
  exact (small_equal n).mp e

theorem mass_back (h : Key) {d : Key} (n : d≠0) (A : Finset Key)
    (e : total A=(A.card:Key)*h) : total (unroll h d A)=0 := by
  have f := mass_shift h n (unroll h d A)
  rw [expand_strip h n,unroll_card h n,e] at f
  have k : d*total (unroll h d A)=0 :=
    add_left_cancel (f.symm.trans (add_zero _).symm)
  exact (mul_eq_zero.mp k).resolve_left n

theorem mass_center {T : Finset Key} (t : T.card=3) (s : total T=0)
    (m : Key) {d : Key} (n : d≠0) : total (spread m d T)=3*m := by
  rw [mass_shift m n,t,s,mul_zero,add_zero,show ((3:ℕ):Key)=3 by decide]

/-- Selection of the second triple after the first five choices. -/
@[expose] def shortMode (s : Fin 15) : Bool := decide (5≤s.val)

/-- Slope from the five restricted or ten unrestricted choices. -/
@[expose] def shortScale (s : Fin 15) : Key :=
  if h : s.val<5 then radius ⟨s.val,h⟩ else shaft ⟨s.val-5,by omega⟩

/-- Underlying three-key set of the selected normalized triple. -/
@[expose] def shortSpec (s : Fin 15) := (smallWing (anchor (shortMode s))).full
/-- Dilation and translation of the selected normalized triple. -/
@[expose] def shortSheet (m : Key) (s : Fin 15) := spread m (shortScale s) (shortSpec s)

theorem short_scale : ∀ s : Fin 15,shortScale s≠0 := by decide
theorem short_card : ∀ s : Fin 15,(shortSpec s).card=3 := by decide
theorem short_total : ∀ s : Fin 15,total (shortSpec s)=0 := by decide
theorem short_once : ∀ i j : Fin 15,shortSheet 0 i=shortSheet 0 j → i=j := by decide

theorem short_read {m n : Key} {s t : Fin 15}
    (e : shortSheet m s=shortSheet n t) : m=n ∧ s=t := by
  have a := mass_center (short_card s) (short_total s) m (short_scale s)
  have b := mass_center (short_card t) (short_total t) n (short_scale t)
  unfold shortSheet at e
  have mn := mul_left_cancel₀ (show (3:Key)≠0 by decide)
    (a.symm.trans ((congrArg total e).trans b))
  subst n
  refine ⟨rfl,short_once s t ?_⟩
  apply spread_inj m (show (1:Key)≠0 by decide)
  simp only [shortSheet,compose,mul_zero,add_zero,one_mul,e]

/-- Coverage test for a three-element set whose sum is zero. -/
def chooseShort (i j k : Key) : Bool :=
  let Y := three i j k
  if Y.card=3 ∧ total Y=0 then decide (∃ s : Fin 15,Y=shortSheet 0 s)
  else true

/-- All short-triple coverage tests with the first position fixed. -/
abbrev pilots (i : Key) := ∀ j k : Key,chooseShort i j k=true

theorem pilot_0 : pilots 0 := by unfold pilots; decide
theorem pilot_1 : pilots 1 := by unfold pilots; decide
theorem pilot_2 : pilots 2 := by unfold pilots; decide
theorem pilot_3 : pilots 3 := by unfold pilots; decide
theorem pilot_4 : pilots 4 := by unfold pilots; decide
theorem pilot_5 : pilots 5 := by unfold pilots; decide
theorem pilot_6 : pilots 6 := by unfold pilots; decide
theorem pilot_7 : pilots 7 := by unfold pilots; decide
theorem pilot_8 : pilots 8 := by unfold pilots; decide
theorem pilot_9 : pilots 9 := by unfold pilots; decide
theorem pilot_10 : pilots 10 := by unfold pilots; decide

theorem key_cases (i : Key) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 :=
  (show ∀ j : Key,
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 by
      decide) i

theorem all_pilots (i : Key) : pilots i := by
  rcases key_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pilot_0
  · exact pilot_1
  · exact pilot_2
  · exact pilot_3
  · exact pilot_4
  · exact pilot_5
  · exact pilot_6
  · exact pilot_7
  · exact pilot_8
  · exact pilot_9
  · exact pilot_10

theorem found_short {Y : Finset Key} (y : Y.card=3) (z : total Y=0) :
    ∃ s : Fin 15,Y=shortSheet 0 s := by
  obtain ⟨i,j,k,_,_,_,rfl⟩ := Finset.card_eq_three.mp y
  have h := all_pilots i j k
  change (if (three i j k).card=3 ∧ total (three i j k)=0 then
    decide (∃ s : Fin 15,three i j k=shortSheet 0 s) else true)=true at h
  have hyz : (three i j k).card=3 ∧ total (three i j k)=0 := ⟨y,z⟩
  rw [ite_eq_left hyz] at h
  exact of_decide_eq_true h

theorem short_address {Y : Finset Key} (y : Y.card=3) {m : Key}
    (p : total Y=(Y.card:Key)*m) : ∃ s : Fin 15,Y=shortSheet m s := by
  obtain ⟨s,h⟩ := found_short ((unroll_card m one_ne_zero Y).trans y)
    (mass_back m one_ne_zero Y p)
  have t := congrArg (spread m 1) h
  unfold shortSheet at t
  rw [expand_strip m one_ne_zero,compose,mul_zero,add_zero,one_mul] at t
  exact ⟨s,t⟩

end Harbor

end InColors.Gallery

end Parade.Hub

end Cyc22.Rect.Grading.Regular.Singleton.Panel
