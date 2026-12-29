module

public import Cyc22SquareTenAxis
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound

/-- Two parities, two keys and a slope digit indexing a width-ten configuration. -/
abbrev Address (t : Bool) := Bool × Bool × Frame.K × Frame.K × Fin (spanCount t)

/-- Chart encoded by the parity, translation and slope choices. -/
@[expose] noncomputable def write (t : Bool) (x : Address t) : Cell :=
  chart t x.1 x.2.1 (axis t x.2.2.2.1 x.2.2.2.2) x.2.2.1

theorem unique (t : Bool) : Function.Injective (write t) := by
  rintro ⟨r,k,u,a,i⟩ ⟨s,l,v,b,j⟩ e
  have er := congrArg Prod.fst e
  have ec := congrArg Prod.snd e
  obtain ⟨rs,ab,ij⟩ := row_unique (t := t) (r := r) (s := s)
    (a := a) (b := b) (i := i) (j := j) er
  obtain ⟨kl,uv⟩ := column_unique (k := k) (l := l) (u := u) (v := v) ec
  subst s; subst l; subst v; subst b; subst j
  rfl

/-- Reduction of the ten slope choices to five by reflection. -/
def halfStep (d : Fin 10) : Fin (spanCount false) :=
  ⟨if d.val < 5 then d.val else 9 - d.val,by
    change (if d.val < 5 then d.val else 9 - d.val) < 5
    split <;> omega⟩

/-- Affine data after folding opposite slopes in the smaller case. -/
def folded (t : Bool) (w : Frame.MapKey) : Frame.K × Fin (spanCount t) :=
  match t with
  | false => ((if w.2.val < 5 then w.1 else Frame.aff w 1),halfStep w.2)
  | true => (w.1,w.2)

/-- Reflection of a two-key minority changes the anchor, not just the slope. -/
theorem fold_rows (t : Bool) :
    ∀ w : Frame.MapKey, Frame.move (axis t (folded t w).1 (folded t w).2) (panel t) =
      Frame.move w (panel t) := by
  cases t
  · rintro ⟨a, b⟩
    fin_cases a <;> decide +revert
  · intro w
    rfl

theorem write_normal (t r k : Bool) (w : Frame.MapKey) (u : Frame.K) :
    write t (r,k,u,(folded t w).1,(folded t w).2) = chart t r k w u := by
  change chart t r k (axis t (folded t w).1 (folded t w).2) u = _
  rw [chart,chart,fold_rows]

theorem grid_size (t : Bool) :
    Fintype.card (Address t) = if t then 4840 else 2420 := by
  have b : Fintype.card Bool = 2 := by decide
  simp only [Address,Frame.K,Split.Key,Fintype.card_prod,Fintype.card_fin,b]
  cases t <;> decide

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
