module

public import ConductorDescent.Applications.QuarterReport

/-!
# The requests for eight columns

Both relative orientations are tested in a real match.
A request can be omitted only when an inventory test fails
or the oriented skew terms disagree.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels
open Packed renaming Triple → Datum

/-- Test for the presence of a request if the oriented skew terms agree. -/
@[expose]
def requested (qs : List Request) (x y : Datum) (t : Bool) :=
  if x.2.2 == (if t then y.2.2 else counter 0 y.2.2)
    then qs.contains (x.1,y.1,t) else true

/-- Compare reported records with equal real scores. -/
@[expose]
def comparePair (g : Group) (qs : List Request) (x y : Datum) :=
  if x.2.1 == y.2.1 && passes (source g x.1) (source g y.1)
    then requested qs x y false && requested qs x y true else true

/-- Audit every record and every cross comparison. -/
@[expose]
noncomputable def inspect (g : Group) (ds : Book) (h : Report) :=
  h.1.all (correct g ds true) && h.2.1.all (correct g ds false) &&
    h.1.all (fun x => h.2.1.all (comparePair g h.2.2 x))

/-- Each requested comparison excludes a further refinement. -/
@[expose]
def Settled (g : Group) (qs : List Request) : Prop :=
  ∀ z ∈ qs, ¬ Extends (frame g z.1) (Positive.change false z.2.2 (frame g z.2.1))

variable {g : Group} {ds : Book} {h : Report} {r s : ℕ}

private theorem comparison {x y : Datum} {qs : List Request}
    (hx : Exact g ds true x) (hy : Exact g ds false y)
    (hc : comparePair g qs x y = true) (hn : Settled g qs)
    (he : score g ds x.1 = score g ds y.1) : Cleared g x.1 y.1 := by
  intro hp t ht
  rw [hx.real, hy.real] at he
  rw [hx.imag, hy.imag] at ht
  simp only [comparePair, he, beq_self_eq_true, hp, Bool.and_self, ite_true,
    Bool.and_eq_true] at hc
  have hh : requested qs x y t = true := by cases t; exact hc.1; exact hc.2
  simp only [requested, ht, beq_self_eq_true, ite_true, List.contains_iff_mem] at hh
  exact hn (x.1,y.1,t) hh

theorem by_report (ha : inspect g ds h = true) (hn : Settled g h.2.2)
    (hr : r ∈ numbers h) (hs : s ∈ numbers h) (hl : r < pivot g) (hu : pivot g ≤ s)
    (he : score g ds r = score g ds s) : Cleared g r s := by
  rw [inspect, Bool.and_eq_true, Bool.and_eq_true] at ha
  obtain ⟨x,rfl,hx⟩ := find_record ha.1.1 ha.1.2 hr
  obtain ⟨y,rfl,hy⟩ := find_record ha.1.1 ha.1.2 hs
  rcases hx with ⟨hx,hv⟩ | ⟨_,hv⟩
  · rcases hy with ⟨_,hw⟩ | ⟨hy,hw⟩
    · exact (Nat.not_lt.mpr hu (of_decide_eq_true hw.side)).elim
    have hh := List.all_eq_true.mp (List.all_eq_true.mp ha.2 x hx) y hy
    exact comparison hv hw hh hn he
  exact ((of_decide_eq_false hv.side) hl).elim

end ConductorDescent.Pentagon.Quarter
