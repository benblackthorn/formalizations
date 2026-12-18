module

public import ConductorDescent.Census24.WindowCoverage

/-!
# An empty comparison excludes whole families

An actual word reaches a listed row in one of its two orientations.
Translation by half the new period interchanges the halves. Since
one may translate the two words independently, a solution would
exhibit two equal signatures on opposite sides of one segment.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

variable {ps : Batch} {p : Node} {b : Bank} {r a w : ℕ} {s : Bool} {x : Word}

theorem Segment.represents (h : Segment ps p b r a w) (hr : Late r)
    (hx : Reads r x (frame p s)) :
    ∃ i < w, (side b).testBit (a+i) = s ∧ ∃ k : ZMod 24,
      Agree r (decoded p b r (a+i)) (actual (2*r) (shift k x)) := by
  have hs := split_actual hr hx
  obtain ⟨t,ht⟩ := hs.ticket hr false
  obtain ⟨i,hi,e,he⟩ := h.coverage hr t
  have hu := he.1.symm.trans ht.1
  refine ⟨i,hi,hu,?_⟩
  have hw := (h.rows i hi).split
  rw [source, hu] at hw
  have hm : Matches r (decoded p b r (a+i)) (actual (2*r) x) e false :=
    fun j hj => (he.2 j hj).symm.trans (ht.2 j hj)
  cases e with
  | false =>
    refine ⟨0,?_⟩
    rw [show shift 0 x = x by funext y; simp [shift]]
    exact hm.agree hr hw hs
  | true =>
    refine ⟨↑r,?_⟩
    have hy : Reads r (shift r x) (frame p s) := by
      intro j hj
      rw [column_shift hr.step.dvd hj, Nat.add_mod_right, Nat.mod_eq_of_lt hj, hx j hj]
    have ht : Matches r (decoded p b r (a+i)) (actual (2*r) (shift r x)) false false := by
      intro j hj
      change pack (decoded p b r (a+i) j) = column (2*r) (shift r x) j
      rw [column_shift hr.step.double (by omega : j < 2*r),
        Nat.mod_eq_of_lt (by omega : j+r < 2*r)]
      exact hm.other hw hs _ hj
    exact ht.agree hr hw (split_actual hr hy)

theorem excludes (hr : Late r) (hc : check ps b r = true) (hm : (w,p) ∈ ps) :
    (atNode r p).card = 0 := by
  obtain ⟨a,ha⟩ := here_of_mem hm
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro P hP
  obtain ⟨hp,hx,hy⟩ := mem_fibre.mp hP
  have hreg : ∀ s, Regular r (frame p s) := by
    rintro (_|_)
    · exact regular hr hp.1 hx
    exact regular hr hp.2.1 hy
  have h := segment_of_check hr hc ha hreg
  obtain ⟨i,hi,hl,u,hu⟩ := h.represents (s := false) hr hx
  obtain ⟨j,hj,hg,v,hv⟩ := h.represents (s := true) hr hy
  have hcap := h.room
  have he := (h.rows i hi).paired (h.rows j hj) hr (by omega) (by omega) hl hg
    (hp.translate u v) hu hv
  have hx := h.side_eq hi hj he
  rw [hl,hg] at hx
  contradiction

/-- A reusable statement for a batch, omitting the input bit columns. -/
@[expose]
def Excluded (r : ℕ) (ps : Batch) : Prop :=
  ∀ q ∈ ps, (atNode r q.2).card = 0

theorem verified (hr : Late r) (b : Bank) (hc : check ps b r = true) : Excluded r ps :=
  fun _ hm => excludes hr hc hm

end Windows

end ConductorDescent.Census24
