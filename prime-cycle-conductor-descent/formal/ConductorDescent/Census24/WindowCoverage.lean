module

public import ConductorDescent.Census24.WindowTests

/-!
# Covering every address with the two halves of each row

A row accounts for two addresses. If two of these addresses
coincide then cancellation identifies the complementary halves
as well. The strict orientation excludes a reversal and the full
order excludes distinct rows. The length test now gives coverage.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

/-- Choose one of the two parent frames and an unoriented split address. -/
abbrev Ticket (r : ℕ) (p : Node) := Σ e : Bool, Fin (arity r (frame p e))

/-- The selected half of the table occurs at the address on the specified side. -/
@[expose]
def Lists (r : ℕ) (p : Node) (t : Ticket r p) (s : Bool) (c : Counts) (e : Bool) : Prop :=
  t.1 = s ∧ ∀ j < r,
    pick (choices r (frame p t.1)) 0 t.2.val j = pack (c (position r e j))

variable {r a w i j : ℕ} {p : Node} {b : Bank} {ps : Batch} {s e f : Bool} {c : Counts}

theorem Split.ticket (hc : Split r (frame p s) c) (hr : Late r) (e : Bool) :
    ∃ t : Ticket r p, Lists r p t s c e := by
  have ok (j : ℕ) (hj : j < r) :
      pack (c (position r e (0+j))) ∈ choices r (frame p s) (0+j) := by
    rw [Nat.zero_add, choices, options, List.mem_filter, ← hc.sum e hj]
    refine ⟨hc.member (position_lt _ hj),?_⟩
    rw [hc.fits hr (position_lt _ hj)]
    rfl
  obtain ⟨k,hk,he⟩ := address (L := choices r (frame p s)) (f := fun j =>
    pack (c (position r e j))) (j := 0) ok
  exact ⟨⟨s,⟨k,hk⟩⟩,rfl,fun j hj => by simpa using he j hj⟩

theorem Segment.unique (h : Segment ps p b r a w) (hr : Late r) (hi : i < w) (hj : j < w)
    (hs : (side b).testBit (a+i) = (side b).testBit (a+j))
    (hm : Matches r (decoded p b r (a+i)) (decoded p b r (a+j)) e f) :
    i = j ∧ e = f := by
  have hx := h.rows i hi
  have hy := h.rows j hj
  have he : source p b (a+i) = source p b (a+j) := by rw [source, source, hs]
  have hy' := hy.split
  rw [← he] at hy'
  have ho := hm.other hx.split hy'
  have h₀ := hx.half_eq hy hr he hm
  have h₁ := hx.half_eq hy hr he ho
  have hx' := h.smaller i hi
  have hy'' := h.smaller j hj
  have hef : e = f := by
    cases e <;> cases f <;> simp only [Bool.not_true, Bool.not_false] at h₁ <;>
      first | rfl | omega
  subst f
  have hl : Matches r (decoded p b r (a+i)) (decoded p b r (a+j)) false false := by
    cases e
    · exact hm
    exact ho
  have ha := h.room
  have ht := hx.same hy hr (by omega) (by omega) hs (hl.agree hr hx.split hy')
  have hu := hx.half_eq hy hr he hl
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((h.before lt hj).different hs hu ht).elim
  · exact eq
  exact ((h.before gt hi).different hs.symm hu.symm ht.symm).elim

theorem Segment.coverage (h : Segment ps p b r a w) (hr : Late r) (t : Ticket r p) :
    ∃ i < w, ∃ e, Lists r p t ((side b).testBit (a+i)) (decoded p b r (a+i)) e := by
  have exists_ticket (x : Fin w × Bool) := (h.rows _ x.1.isLt).split.ticket hr x.2
  choose q hq using exists_ticket
  have injective : Function.Injective q := by
    intro x y hxy
    have h₁ := hq x
    have h₂ := hq y
    rw [hxy] at h₁
    have he := h₁.1.symm.trans h₂.1
    have hm : Matches r (decoded p b r (a+x.1.val)) (decoded p b r (a+y.1.val)) x.2 y.2 :=
      fun j hj => (h₁.2 j hj).symm.trans (h₂.2 j hj)
    obtain ⟨hi,hs⟩ := h.unique hr x.1.isLt y.1.isLt he hm
    exact Prod.ext (Fin.ext hi) hs
  have card : Fintype.card (Fin w × Bool) = Fintype.card (Ticket r p) := by
    simp only [Ticket, Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Fintype.sum_bool, h.count]
  obtain ⟨x,rfl⟩ := ((Fintype.bijective_iff_injective_and_card q).mpr ⟨injective,card⟩).2 t
  exact ⟨x.1.val,x.1.isLt,x.2,hq x⟩

end Windows

end ConductorDescent.Census24
