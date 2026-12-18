module

public import ConductorDescent.Interval.LastArrows
import ConductorDescent.Interval.LastTriangle

/-!
# At most two usable edges per row

A nonidentity label fixes the orientation on each edge.
The triangle test excludes simultaneous use of all three.
The only seventh powers to avoid are the two directed
ratios between the seven-blocks.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] {A : G → ℂ}
    {P : Part k} {S : Slot A q} {T : Slot A r} {t : G} {w : ℂ}

/-- Both orientations of one edge. -/
@[expose]
noncomputable def link (S : Slot A q) (T : Slot A r) (t : G) (P : Part k) : Finset ℂ :=
  arrow S T t P ∪ arrow T S t P

private theorem direction (hk : k ≠ 0) (row : IsRow k A)
    (hit : (link S T t P).Nonempty) :
    S.label / T.label = P.label ∨ S.label / T.label = P.label⁻¹ := by
  obtain ⟨z, hz⟩ := hit
  rcases mem_union.mp hz with l | r
  · exact .inl (arrow_label hk row ⟨z, l⟩)
  right
  rw [← inv_eq_iff_eq_inv, inv_div]
  exact arrow_label hk row ⟨z, r⟩

private theorem link_bound (ko : Odd k) (row : IsRow k A) (ne : P.label ≠ 1)
    (l : (arrow S T t P).card ≤ 1) (r : (arrow T S t P).card ≤ 1) :
    (link S T t P).card ≤ 1 := by
  apply le_trans (card_union_le _ _)
  by_contra! bad
  have x := arrow_label (S := S) (T := T) (P := P) (t := t)
    ko.pos.ne' row (card_pos.mp (by omega))
  have y := arrow_label (S := T) (T := S) (P := P) (t := t)
    ko.pos.ne' row (card_pos.mp (by omega))
  exact P.nonfixed ko ne (by rw [← x, inv_div, y, x])

variable [Fintype G]

/-- The two seventh powers from the equal-length edge. -/
@[expose]
noncomputable def Frame.warning (F : Frame A q) : Finset ℂ :=
  {A F.l.pin ^ 7 / A F.r.pin ^ 7, A F.r.pin ^ 7 / A F.l.pin ^ 7}

/-- The cycle entries supplied between distinct blocks in the row. -/
@[expose]
noncomputable def Frame.trail (F : Frame A q) (t : G) (P : Part k) : Finset ℂ :=
  link F.l F.r t P ∪ link F.r F.s t P ∪ link F.l F.s t P

theorem Frame.few (F : Frame A q) (ko : Odd k) (least : 7 = k.minFac)
    (row : IsRow k A) (diff : q ≠ 7) (ne : P.label ≠ 1) (mem : w ∈ P.values)
    (miss : w ^ 7 ∉ F.warning) (t : G) : (F.trail t P).card ≤ 2 := by
  simp only [warning, mem_insert, mem_singleton, not_or] at miss
  have a := link_bound (S := F.l) (T := F.r) ko row ne
    (arrow_equal ko.pos.ne' row mem miss.1 t) (arrow_equal ko.pos.ne' row mem miss.2 t)
  have b := link_bound ko row ne (arrow_mixed ko.pos.ne' row F.r F.s diff.symm t P)
    (arrow_mixed ko.pos.ne' row F.s F.r diff t P)
  have c := link_bound ko row ne (arrow_mixed ko.pos.ne' row F.l F.s diff.symm t P)
    (arrow_mixed ko.pos.ne' row F.s F.l diff t P)
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  by_contra! high
  exact P.triangle ko.pos.ne' least ne (F.r.nz ko.pos.ne' row)
    (direction (S := F.l) (T := F.r) (t := t) ko.pos.ne' row (card_pos.mp (by omega)))
    (direction (S := F.r) (T := F.s) (t := t) ko.pos.ne' row (card_pos.mp (by omega)))
    (direction (S := F.l) (T := F.s) (t := t) ko.pos.ne' row (card_pos.mp (by omega)))

end ConductorDescent.Interval.Last
