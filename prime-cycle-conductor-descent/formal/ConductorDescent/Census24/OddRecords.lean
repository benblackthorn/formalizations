module

public import ConductorDescent.Census24.OddLayout

/-!
# Checking a list of two-column records

For each surviving pair look for a common unit, then check the
packed histograms and their opposite histories. How the records,
histories and units were proposed is immaterial.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

namespace Parity

open Binary

/-- Both histories agree in opposite orders and one record is active. -/
@[expose]
def agrees (span past r t : ℕ) : Bool :=
  piece r span past == piece t (span+past) past &&
  piece r (span+past) past == piece t span past &&
  (piece r (span+past+past) 1 == 1 || piece t (span+past+past) 1 == 1)

/-- A row in the list with the specified histogram. -/
@[expose]
def record? (span : ℕ) (rows : List ℕ) (w : ℕ) : Option ℕ :=
  rows.find? fun r => piece r 0 span == w

/-- Check both rows at a prescribed unit. -/
@[expose]
def pairedRows (q past : ℕ) (rows : List ℕ) (k : ℕ) (z : Template) (m n : Meeting) : Bool :=
  let span := 2*(5*q)*3
  match record? span rows (layout q k z.1 m.1 n.1),
      record? span rows (layout q k z.2 m.2 n.2) with
  | some r, some t => agrees span past r t
  | _, _ => false

/-- Keep the comparisons represented after a common change of alphabet. -/
@[expose]
def retain (q past : ℕ) (rows scales : List ℕ) : Keep := fun z m n =>
  scales.any fun k => decide (k.Coprime (5*q)) && pairedRows q past rows k z m n

variable {q past : ℕ} {rows scales : List ℕ}

private theorem represented {k : ℕ} {z : Template} {m n : Meeting}
    (h : pairedRows q past rows k z m n = true) :
    ∃ r ∈ rows, ∃ t ∈ rows,
      piece r 0 (2*(5*q)*3) = layout q k z.1 m.1 n.1 ∧
      piece t 0 (2*(5*q)*3) = layout q k z.2 m.2 n.2 ∧
      Grid.Joined (2*(5*q)*3) past r t := by
  unfold pairedRows at h
  dsimp only at h
  split at h
  · rename_i r t hr ht
    have h₁ := List.find?_some hr
    have h₂ := List.find?_some ht
    refine ⟨r, List.mem_of_find?_eq_some hr, t, List.mem_of_find?_eq_some ht,
      eq_of_beq h₁, eq_of_beq h₂, ?_⟩
    simp only [agrees, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  contradiction

/-- A list of parity records cannot furnish a complete pair. -/
@[expose]
def Exhausted (q past : ℕ) (rows : List ℕ) : Prop :=
  ∀ u v : Word q, Complete u → Complete v → Pooled u v →
    ¬Grid.Partners past rows (columns 2 u) (columns 2 v)

theorem endgame [NeZero q] (hq : q.Coprime 5) (he : Exhausted q past rows)
    (z : Template) (m n : Meeting) (h : retain q past rows scales z m n = true) :
    ¬Remains hq z m n := by
  rintro ⟨u,v,hu,hv,hp,_,⟨xs,ys,ha,hb,h₁,h₂⟩,ht,hs,hm,hn⟩
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  obtain ⟨hc,hk⟩ := Bool.and_eq_true_iff.mp hk
  have hd := of_decide_eq_true hc
  obtain ⟨r,hr,t,hj,hx,hy,hf⟩ := represented hk
  rw [← h₁] at hx
  rw [← h₂] at hy
  exact he _ _ (rescale_complete _ hu) (rescale_complete _ hv) (rescale_pooled _ hp)
    ⟨r, hr, t, hj, displayed hu ha hm.1 hn.1 ht hd hx,
      displayed hv hb hm.2 hn.2 hs hd hy, hf⟩

end Parity

end ConductorDescent.Census24.OddLabels
