module

public import RFT41C14FiveSquare

public section

/- Width-five Case I. The physical bits r,e are independent. The two selected classes are
disjoint even at t=5, and Case II with disjoint triple layers is not inferred here. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {X Y M N : Finset I}

/-- Two disjoint sets whose holes and second set have the required relative positions. -/
@[expose] def Special (X Y : Finset I) : Prop :=
  Disjoint X Y ∧ GoodRows (X ∪ Y)ᶜ Y

theorem exclusive (h : Y.card=2) (s : Special X Y) : ¬ Y ⊆ X := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  exact fun inc => Finset.disjoint_left.mp s.1 (inc hi) hi

private theorem nested (hy : Y.card=2) :
    1 < (X ∩ Y).card ↔ Y ⊆ X := by
  constructor
  · intro hit i hi
    by_contra miss
    have sub : X ∩ Y ⊆ Y.erase i := by
      intro j hj
      obtain ⟨x,y⟩ := Finset.mem_inter.mp hj
      exact Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ x),y⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hi,hy] at le
    omega
  · intro inc
    have e : X ∩ Y=Y := by
      ext i
      exact ⟨fun t => (Finset.mem_inter.mp t).2,fun t => Finset.mem_inter.mpr ⟨inc t,t⟩⟩
    rw [e,hy]
    decide

theorem profile (hq : IsPrimitiveRoot q 14)
    (x3 : X.card=3) (y2 : Y.card=2) (big : 4 ≤ M.card) (n1 : N.card=1) :
    Signed (-q) X Y M N ↔ Y ⊆ X ∨ Special X Y ∧ Far M N := by
  have card := Finset.card_union_add_card_inter X Y
  by_cases room : (X ∪ Y).card ≤ M.card
  · rw [row_cut hq room,n1,nested y2]
    constructor
    · exact Or.inl
    rintro (inc|⟨s,f⟩)
    · exact inc
    rw [Finset.card_union_of_disjoint s.1,x3,y2,f.1] at room
    omega
  · have sep : Disjoint X Y := by
      refine Finset.disjoint_left.mpr ?_
      intro i hx hy
      have nz := Finset.card_pos.mpr
        (show (X ∩ Y).Nonempty from ⟨i,Finset.mem_inter.mpr ⟨hx,hy⟩⟩)
      omega
    have m4 : M.card=4 := by omega
    rw [square_iff hq x3 y2 m4 n1 sep]
    have no : ¬ Y ⊆ X := by
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      exact fun a => Finset.disjoint_left.mp sep (a hi) hi
    simp only [Special,sep,true_and,no,false_or]

/-- One parity layer has size three and the other size two. -/
@[expose] def Triple (r : Bool) (U : Side) : Prop := width U r=3 ∧ width U (!r)=2
/-- Minority residues are contained in the majority residues. -/
@[expose] def Inside (r : Bool) (U : Side) : Prop := keys U (!r) ⊆ keys U r
/-- The two layers form a special disjoint configuration. -/
@[expose] def Outer (r : Bool) (U : Side) : Prop := Special (keys U r) (keys U (!r))
/-- The two layers meet the four-point and singleton separation condition. -/
@[expose] def Away (e : Bool) (V : Side) : Prop := Far (keys V e) (keys V (!e))

theorem five_card {U : Side} {r : Bool} (h : Triple r U) : U.card=5 := by
  have sum := width_sum U r
  rw [h.1,h.2] at sum
  exact sum.symm

/-- First literal low-rank rectangle. Includes the nested alternative
for every t and the disjoint one only at t=5. -/
theorem literal_rank (hq : IsPrimitiveRoot q 14)
    {U V : Side} {t : ℕ} {r e : Bool} (ht : 5 ≤ t)
    (a : Triple r U) (b : Wing t e V) :
    actual q (U,V) = if Inside r U ∨ Outer r U ∧ Away e V then 4 else 5 := by
  have su := five_card a
  have sum := width_sum V e
  rw [b.1,b.2] at sum
  have big : 4 ≤ width V e := by omega
  have p := RF.T41.Fourteen.Rows.Five.profile hq (X:=keys U r) (Y:=keys U (!r))
    (M:=keys V e) (N:=keys V (!e))
    (by rw [keys_card,a.1]) (by rw [keys_card,a.2])
    (by rw [keys_card]; exact big) (by rw [keys_card,b.2])
  have eq : actual q (U,V)<5 ↔ Inside r U ∨ Outer r U ∧ Away e V := by
    rw [← su,oriented hq r e]
    exact p
  have lo := paired_bound hq U V r e
  change min (width U r) (width V e) + min (width U (!r)) (width V (!e)) ≤
      actual q (U,V) at lo
  rw [a.1,a.2,b.2] at lo
  have hi : actual q (U,V) ≤ U.card := by
    simpa [actual] using Matrix.rank_le_card_height (physical q U V)
  split_ifs with d
  · have drop := eq.mpr d
    omega
  · have nd : ¬ actual q (U,V)<5 := fun h => d (eq.mp h)
    omega

/-- Intersecting part of Case II only. Here rows have sizes (4,1)
and columns have sizes (3,3). If a target key has both physical bits,
the exact obstruction is equality of the two triple sets. -/
theorem paired_triples (hq : IsPrimitiveRoot q 14)
    (x4 : X.card=4) (y1 : Y.card=1) (m3 : M.card=3) (n3 : N.card=3)
    (both : (M ∩ N).Nonempty) :
    Signed (-q) X Y M N ↔ M=N := by
  have nz := Finset.card_pos.mpr both
  rw [column_cut hq (show Y.card ≤ (M ∩ N).card by omega),x4]
  constructor
  · intro small
    have inc {A B : Finset I} (a : A.card=3) (bound : (A ∪ B).card<4) :
        B ⊆ A := by
      intro i hi
      by_contra miss
      have sub : insert i A ⊆ A ∪ B := by
        intro j hj
        rcases Finset.mem_insert.mp hj with e|h
        · exact Finset.mem_union.mpr (.inr (e.symm ▸ hi))
        · exact Finset.mem_union.mpr (.inl h)
      have le := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem miss,a] at le
      omega
    have nm : N ⊆ M := inc m3 small
    have mn : M ⊆ N := inc n3 (by rw [Finset.union_comm]; exact small)
    ext i
    exact ⟨fun h => mn h,fun h => nm h⟩
  · intro e
    simp [e,n3]

end RF.T41.Fourteen.Rows.Five
