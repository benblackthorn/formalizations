module

public import RFT41C14SevenOne

public section

/- The entire 4+3 versus 5+2 ranked rectangle, including the literal transpose. No tied layer is
possible at width seven, irrespective of overlaps of keys across the bits. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem common_full (X Y : Finset I) : Y.card ≤ (X ∩ Y).card ↔ Y ⊆ X := by
  constructor
  · intro bound i hi
    by_contra no
    have sub : X ∩ Y ⊆ Y.erase i := by
      intro j hj
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hj
      exact Finset.mem_erase.mpr ⟨fun e => no (e ▸ a),b⟩
    have lo := Finset.card_le_card sub
    have pos := Finset.card_pos.mpr (show Y.Nonempty from ⟨i,hi⟩)
    rw [Finset.card_erase_of_mem hi] at lo
    omega
  · intro sub
    exact Finset.card_le_card (show Y ⊆ X ∩ Y from fun i hi =>
      Finset.mem_inter.mpr ⟨sub hi,hi⟩)

theorem overlap_zero (X Y : Finset I) :
    (X ∩ Y).card=0 ↔ Disjoint X Y := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro i hx hy
    have g := Finset.card_pos.mpr
      (show (X ∩ Y).Nonempty from ⟨i,Finset.mem_inter.mpr ⟨hx,hy⟩⟩)
    omega
  · intro h
    have g := Finset.card_union_add_card_inter X Y
    rw [Finset.card_union_of_disjoint h] at g
    omega

/-- Nested residues, matched disjoint layers or one of the exceptional profiles. -/
@[expose] def Active (X Y M N : Finset I) : Prop :=
  Y ⊆ X ∨ (Disjoint X Y ∧ Free Y) ∧ Matched M N ∨ OneProfile X Y M N

theorem middle_iff (hq : IsPrimitiveRoot q 14)
    (x4 : X.card=4) (y3 : Y.card=3) (m5 : M.card=5) (n2 : N.card=2) :
    Signed (-q) X Y M N ↔ Active X Y M N := by
  by_cases z : (X ∩ Y).card=0
  · have sep := (overlap_zero X Y).mp z
    have no : ¬ OneProfile X Y M N := fun a => by have h := one_overlap a; omega
    have nx : ¬ Y ⊆ X := fun a => by have h := (common_full X Y).mpr a; omega
    rw [separate_iff hq x4 y3 m5 n2 sep]
    simp only [Active,nx,false_or,sep,true_and,no,or_false]
  have sep : ¬Disjoint X Y := fun a => z ((overlap_zero X Y).mpr a)
  by_cases o : (X ∩ Y).card=1
  · have nx : ¬ Y ⊆ X := fun a => by have h := (common_full X Y).mpr a; omega
    rw [one_test hq x4 y3 m5 n2 o]
    simp only [Active,nx,false_or,sep,false_and]
  have no : ¬ OneProfile X Y M N := fun a => o (one_overlap a)
  have room : (X ∪ Y).card ≤ M.card := by
    have g := Finset.card_union_add_card_inter X Y
    omega
  rw [row_cut hq room]
  simp only [Active,no,sep,false_and,or_false]
  rw [← common_full]
  omega

theorem middle_rank (hq : IsPrimitiveRoot q 14)
    (x : FourThree r U) (m : FiveTwo k V) :
    actual q (U,V)=if Active (keys U r) (keys U (!r)) (keys V k) (keys V (!k))
      then 6 else 7 := by
  apply lift_rank hq x m
  exact middle_iff hq (by rw [keys_card,x.1]) (by rw [keys_card,x.2])
    (by rw [keys_card,m.1]) (by rw [keys_card,m.2])

end RF.T41.Fourteen.Rows.Seven
