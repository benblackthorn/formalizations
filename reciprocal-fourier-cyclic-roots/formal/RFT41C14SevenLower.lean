module

public import RFT41C14SevenUpper

public section

/- Retain exactly one duplicated key. This gives a full-row-rank submatrix, not just existence
of a dependence on the larger matrix. The result uses the short column at its own bit. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem sub_rows (q : ℂ) {T : Side} (sub : T ⊆ U) (V : Side) :
    actual q (T,V) ≤ actual q (U,V) := by
  exact Matrix.rank_submatrix_le (physical q U V)
    (fun i : ↥T => (⟨i.val,sub i.property⟩ : ↥U)) (fun j : ↥V => j)

private theorem glue_subset (r : Bool) (X : Finset I) (s : N ⊆ Y) :
    glue r X N ⊆ glue r X Y := by
  intro i hi
  rw [glue,Finset.mem_filter] at hi ⊢
  refine ⟨hi.1,?_⟩
  by_cases h : bit i=r
  · simpa only [ite_eq_left h] using hi.2
  · rw [ite_eq_right h]
    exact s (by simpa only [ite_eq_right h] using hi.2)

theorem single_lower (hq : IsPrimitiveRoot q 14) (r k : Bool)
    (one : width V (!k)=1) (room : (X ∪ Y).card ≤ width V k)
    (hit : (X ∩ Y).Nonempty) :
    (X ∪ Y).card+1 ≤ actual q (glue r X Y,V) := by
  obtain ⟨e,he⟩ := hit
  obtain ⟨ex,ey⟩ := Finset.mem_inter.mp he
  let T := insert e (Y \ X)
  have inc : T ⊆ Y := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hi|hi
    · exact hi.symm ▸ ey
    · exact (Finset.mem_sdiff.mp hi).1
  have union : X ∪ T=X ∪ Y := by
    ext i
    have f : i=e → i ∈ X := fun h => h.symm ▸ ex
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_sdiff]
    tauto
  have common : X ∩ T={e} := by
    ext i
    have f : i=e → i ∈ X := fun h => h.symm ▸ ex
    simp only [T,Finset.mem_inter,Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton]
    tauto
  have count : (glue r X T).card=(X ∪ Y).card+1 := by
    have a := Finset.card_union_add_card_inter X T
    rw [union,common,Finset.card_singleton] at a
    rw [glue_sum,a]
  refine le_trans ?_ (sub_rows q (glue_subset r X inc) V)
  rw [← count]
  by_contra! drop
  have witness := (oriented hq r k).mp drop
  rw [glue_bit,glue_other] at witness
  have cut := (row_cut hq (X:=X) (Y:=T) (M:=keys V k) (N:=keys V (!k))
    (by rw [keys_card,union]; exact room)).mp witness
  rw [keys_card,common,Finset.card_singleton,one] at cut
  omega

theorem singleton_intersect (hq : IsPrimitiveRoot q 14) (r k : Bool)
    (size : U.card=7) (wing : Wing 7 k V)
    (hit : (keys U r ∩ keys U (!r)).Nonempty) :
    actual q (U,V)=(keys U r ∪ keys U (!r)).card+1 := by
  have g := Finset.card_union_add_card_inter (keys U r) (keys U (!r))
  rw [key_sum,size] at g
  have p := Finset.card_pos.mpr hit
  have h := width_sum V k
  rw [wing.1,wing.2] at h
  have bound := single_lower hq r k wing.2 (by omega) hit
  rw [glue_back] at bound
  exact le_antisymm (singleton_upper hq U V r k wing.2) bound

end RF.T41.Fourteen.Rows.Seven
