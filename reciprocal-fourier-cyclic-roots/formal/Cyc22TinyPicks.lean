module

public import Cyc22TinySparse

public section

noncomputable section
namespace Cyc22Tiny11.Picks
open scoped BigOperators Classical

/-- Conversion of a residue to its index below eleven. -/
@[expose] def key (t : F) : Fin 11 := ⟨t.val,(show ∀ x : F, x.val < 11 by decide) t⟩
/-- Conversion of an index below eleven to a field residue. -/
@[expose] def residue (i : Fin 11) : F := (i.val : F)

theorem key_residue : ∀ i, key (residue i) = i := by decide
theorem residue_key : ∀ t, residue (key t) = t := by decide

private theorem key_eq (t : F) (i : Fin 11) : key t = i ↔ t = residue i := by
  constructor
  · intro h
    rw [← h,residue_key]
  · intro h
    rw [h,key_residue]

private theorem diff {i j : Fin 11} (ne : i ≠ j) : residue i ≠ residue j := by
  intro h
  have e := congrArg key h
  rw [key_residue,key_residue] at e
  exact ne e

variable {S O : Finset (Fin 11)} {x y z : Fin 11}

private theorem choose_two (h : 2 ≤ S.card) :
    ∃ x y, x ≠ y ∧ x ∈ S ∧ y ∈ S := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by linarith only [h])
  have eq := Finset.card_erase_add_one hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (S.erase i).card by linarith only [eq,h])
  exact ⟨i,j,Ne.symm (Finset.mem_erase.mp hj).1,hi,(Finset.mem_erase.mp hj).2⟩

private theorem choose_three (h : 3 ≤ S.card) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by linarith only [h])
  have eq := Finset.card_erase_add_one hi
  obtain ⟨j,k,jk,hj,hk⟩ := choose_two (show 2 ≤ (S.erase i).card by linarith only [eq,h])
  obtain ⟨ji,jm⟩ := Finset.mem_erase.mp hj
  obtain ⟨ki,km⟩ := Finset.mem_erase.mp hk
  exact ⟨i,j,k,Ne.symm ji,Ne.symm ki,jk,hi,jm,km⟩

private theorem cover_one (size : S.card = 1) (hx : x ∈ S) (i : Fin 11) :
    i ∈ S ↔ i = x := by
  constructor
  · intro hi
    by_contra ne
    have eq := Finset.card_erase_add_one hx
    have pos := Finset.card_pos.mpr (show (S.erase x).Nonempty from
      ⟨i,Finset.mem_erase.mpr ⟨ne,hi⟩⟩)
    linarith only [eq,pos,size]
  · intro h
    exact h.symm ▸ hx

private theorem cover_two (size : S.card = 2) (xy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S)
    (i : Fin 11) : i ∈ S ↔ i = x ∨ i = y := by
  by_cases h : i = x
  · simp [h,hx]
  have eq := Finset.card_erase_add_one hx
  have hm : y ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm xy,hy⟩
  simpa [Finset.mem_erase,h] using cover_one (S := S.erase x) (by linarith only [eq,size]) hm i

private theorem cover_three (size : S.card = 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (i : Fin 11) :
    i ∈ S ↔ i = x ∨ i = y ∨ i = z := by
  by_cases h : i = x
  · simp [h,hx]
  have eq := Finset.card_erase_add_one hx
  have hm : y ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm xy,hy⟩
  have hn : z ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm xz,hz⟩
  simpa [Finset.mem_erase,h] using cover_two (S := S.erase x)
    (by linarith only [eq,size]) yz hm hn i

theorem of_counts {U T : F → Prop} (support : ∀ t, U t ↔ key t ∈ S)
    (observations : ∀ t, T t ↔ key t ∈ O)
    (small : S.card ≤ 3) (enough : S.card ≤ O.card) : Picks U T := by
  have see (a : Fin 11) (ha : a ∈ O) : T (residue a) :=
    (observations _).mpr (by rw [key_residue]; exact ha)
  have cases4 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
    exact (show ∀ i : Fin 4, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by decide)
      ⟨S.card,Nat.lt_succ_of_le small⟩
  rcases cases4 with sn | sn | sn | sn
  · refine .none ?_
    intro t ht
    have pos := Finset.card_pos.mpr (show S.Nonempty from ⟨key t,(support t).mp ht⟩)
    linarith only [sn,pos]
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by linarith only [sn])
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < O.card by linarith only [sn,enough])
    refine .single (residue i) (residue a) ?_ (see a ha)
    intro t
    rw [support,cover_one sn hi,key_eq]
  · obtain ⟨i,j,ij,hi,hj⟩ := choose_two (show 2 ≤ S.card by linarith only [sn])
    obtain ⟨a,b,ab,ha,hb⟩ := choose_two (show 2 ≤ O.card by linarith only [sn,enough])
    refine .pair _ _ _ _ (diff ij) (diff ab) ?_ (see a ha) (see b hb)
    intro t
    simp only [support,cover_two sn ij hi hj,key_eq]
  · obtain ⟨i,j,k,ij,ik,jk,hi,hj,hk⟩ := choose_three (show 3 ≤ S.card by linarith only [sn])
    obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := choose_three (show 3 ≤ O.card by linarith only [sn,enough])
    refine .triple _ _ _ _ _ _ (diff ij) (diff ik) (diff jk) (diff ab) (diff ac)
      (diff bc) ?_ (see a ha) (see b hb) (see c hc)
    intro t
    simp only [support,cover_three sn ij ik jk hi hj hk,key_eq]

end Cyc22Tiny11.Picks
end
