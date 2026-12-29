module

import Cyc22ErasePinKernel
public import Cyc22EraseFlagsMoves
public import Cyc22EraseOriginalReceipt

public section

/- No row census. These are ordinary transposes on positive phases. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical

variable {q : ℂ} {A V : Finset G} {h w : G → ℂ}

theorem flip_rank (q : ℂ) (A V : Finset G) :
    (subFourier q A V).rank = (subFourier q V A).rank := by
  have e : subFourier q A V = Matrix.transpose (subFourier q V A) := by
    apply Matrix.ext
    intro i j
    change subFourier q A V i j = subFourier q V A j i
    rw [block_entry,block_entry]
    simp only [phase,coeff,Nat.mul_comm]
  rw [e,Matrix.rank_transpose]

theorem moves_of_lines (line : Lines q A V h w) : Moves q A V := by
  have turned : Lines q V A w h := ⟨line.2.1,line.1,line.2.2.2,line.2.2.1⟩
  have rw0 := RadialBlock.Pin.right_null line
  have lh0 := RadialBlock.Pin.right_null turned
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [flip_rank q (A.erase i) V,flip_rank q A V]
    exact erase_column i hi lh0 ((line.1 i).mpr hi)
  · intro i hi
    exact erase_column i hi rw0 ((line.2.1 i).mpr hi)
  · intro i hi
    apply insert_row i rw0
    rw [wave_read]
    exact (line.2.2.2 i).mpr (Finset.mem_compl.mpr hi)
  · intro i hi
    rw [flip_rank q A (insert i V),flip_rank q A V]
    apply insert_row i lh0
    rw [wave_read]
    exact (line.2.2.1 i).mpr (Finset.mem_compl.mpr hi)

theorem strict_of_null {x : G → ℂ} (mem : x ∈ K q A V) (nx : x ≠ 0) :
    (subFourier q A V).rank < V.card := by
  obtain ⟨i,ni⟩ : ∃ i, x i ≠ 0 := by
    by_contra no
    apply nx
    funext i
    change x i = 0
    by_contra nz
    exact no ⟨i,nz⟩
  have hi : i ∈ V := by
    by_contra out
    exact ni (mem.1 i out)
  have er := erase_column i hi mem ni
  have card := Finset.card_erase_add_one hi
  have smallRank := read_rank q A (V.erase i)
  rw [er] at smallRank
  have le : (subFourier q A V).rank ≤ (V.erase i).card := by
    rw [← smallRank]
    exact Nat.le_add_right _ _
  exact lt_of_le_of_lt le (show (V.erase i).card < V.card by
    rw [← card]; exact Nat.lt_succ_self _)

theorem right_line (cv : V.card = 11) (rk : (subFourier q A V).rank = 10)
    (erase : ∀ i ∈ V, (subFourier q A (V.erase i)).rank = 10)
    (add : ∀ i, i ∉ A → (subFourier q (insert i A) V).rank = 11) :
    ∃ x : G → ℂ, ExactSupport x V ∧ ExactSupport (wave q x) Aᶜ := by
  obtain ⟨x,hx,nx⟩ : ∃ x : G → ℂ, x ∈ K q A V ∧ x ≠ 0 := by
    by_contra no
    have bottom : K q A V = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro z hz
      have eqn : z = 0 := by
        by_contra nz
        exact no ⟨z,hz,nz⟩
      rw [eqn]
      exact (⊥ : Submodule ℂ (G → ℂ)).zero_mem
    have size := read_rank q A V
    have d : dim q A V = 0 := by simp [dim,bottom]
    rw [rk,d,cv] at size
    exact (by decide : (10:ℕ) + 0 ≠ 11) size
  refine ⟨x,?_,?_⟩
  · intro i
    constructor
    · intro nz
      by_contra out
      exact nz (hx.1 i out)
    · intro hi zero
      have smallMem : x ∈ K q A (V.erase i) := by
        refine ⟨?_,hx.2⟩
        intro j hj
        by_cases ji : j = i
        · rw [ji,zero]
        · exact hx.1 j (fun t => hj (Finset.mem_erase.mpr ⟨ji,t⟩))
      have bound := strict_of_null smallMem nx
      rw [erase i hi] at bound
      have card := Finset.card_erase_add_one hi
      rw [cv] at card
      have e : (V.erase i).card = 10 := Nat.succ.inj card
      rw [e] at bound
      exact (lt_irrefl _ bound)
  · intro j
    rw [← wave_read,Finset.mem_compl]
    constructor
    · exact fun nz hj => nz (hx.2 j hj)
    · intro hj zero
      have largeMem : x ∈ K q (insert j A) V := by
        refine ⟨hx.1,?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with e | old
        · rw [e,zero]
        · exact hx.2 i old
      have bound := strict_of_null largeMem nx
      rw [add j hj] at bound
      rw [cv] at bound
      exact (lt_irrefl _ bound)

theorem lines_of_moves (ca : A.card = 11) (cv : V.card = 11)
    (rk : (subFourier q A V).rank = 10) (m : Moves q A V) :
    ∃ h w : G → ℂ, Lines q A V h w := by
  obtain ⟨w,sw,fw⟩ := right_line cv rk
    (fun i hi => (m.2.1 i hi).trans rk)
    (fun i hi => by rw [m.2.2.1 i hi,rk])
  have other : (subFourier q V A).rank = 10 := (flip_rank q V A).trans rk
  obtain ⟨h,sh,fh⟩ := right_line ca other
    (fun i hi => by rw [flip_rank q V (A.erase i),m.1 i hi,rk])
    (fun i hi => by rw [flip_rank q (insert i V) A,m.2.2.2 i hi,rk])
  exact ⟨h,w,sh,sw,fh,fw⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
