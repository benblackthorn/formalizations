module

public import RFT41C14SevenSingleCount

public section

/- The omitted and doubled keys are read back in that order. The remaining unordered dyad has
one fixed slot at offset 4 and the other at t; swapping slots is not an address. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

variable {t h e i j : I}
attribute [local instance] RF.T41.Fourteen.primeSeven

/-- Residue at the given affine coordinate relative to two endpoints. -/
@[expose] def slot (h e t : I) := h+(e-h)*t

theorem slot_offset (eh : e≠h) (t : I) : offset h e (slot h e t)=t := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr eh)
  have w := reset eh (slot h e t)
  unfold slot at w ⊢
  linear_combination -w

theorem oriented_arm (p : ShortArm t X Y) :
    ∃ h e, Single X Y h e (slot h e t) (slot h e 4) := by
  obtain ⟨h,e,i,j,s,c⟩ := p
  have hi := reset s.distinct.1 i
  have hj := reset s.distinct.1 j
  refine ⟨h,e,?_⟩
  rcases c with ⟨a,b⟩|⟨a,b⟩
  · rw [a] at hi
    rw [b] at hj
    unfold slot
    rw [← hi,← hj]
    exact s
  · rw [b] at hi
    rw [a] at hj
    unfold slot
    rw [← hj,← hi]
    refine ⟨s.missing,s.common,?_,s.ij.symm⟩
    rw [s.short]
    ext k
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

/-- Construct the four-three pair using two reference residues and offsets. -/
@[expose] def buildShort (t : I) (p : I × I) : KeyPair :=
  let i := slot p.1 p.2 t
  let j := slot p.1 p.2 4
  (({p.1,i,j}:Finset I)ᶜ,{p.2,i,j})

/-- Read the missing and common residues by summing the complement and intersection. -/
@[expose] def readShort (p : KeyPair) := (total (p.1 ∪ p.2)ᶜ,total (p.1 ∩ p.2))
/-- A four-set and a triple satisfying the chosen offset condition. -/
@[expose] def ShortOK (t : I) (p : KeyPair) := p.1.card=4 ∧ p.2.card=3 ∧ ShortArm t p.1 p.2

theorem Single.read (s : Single X Y h e i j) : readShort (X,Y)=(h,e) := by
  change (total (X ∪ Y)ᶜ,total (X ∩ Y))=_
  rw [s.missing,s.common]
  simp [total]

theorem Single.keys (s : Single X Y h e i j) :
    X=({h,i,j} : Finset I)ᶜ ∧ Y={e,i,j} := by
  obtain ⟨hx,hy,ex,ey,ix,_,jx,_⟩ := s.raw
  have y : Y={e,i,j} := by rw [← s.short,Finset.insert_erase ey]
  refine ⟨?_,y⟩
  ext m
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro hm (a|a|a)
    · exact hx (a ▸ hm)
    · exact ix (a ▸ hm)
    · exact jx (a ▸ hm)
  · intro away
    by_contra out
    have live : m ∈ Y := by
      by_contra miss
      have f : m ∈ (X ∪ Y)ᶜ := Finset.mem_compl.mpr (by simp [out,miss])
      rw [s.missing,Finset.mem_singleton] at f
      exact away (.inl f)
    rw [y] at live
    simp only [Finset.mem_insert,Finset.mem_singleton] at live
    exact out ((live.resolve_right (fun bad => away (.inr bad))).symm ▸ ex)

theorem recover_short (a : ShortArm t X Y) :
    (readShort (X,Y)).2≠(readShort (X,Y)).1 ∧ buildShort t (readShort (X,Y))=(X,Y) := by
  obtain ⟨h,e,s⟩ := oriented_arm a
  rw [s.read]
  exact ⟨s.distinct.1,Prod.ext s.keys.1.symm s.keys.2.symm⟩

theorem arm_separate (p : ShortArm 2 X Y) (q : ShortArm (-1) X Y) : False := by
  obtain ⟨h,e,s⟩ := oriented_arm p
  obtain ⟨u,d,w⟩ := oriented_arm q
  have eq := s.read.symm.trans w.read
  have a : h=u := congrArg Prod.fst eq
  have b : e=d := congrArg Prod.snd eq
  subst u
  subst d
  have member : slot h e 2 ∈ Y.erase e := by rw [s.short]; simp
  rw [w.short] at member
  simp only [Finset.mem_insert,Finset.mem_singleton] at member
  have f (x : I) (c : slot h e 2=slot h e x) : (2:I)=x :=
    (slot_offset s.distinct.1 2).symm.trans
      ((congrArg (offset h e) c).trans (slot_offset s.distinct.1 x))
  rcases member with u|u
  · exact (by decide : (2:I)≠ -1) (f _ u)
  · exact (by decide : (2:I)≠4) (f _ u)

end RF.T41.Fourteen.Rows.Seven
