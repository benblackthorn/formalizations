module

public import RFT41C14SevenPacket

public section

/- Disjoint row layers occupying all seven keys. The two original short equations are kept,
including coincidences with either omitted frequency. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open RF.T41.Fourteen.Rows.Five

variable {q ψ : ℂ} {X Y M N : Finset I} {a b y z : I}

/-- Sum of waves over the selected residues. -/
@[expose] def Q (ψ : ℂ) (Y : Finset I) (t : I) := part (wave ψ) 0 t Y
/-- Transform of a sign word negative on the designated subset. -/
@[expose] def signHat (ψ : ℂ) (Y : Finset I) (t : I) :=
  (if t=0 then 7 else 0) - 2*Q ψ Y t

theorem sign_zero (ψ : ℂ) (y3 : Y.card=3) : signHat ψ Y 0=1 := by
  norm_num [signHat,Q,part,wave,y3]

theorem sign_ne (ψ : ℂ) (Y : Finset I) {t : I} (nz : t≠0) : signHat ψ Y t= -2*Q ψ Y t := by
  rw [signHat,ite_eq_right nz]
  ring

private theorem shift_cost (hp : IsPrimitiveRoot ψ 7) (Y : Finset I)
    (a b : I) (A B : ℂ) (t : I) :
    rowSum ψ Y (packet ψ a b A B) t=A*Q ψ Y (t-a)+B*Q ψ Y (t-b) := by
  simp only [Q,part,rowSum,Finset.mul_sum,← Finset.sum_add_distrib,sub_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [packet,add_mul,mul_assoc,mul_assoc,← join hp,← join hp,
    show a*(-i)+i*t=i*(t-a) by ring,show b*(-i)+i*t=i*(t-b) by ring]

theorem signal (hp : IsPrimitiveRoot ψ 7) (Y : Finset I)
    (a b : I) (A B : ℂ) (t : I) :
    hat ψ (packet ψ a b A B) t - 2*rowSum ψ Y (packet ψ a b A B) t=
      A*signHat ψ Y (t-a)+B*signHat ψ Y (t-b) := by
  rw [response hp,shift_cost hp,signHat,signHat]
  simp only [sub_eq_zero]
  split_ifs <;> ring

private theorem kernel_two (x y z w : ℂ) :
    (∃ A B : ℂ, (A≠0 ∨ B≠0) ∧ A*x+B*y=0 ∧ A*z+B*w=0) ↔ x*w=y*z := by
  constructor
  · rintro ⟨A,B,nz,u,v⟩
    rcases nz with a|b
    · apply mul_left_cancel₀ a
      linear_combination w*u-y*v
    · apply mul_left_cancel₀ b
      linear_combination x*v-z*u
  · intro e
    by_cases a : x=0 ∧ y=0
    · by_cases b : z=0 ∧ w=0
      · exact ⟨1,0,Or.inl one_ne_zero,by simp [a.1],by simp [b.1]⟩
      · refine ⟨w,-z,?_,by simp [a.1,a.2],by ring⟩
        by_cases cw : w=0
        · exact Or.inr (fun dz => b ⟨by linear_combination -dz,cw⟩)
        · exact Or.inl cw
    · refine ⟨y,-x,?_,by ring,by linear_combination -e⟩
      by_cases cy : y=0
      · exact Or.inr (fun dx => a ⟨by linear_combination -dx,cy⟩)
      · exact Or.inl cy

/-- Zero determinant condition for four translated signed Fourier sums. -/
@[expose] def Cross (ψ : ℂ) (Y : Finset I) (a b y z : I) :=
  signHat ψ Y (y-a)*signHat ψ Y (z-b)=signHat ψ Y (y-b)*signHat ψ Y (z-a)

theorem cross_iff (hq : IsPrimitiveRoot q 14)
    (x4 : X.card=4) (y3 : Y.card=3) (sep : Disjoint X Y)
    (ab : a≠b) (miss : Mᶜ={a,b}) (short : N={y,z}) :
    Signed (-q) X Y M N ↔ Cross (-q) Y a b y z := by
  have hp := seven_root hq
  have occ : (X ∪ Y).card=7 := by rw [Finset.card_union_of_disjoint sep,x4,y3]
  have cap : (X ∩ Y).card ≤ N.card := by
    have e := Finset.card_union_add_card_inter X Y
    omega
  have offY (i : I) (no : i ∉ X) : i ∈ Y := by
    have emp : (X ∪ Y)ᶜ=(∅ : Finset I) := by
      rw [← Finset.card_eq_zero,Finset.card_compl,occ,show Fintype.card I=7 by decide]
    by_contra out
    have bad : i ∈ (X ∪ Y)ᶜ := Finset.mem_compl.mpr (by simp [no,out])
    rw [emp] at bad
    simp at bad
  rw [packet_iff hq cap ab miss,Cross,← kernel_two]
  constructor
  · rintro ⟨A,B,g,nz,off,neg⟩
    have vanish (t : I) (ht : t ∈ N) :
        A*signHat (-q) Y (t-a)+B*signHat (-q) Y (t-b)=0 := by
      have eq : rowSum (-q) Y (packet (-q) a b A B) t=rowSum (-q) Y g t := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have no : i ∉ X := fun j => Finset.disjoint_left.mp sep j hi
        rw [off i no]
        simp [pad,RF.T41.Fourteen.Rows.Four.fill,hi]
      rw [← signal hp,eq,neg t ht,sub_self]
    exact ⟨A,B,nz,vanish y (by rw [short]; simp),vanish z (by rw [short]; simp)⟩
  · rintro ⟨A,B,nz,c,d⟩
    refine ⟨A,B,packet (-q) a b A B,nz,?_,?_⟩
    · intro i hi
      simp [pad,RF.T41.Fourteen.Rows.Four.fill,offY i hi]
    · intro t ht
      apply sub_eq_zero.mp
      rw [signal hp]
      rw [short] at ht
      rcases Finset.mem_insert.mp ht with u|u
      · rw [u]; exact c
      · rw [Finset.mem_singleton.mp u]; exact d

end RF.T41.Fourteen.Rows.Seven
