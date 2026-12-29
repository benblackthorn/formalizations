module

public import RFT41C14SixAddr01

public section

/- Invert the marked target and the two-shared target without assigning a preferred sign to a
dyad. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem v01 (p : from01 M N) : (M ∩ N).card=1 := by
  obtain ⟨⟨c,s,b⟩,nz,e⟩ := p
  obtain ⟨_,_,g,_,_⟩ := details01 (c:=c) (s:=s) b nz
  change (encode01 (c,s,b)).1 ∩ (encode01 (c,s,b)).2={c+s} at g
  rw [e] at g
  change M ∩ N={c+s} at g
  rw [g,Finset.card_singleton]

theorem target01_iff (n2 : N.card=2) :
    from01 M N ↔ ∃ i j k n c d s : I, Mᶜ={i,j,k} ∧ N={i,n} ∧
      j=c+d ∧ k=c-d ∧ n=c+s ∧ (s=3*d ∨ s= -(3*d)) ∧
      (i=c-s ∨ i=c+3*s) := by
  constructor
  · rintro ⟨⟨c,s,b⟩,nz,e⟩
    change ((insert (tip c s b) (rest c s))ᶜ,{tip c s b,c+s})=(M,N) at e
    obtain ⟨m,n⟩ := Prod.mk.inj e
    refine ⟨tip c s b,c+5*s,c-5*s,c+s,c,5*s,s,?_,n.symm,rfl,rfl,rfl,
      Or.inl ?_,?_⟩
    · rw [← m,compl_compl,rest_pair]
    · rw [← mul_assoc,show (3:I)*5=1 by decide,one_mul]
    · cases b <;> simp [tip_eq]
  · rintro ⟨i,j,k,n,c,d,s,m,t,ej,ek,en,sd,choices⟩
    have nz : s≠0 := by
      intro z
      have eq : i=n := by rcases choices with h|h <;> rw [h,en,z] <;> ring
      rw [t,eq] at n2
      simp at n2
    have rem : rest c s={j,k} := by
      rw [ej,ek,rest_pair]
      rcases sd with e|e
      · rw [e,← mul_assoc,show (5:I)*3=1 by decide,one_mul]
      · rw [e,mul_neg,← mul_assoc,show (5:I)*3=1 by decide,one_mul,sub_neg_eq_add,
          ← sub_eq_add_neg]
        ext x
        simp only [Finset.mem_insert,Finset.mem_singleton]
        tauto
    have pick : ∃ b : Bool, tip c s b=i := by
      rcases choices with h|h
      · exact ⟨false,by simp [tip_eq,h]⟩
      · exact ⟨true,by simp [tip_eq,h]⟩
    obtain ⟨b,e⟩ := pick
    refine ⟨(c,s,b),nz,?_⟩
    change ((insert (tip c s b) (rest c s))ᶜ,{tip c s b,c+s})=(M,N)
    rw [e,rem,← m,compl_compl,t,en]

theorem span_clear (l : Bool) (n : N.card=2) : Disjoint (Seven.spread l N) N := by
  obtain ⟨y,z,yz,t⟩ := Finset.card_eq_two.mp n
  obtain ⟨s,d⟩ := Seven.spread_data l yz t
  obtain ⟨_,no⟩ := Seven.spread_clear l yz s d
  have pair : ((Seven.spread l N)ᶜ : Finset I)ᶜ=
      {Seven.spreadKey l N z,Seven.spreadKey l N y} := by
    rw [compl_compl,Seven.spread_pair l t]
  have sub : N ⊆ (Seven.spread l N)ᶜ := (Seven.clear_iff pair t).mp no
  exact Finset.disjoint_left.mpr (fun _ h j => Finset.mem_compl.mp (sub j) h)

/-- The pair is contained in the larger set and its double dilation lies outside. -/
@[expose] def from02 (M N : Finset I) : Prop := N ⊆ M ∧ Seven.spread true N ⊆ Mᶜ

theorem v02 (n : N.card=2) (p : from02 M N) : (M ∩ N).card=2 := by
  have e : M ∩ N=N := by
    ext x
    exact ⟨fun h => (Finset.mem_inter.mp h).2,fun h => Finset.mem_inter.mpr ⟨p.1 h,h⟩⟩
  rw [e,n]

theorem scale02 {c d : I} (n : N.card=2) (eq : N={c+3*d,c-3*d}) :
    Seven.spread true N={c+d,c-d} := by
  rw [spread_shift true n eq,show Seven.dial true=2 by decide,← mul_assoc,
    show (2:I)*3= -1 by decide,neg_one_mul,sub_neg_eq_add,← sub_eq_add_neg]

theorem target02_iff (n : N.card=2) (v : (M ∩ N).card=2) :
    from02 M N ↔ ∃ j k c d : I, N={j,k} ∧ j=c+3*d ∧ k=c-3*d ∧
      c+d ∈ Mᶜ ∧ c-d ∈ Mᶜ := by
  have sub : N ⊆ M := (Seven.common_full M N).mp (by omega)
  constructor
  · rintro ⟨_,inc⟩
    obtain ⟨c,r,_,e⟩ := coordinates n
    have g : 3*(5*r)=r := by rw [← mul_assoc,show (3:I)*5=1 by decide,one_mul]
    have w : N={c+3*(5*r),c-3*(5*r)} := by rw [g,e]
    rw [scale02 n w] at inc
    exact ⟨_,_,c,5*r,w,rfl,rfl,inc (by simp),inc (by simp)⟩
  · rintro ⟨j,k,c,d,e,ej,ek,a,b⟩
    rw [ej,ek] at e
    refine ⟨sub,?_⟩
    rw [scale02 n e]
    intro x hx
    rw [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h
    · rw [h]; exact a
    · rw [h]; exact b

end RF.T41.Fourteen.Rows.SixTally
