module

public import RFT41C14SixScale

public section

/- The literal 10 test uses five independent frame keys (two input holes, three output holes).
All keys are recovered up to the irrelevant swaps of unordered dyads. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem strict_total {h : I} (p : Six.StrictPair X h) : total X=3*h := by
  obtain ⟨x,y,e,xh,yh,xy,d⟩ := p
  have card : ({x,y}:Finset I).card=2 := Finset.card_eq_two.mpr ⟨x,y,xy,rfl⟩
  have sum : total {x,y}=2*h := (pair_total xy rfl).trans d
  rw [e]
  exact (add_center card sum).2.2

theorem strict_of_total {h : I} (x : X.card=3) (p : h ∈ X) (s : total X=3*h) :
    Six.StrictPair X h := by
  obtain ⟨card,total'⟩ := cut_center x p s
  obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp card
  have nz : h ∉ ({a,b}:Finset I) := by rw [← e]; simp
  refine ⟨a,b,?_,?_,?_,ne,(pair_total ne e).symm.trans total'⟩
  · exact (Finset.insert_erase p).symm.trans (congrArg (insert h) e)
  · exact fun eq => nz (by rw [← eq]; simp)
  · exact fun eq => nz (by rw [← eq]; simp)

theorem frame10_iff (x : X.card=3) (y : Y.card=3) (n : N.card=2) :
    Six.Reflected10 X Y M N ↔ Six.Opposite12 X Y ∧ centred mid M N := by
  constructor
  · rintro ⟨h,a,b,i,j,k,hit,ij,_,fr,_,sum,p,s⟩
    have w := (mid_iff N k).mp ((pair_total fr.ij ij).trans sum)
    refine ⟨⟨h,hit,strict_total p,strict_total s⟩,mid_absent n,?_⟩
    have holes : insert (mid N) N=Mᶜ := by
      rw [← w,ij,fr.missing]
      ext t
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [holes,compl_compl]
  · rintro ⟨⟨h,hit,p,s⟩,no,eq⟩
    obtain ⟨sx,sy⟩ := Finset.mem_inter.mp (show h ∈ X ∩ Y by rw [hit]; simp)
    have union := Finset.card_union_add_card_inter X Y
    rw [hit,Finset.card_singleton,x,y] at union
    have card : ((X ∪ Y)ᶜ:Finset I).card=2 := by
      rw [Finset.card_compl,show Fintype.card I=7 by decide]
      omega
    obtain ⟨a,b,ab,holes⟩ := Finset.card_eq_two.mp card
    obtain ⟨i,j,ij,t⟩ := Finset.card_eq_two.mp n
    have miss : Mᶜ={i,j,mid N} := by
      rw [eq,compl_compl]
      ext z
      have both : z ∈ N ↔ z=i ∨ z=j := by
        rw [t,Finset.mem_insert,Finset.mem_singleton]
      simp only [Finset.mem_insert,Finset.mem_singleton,both]
      tauto
    have ik : i≠mid N := by
      intro z
      apply no
      rw [← z,t]
      simp
    have jk : j≠mid N := by
      intro z
      apply no
      rw [← z,t]
      simp
    refine ⟨h,a,b,i,j,mid N,hit,t,?_,⟨ab,ij,ik,jk,holes,miss⟩,
      (pair_total ab holes).symm.trans (opposite_holes hit p s),
      (pair_total ij t).symm.trans (mid_eq N).symm,
      strict_of_total x sx p,strict_of_total y sy s⟩
    ext z
    rw [eq]
    have absent : z=mid N → z ∉ N := by intro r; rw [r]; exact no
    simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto

end RF.T41.Fourteen.Rows.SixTally
