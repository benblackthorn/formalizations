module

public import RFT41C14SixParallel

public section

/- Both short keys are repeated. Construct one live physical relation from the common omitted
pair, without choosing a generator independently at each marker. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {X Y M N : Finset I} {h i j n p c d : I}

/-- Pair at triple spacing centred between two omitted frequencies. -/
@[expose] def Target02 (M N : Finset I) : Prop :=
  ∃ n p c d : I, N={n,p} ∧ n=c+3*d ∧ p=c-3*d ∧ c+d ∈ Mᶜ ∧ c-d ∈ Mᶜ

/-- Single-hole row condition and the triple-spacing frequency condition. -/
@[expose] def Shape02 (X Y M N : Finset I) : Prop := CosetRows X Y ∧ Target02 M N

theorem double_target (n2 : N.card=2) (v2 : (M ∩ N).card=2) : N ⊆ M := by
  have sub : M ∩ N ⊆ N := fun _ a => (Finset.mem_inter.mp a).2
  have eq : M ∩ N = N := Finset.eq_of_subset_of_card_le sub (by rw [n2,v2])
  intro t ht
  exact (Finset.mem_inter.mp (show t ∈ M ∩ N by rw [eq]; exact ht)).1

theorem common_target (pair : N={n,p}) (np : n≠p)
    (ai : i ∈ Mᶜ) (aj : j ∈ Mᶜ) (ij : i≠j)
    (en : (n-i)^3=(n-j)^3) (ep : (p-i)^3=(p-j)^3) :
    Target02 M N := by
  obtain ⟨c,d,ci,cj⟩ := half_keys i j
  have nn : n=c+(n-c) := by ring
  have pp : p=c+(p-c) := by ring
  have a := (cubic_offsets ij ci cj nn).mp en
  have b := (cubic_offsets ij ci cj pp).mp ep
  rw [ci] at ai
  rw [cj] at aj
  rcases a with u|u <;> rcases b with v|v
  · exact (np (by linear_combination u-v)).elim
  · exact ⟨n,p,c,d,pair,by linear_combination u,by linear_combination v,ai,aj⟩
  · have rev : N={p,n} := by rw [pair]; ext x; simp [or_comm]
    exact ⟨p,n,c,d,rev,by linear_combination v,by linear_combination u,ai,aj⟩
  · exact (np (by linear_combination u-v)).elim

theorem signed02_back (hq : IsPrimitiveRoot q 14) (y3 : Y.card=3)
    (sep : Disjoint X Y) (n2 : N.card=2) (sub : N ⊆ M)
    (shape : Shape02 X Y M N) : Signed (-q) X Y M N := by
  obtain ⟨⟨h,one,mid⟩,n,p,c,d,pair,nn,pp,ai,aj⟩ := shape
  have np : n≠p := by
    intro eq
    rw [pair,eq] at n2
    simp at n2
  have ij : c+d≠c-d := by
    intro e
    apply np
    linear_combination nn - pp + 3*e
  have hp := seven_root hq
  have away (t : I) (ht : t ∈ M) : t≠c+d ∧ t≠c-d :=
    ⟨fun e => Finset.mem_compl.mp ai (e ▸ ht),fun e => Finset.mem_compl.mp aj (e ▸ ht)⟩
  have long (t : I) (ht : t ∈ M) :
      rowSum (-q) (X ∪ Y) (atom (-q) h (c+d) (c-d)) t=0 := by
    obtain ⟨ti,tj⟩ := away t ht
    rw [spike hp (apart_from one),ite_eq_right ti,ite_eq_right tj,sub_self]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<Y.card by rw [y3]; norm_num)
  have key : x ∈ X ∪ Y := Finset.mem_union.mpr (.inr hx)
  refine rebuild_disjoint sep ⟨x,key,atom_ne hp ij ((apart_from one x).mp key)⟩ long ?_
  intro t ht
  obtain ⟨ti,tj⟩ := away t (sub ht)
  have cub : (t-(c+d))^3=(t-(c-d))^3 := by
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with e|e
    · exact (cubic_offsets ij rfl rfl (e.trans nn)).mpr (.inl rfl)
    · have eq : t=c+ -(3*d) := by linear_combination e + pp
      exact (cubic_offsets ij rfl rfl eq).mpr (.inr rfl)
  have eq := (column_cancel hp y3 (hole_away one) mid ij ti tj).mpr cub
  unfold columnSum at eq
  rw [shot,long t (sub ht),eq,mul_zero,sub_zero]

theorem shape02_iff (hq : IsPrimitiveRoot q 14)
    (x3 : X.card=3) (y3 : Y.card=3) (sep : Disjoint X Y)
    (m4 : M.card=4) (n2 : N.card=2) (v2 : (M ∩ N).card=2) :
    Signed (-q) X Y M N ↔ Shape02 X Y M N := by
  have sub := double_target n2 v2
  refine ⟨?_,signed02_back hq y3 sep n2 sub⟩
  intro sol
  obtain ⟨n,p,np,pair⟩ := Finset.card_eq_two.mp n2
  have mn := sub (show n ∈ N by rw [pair]; simp)
  have mp := sub (show p ∈ N by rw [pair]; simp)
  have mc : (Mᶜ).card=3 := by
    rw [Finset.card_compl,m4]
    change Fintype.card (ZMod 7)-4=3
    rw [ZMod.card]
  obtain ⟨i,j,k,head,ij,ik,jk⟩ := split_three mc
  have g : Gaps M i j k := ⟨ij,ik,jk,head⟩
  have p6 : (X ∪ Y).card=6 := by rw [Finset.card_union_of_disjoint sep,x3,y3]
  obtain ⟨h,one,_⟩ := single_hole p6
  rw [pair] at sol
  have hp := seven_root hq
  have zero := (border_iff hq sep p6 m4 one g n p).mp sol
  have mid := necessary_mean y3 (hole_away one) (necessary02 hp one g mn mp np zero)
  obtain ⟨a,b,ai,aj,ab,en,ep⟩ := common_omissions hp y3 one (hole_away one)
    mid g mn mp zero
  exact ⟨⟨h,one,mid⟩,common_target pair np ai aj ab en ep⟩

theorem literal_rank02 (hq : IsPrimitiveRoot q 14) (r e : Bool)
    (x3 : (keys U r).card=3) (y3 : (keys U (!r)).card=3)
    (u0 : Disjoint (keys U r) (keys U (!r)))
    (m4 : (keys V e).card=4) (n2 : (keys V (!e)).card=2)
    (v2 : (keys V e ∩ keys V (!e)).card=2) :
    actual q (U,V) =
      if Shape02 (keys U r) (keys U (!r)) (keys V e) (keys V (!e)) then 5 else 6 :=
  exact33 hq r e x3 y3 m4 n2
    ((oriented hq r e).trans (shape02_iff hq x3 y3 u0 m4 n2 v2))

end RF.T41.Fourteen.Rows.Six
